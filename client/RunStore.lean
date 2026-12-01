import Follower
import Sui.Store
import Sui.Snapshot

/-!
# `leansui snapshot` and `leansui object`: State Store, ECMH & Formal Snapshots

- `leansui snapshot info --snapshot-dir DIR`
- `leansui snapshot restore --snapshot-dir DIR --store DIR (--eoe-checkpoint FILE | --epoch N --ecmh-digest HEX) [--verify-only]`
- `leansui snapshot build --checkpoint FILE --out DIR [--per-part N] [--raw]`
- `leansui object --store DIR [OBJECT_ID] [--version N] [--stats]`
-/

open Sui

def snapshotUsage : String :=
  "leansui snapshot — verify, restore, inspect, or build Mysten formal snapshots\n" ++
  "\n" ++
  "usage:\n" ++
  "  leansui snapshot info --snapshot-dir DIR\n" ++
  "  leansui snapshot restore --snapshot-dir DIR --store DIR\n" ++
  "      (--eoe-checkpoint FILE [--bundle PATH] [--unverified-checkpoint] | --epoch N --ecmh-digest HEX)\n" ++
  "      [--workers N] [--verify-only]\n" ++
  "  leansui snapshot build --checkpoint FILE --out DIR [--per-part N] [--raw]\n"

def objectUsage : String :=
  "leansui object — inspect a persistent leansui state store and query objects\n" ++
  "\n" ++
  "usage:\n" ++
  "  leansui object --store DIR [--stats]                  show store head, live count, ECMH digest\n" ++
  "  leansui object --store DIR OBJECT_ID [--version N]    query live or historical object by hex ID\n"

private def strip0x (s : String) : String :=
  let b := s.toUTF8
  if b.size >= 2 && b[0]! == 48 && (b[1]! == 120 || b[1]! == 88) then
    String.fromUTF8! (b.extract 2 b.size)
  else s

private def endsWithBytes (s suf : String) : Bool :=
  let b := s.toUTF8
  let t := suf.toUTF8
  b.size >= t.size && Fast.sameAt b (b.size - t.size) t 0 t.size

private def parseHex32 (name s : String) : IO ByteArray := do
  let h := strip0x s
  if h.toUTF8.size != 64 then
    Args.die s!"{name} expects 32 bytes (64 hex chars), got '{s}'"
  let b := Hex.decode h
  if b.size != 32 then
    Args.die s!"{name} contains invalid hex: '{s}'"
  return b

private def loadCheckpointBlob (path : String) : IO ByteArray := do
  let mut raw := ByteArray.empty
  match (← Src.readWhole path) with
  | some b => raw := b
  | none => Args.die s!"cannot read checkpoint file '{path}'"
  let isProto := endsWithBytes path ".zst" || endsWithBytes path ".binpb" || (raw.size >= 4 && Fast.le32 raw 0 == 0xFD2FB528)
  if isProto then
    let o ← Follow.openRaw 0 raw true
    if o.verdict != Follow.vOk then
      Args.die s!"cannot open checkpoint '{path}': {o.detail}"
    return o.blob
  else
    return raw

private def snapshotInfoMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut snapDir := ""
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print snapshotUsage
      return
    if i + 1 >= argc then
      IO.eprint snapshotUsage
      Sys.exit 2
    let v ← Sys.arg (i + 1)
    if k == "--snapshot-dir" then
      snapDir := v
    else
      IO.eprint snapshotUsage
      Sys.exit 2
    i := i + 2
  if snapDir == "" then
    Args.die "snapshot info requires --snapshot-dir DIR"
  let manPath := snapDir ++ "/MANIFEST"
  let mut manRaw := ByteArray.empty
  match (← Src.readWhole manPath) with
  | some b => manRaw := b
  | none => Args.die s!"cannot read '{manPath}'"
  let mr := Sui.Snapshot.parseManifestResult manRaw
  if !mr.ok then
    Args.die s!"invalid MANIFEST: {mr.err}"
  let m := mr.manifest
  let (parts, pErr) := Sui.Snapshot.partitionsOf m
  if pErr != "" then
    Args.die s!"invalid MANIFEST partitions: {pErr}"
  IO.println s!"manifest     {manPath} (SHA3-256 verified)"
  IO.println s!"version      {m.snapshotVersion} (address_length {m.addressLength})"
  IO.println s!"epoch        {m.epoch}"
  IO.println s!"partitions   {parts.size} ({m.files.size} files)"
  for idx in [0:min parts.size 10] do
    let p := parts[idx]!
    let comp := if p.obj.compression == Sui.Snapshot.compZstd then "zstd" else "raw"
    IO.println s!"  part {idx}: {p.obj.fileName} + {p.ref.fileName} ({comp})"
  if parts.size > 10 then
    IO.println s!"  ... ({parts.size - 10} more partitions)"

private def verifyEoeCheckpoint (blob : ByteArray) (bundleArg : String) : IO Unit := do
  let ix := Sui.index blob
  if ix.err != 0 then
    Args.die "end-of-epoch checkpoint does not decode"
  let sm := Sui.Summary.parse blob ix.idx.summary
  if !sm.ok || !sm.endOfEpoch then
    Args.die "checkpoint is not an end-of-epoch summary"
  let path ← Startup.bundlePath bundleArg
  let bd := match (← Src.readWhole path) with
    | some b => Bundle.parse b
    | none => badBundle ByteArray.empty s!"cannot read {path}"
  if bd.err != "" then
    Args.die s!"{path}: {bd.err}"
  let e := sm.epoch.toNat
  let mut pc : PreparedCommittee := default
  if e == 0 then
    let w := Walk.genesis bd mainnetGenesisDigest
    if w.err != "" then
      Args.die s!"genesis verification failed: {w.err}"
    pc := w.committee
  else
    if bd.entries.size == 0 || e > bd.entries.size then
      Args.die s!"bundle '{path}' does not cover epoch {sm.epoch}"
    let walkers := if e < 8 then e else 8
    let (t, _) ← Walkers.run bd mainnetGenesisDigest 0 e walkers
    if t.err != "" then
      Args.die s!"epoch bundle verification failed: {t.err}"
    match bd.nextCommittee (e - 1) with
    | none =>
      Args.die s!"bundle entry {e - 1} names no usable committee for epoch {sm.epoch}"
      return
    | some (com, _) =>
      match prepare com with
      | none =>
        Args.die s!"a key of committee {sm.epoch} is not a curve point"
        return
      | some p =>
        pc := p
  let v := Sui.verifyCheckpointBls pc blob none
  if !v.isOk then
    Args.die s!"end-of-epoch checkpoint certificate verification FAILED: {v.name}"

private def snapshotRestoreMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut snapDir := ""
  let mut storeDir := ""
  let mut eoeFile := ""
  let mut bundleArg := ""
  let mut unverifiedCheckpoint := false
  let mut epochArg : UInt64 := 0
  let mut hasEpoch := false
  let mut ecmhHex := ""
  let mut verifyOnly := false
  let mut workers : Nat := if Fast.compiled then 4 else 1
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print snapshotUsage
      return
    else if k == "--verify-only" then
      verifyOnly := true
      i := i + 1
    else if k == "--unverified-checkpoint" then
      unverifiedCheckpoint := true
      i := i + 1
    else
      if i + 1 >= argc then
        IO.eprint snapshotUsage
        Sys.exit 2
      let v ← Sys.arg (i + 1)
      if k == "--snapshot-dir" then
        snapDir := v
      else if k == "--store" then
        storeDir := v
      else if k == "--eoe-checkpoint" then
        eoeFile := v
      else if k == "--bundle" then
        bundleArg := v
      else if k == "--epoch" then
        epochArg := (← Args.number k v).toUInt64
        hasEpoch := true
      else if k == "--ecmh-digest" then
        ecmhHex := v
      else if k == "--workers" then
        workers := ← Args.number k v
        if workers == 0 || workers > 64 then
          Args.die "--workers must be between 1 and 64"
      else
        IO.eprint snapshotUsage
        Sys.exit 2
      i := i + 2
  if snapDir == "" then
    Args.die "snapshot restore requires --snapshot-dir DIR"
  if !verifyOnly && storeDir == "" then
    Args.die "snapshot restore requires --store DIR (or --verify-only)"
  if eoeFile == "" && (!hasEpoch || ecmhHex == "") then
    Args.die "snapshot restore requires --eoe-checkpoint FILE or (--epoch N --ecmh-digest HEX)"

  let t0 ← IO.monoMsNow
  let mut eoeBlob := ByteArray.empty
  if eoeFile != "" then
    eoeBlob ← loadCheckpointBlob eoeFile
    if !unverifiedCheckpoint then
      verifyEoeCheckpoint eoeBlob bundleArg
  let st0 ← if verifyOnly then pure (Sui.Store.openMemory true 1024) else Sui.Store.openDir storeDir true
  let res ←
    if eoeFile != "" then
      Sui.Snapshot.verifyAndLoadDirParallel snapDir eoeBlob st0 workers
    else
      let want ← parseHex32 "--ecmh-digest" ecmhHex
      Sui.Snapshot.verifyAndLoadDirWithRootParallel snapDir epochArg want st0 workers
  let t1 ← IO.monoMsNow
  if !res.ok then
    if !verifyOnly then
      Sui.Store.closeReadOnly st0
    Args.die s!"snapshot restore FAILED: {res.err}"
  if !verifyOnly then
    let okClose ← Sui.Store.close res.store
    if !okClose then
      Args.die s!"snapshot restore FAILED: could not flush/close store '{storeDir}'"
  IO.println s!"snapshot     {snapDir}"
  IO.println s!"epoch        {res.epoch}"
  IO.println s!"partitions   {res.partitions} (workers {workers})"
  IO.println s!"objects      {res.objects} live, {res.wrapped} wrapped"
  IO.println s!"ecmh_digest  {Hex.encode res.ecmhDigest} (VERIFIED)"
  if verifyOnly then
    IO.println s!"mode         verify-only ({t1 - t0} ms)"
  else
    IO.println s!"store        {storeDir} (flushed in {t1 - t0} ms)"
  IO.println "result       VALID"

private def snapshotBuildMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut cpFile := ""
  let mut outDir := ""
  let mut perPart : Nat := 1024
  let mut useZstd := true
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print snapshotUsage
      return
    else if k == "--raw" then
      useZstd := false
      i := i + 1
    else
      if i + 1 >= argc then
        IO.eprint snapshotUsage
        Sys.exit 2
      let v ← Sys.arg (i + 1)
      if k == "--checkpoint" then
        cpFile := v
      else if k == "--out" then
        outDir := v
      else if k == "--per-part" then
        perPart := ← Args.number k v
      else
        IO.eprint snapshotUsage
        Sys.exit 2
      i := i + 2
  if cpFile == "" || outDir == "" then
    Args.die "snapshot build requires --checkpoint FILE --out DIR"
  let blob ← loadCheckpointBlob cpFile
  let ix := Sui.index blob
  if ix.err != 0 then
    Args.die s!"invalid checkpoint '{cpFile}'"
  let sm := Sui.Summary.parse blob ix.idx.summary
  let mut objs : Array ByteArray := #[]
  for tx in ix.idx.txs do
    for k in [0:tx.outCount] do
      let sp := ix.idx.objs[tx.outFirst + k]!
      objs := objs.push (sp.bytes blob)
  let built := Sui.Snapshot.buildSnapshot sm.epoch objs #[] perPart useZstd
  let ok ← Sui.Snapshot.writeSnapshotDir outDir built
  if !ok then
    Args.die s!"failed to write snapshot directory '{outDir}'"
  IO.println s!"snapshot     {outDir} ({built.partObjs.size} partitions, {objs.size} objects, {if useZstd then "zstd" else "raw"})"
  IO.println s!"epoch        {sm.epoch}"
  IO.println s!"ecmh_digest  {Hex.encode built.ecmhDigest}"

def snapshotMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  if first >= argc then
    IO.print snapshotUsage
    return
  let sub ← Sys.arg first
  if sub == "--help" || sub == "-h" || sub == "help" then
    IO.print snapshotUsage
  else if sub == "info" then
    snapshotInfoMain (first + 1)
  else if sub == "restore" then
    snapshotRestoreMain (first + 1)
  else if sub == "build" then
    snapshotBuildMain (first + 1)
  else
    IO.eprint snapshotUsage
    Sys.exit 2

def objectMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut storeDir := ""
  let mut objIdArg := ""
  let mut hasVersion := false
  let mut version : UInt64 := 0
  let mut wantStats := false
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print objectUsage
      return
    else if k == "--stats" then
      wantStats := true
      i := i + 1
    else if k == "--store" || k == "--version" then
      if i + 1 >= argc then
        IO.eprint objectUsage
        Sys.exit 2
      let v ← Sys.arg (i + 1)
      if k == "--store" then
        storeDir := v
      else
        version := (← Args.number k v).toUInt64
        hasVersion := true
      i := i + 2
    else if objIdArg == "" then
      objIdArg := k
      i := i + 1
    else
      IO.eprint objectUsage
      Sys.exit 2
  if storeDir == "" then
    Args.die "object requires --store DIR"
  let st ← Sui.Store.openDir storeDir true
  if wantStats || objIdArg == "" then
    let headStr := match Sui.Store.head st with
      | some seq => toString seq
      | none => "none"
    IO.println s!"store        {storeDir}"
    IO.println s!"head_seq     {headStr}"
    IO.println s!"epoch        {st.epoch}"
    IO.println s!"live_objects {Sui.Store.liveCount st}"
    IO.println s!"ecmh_digest  {Hex.encode (Sui.Store.stateDigest st)}"
    IO.println s!"ecmh_point   {Hex.encode (Sui.Store.stateAccumulator st)}"
    Sui.Store.closeReadOnly st
    return
  let id ← parseHex32 "OBJECT_ID" objIdArg
  let rawOpt ←
    if hasVersion then Sui.Store.getObjectVersion st id version
    else Sui.Store.getObject st id
  match rawOpt with
  | none =>
    Sui.Store.closeReadOnly st
    Args.die s!"object 0x{Hex.encode id}{if hasVersion then s!"@{version}" else ""} not found in {storeDir}"
  | some raw =>
    let key := Sui.Store.objectKey raw
    let dig := Sui.Store.objectDigestBytes raw
    let kind := if raw.size > 0 && raw[0]! == 0 then "MoveObject" else "MovePackage"
    IO.println s!"object_id    0x{Hex.encode id}"
    IO.println s!"version      {key.version}"
    IO.println s!"digest       {Base58.encode dig} ({Hex.encode dig})"
    IO.println s!"kind         {kind}"
    IO.println s!"size         {raw.size} bytes"
    let previewLen := min raw.size 64
    IO.println s!"bcs_prefix   {Hex.encode (raw.extract 0 previewLen)}{if raw.size > previewLen then "..." else ""}"
    Sui.Store.closeReadOnly st
