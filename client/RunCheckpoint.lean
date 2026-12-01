import Follower

/-!
# `leansui checkpoint [SEQ]`: one checkpoint, fetched and verified, with a report

The same checks as the follower (`Follow.verifyOpenedWith`, every user signature included, with
the JWK set `Startup.bootJwks` finds) under the committee of the checkpoint's epoch, which comes from the bundle walk (run in parallel here, and waited for), a trusted
checkpoint, or the sources past the bundle (`Startup`). Without SEQ, the newest checkpoint. The
previous checkpoint's summary is fetched too and hashed: its digest must be the
`previous_digest` that the verified summary carries, which authenticates it.
-/

open Follow
open Sui

def checkpointUsage : String :=
  "leansui checkpoint — fetch one checkpoint and verify it\n" ++
  "\n" ++
  "usage: leansui checkpoint [SEQ] [options]\n" ++
  "  SEQ                    the checkpoint (default: the newest one in the sources)\n" ++
  "  --dir PATH             read it from PATH instead of the bucket (repeatable)\n" ++
  "  --source URL           an HTTPS object store laid out like the bucket (repeatable)\n" ++
  "  --trust-checkpoint SEQ:DIGEST   start from this end-of-epoch checkpoint, not genesis\n" ++
  "  --bundle PATH          the epoch bundle (default data/epochs/mainnet.epochs)\n" ++
  "  --walkers N            processes that check the bundle (default 8)\n" ++
  "  --save FILE            keep the checkpoint as fetched\n" ++
  "  --authenticator-state FILE   check zkLogin signatures with this JWK set (not authenticated)\n" ++
  "  --rpc URL              gRPC-web endpoint for verified mid-epoch 0x7 JWK & 0xa AddressAliases\n" ++
  "                         bootstrap (default https://fullnode.mainnet.sui.io)\n" ++
  "  --no-bootstrap         disable automatic mid-epoch 0x7/0xa RPC bootstrap (strict offline mode)\n"

/-- `YYYY-MM-DD hh:mm:ss.mmm` (UTC) of a Unix time in milliseconds. -/
def utcString (ms : UInt64) : String := Id.run do
  let secs := ms / 1000
  let days := secs / 86400
  let rem := secs % 86400
  -- civil from days (H. Hinnant), for days since 1970
  let z := days + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m <= 2 then 1 else 0)
  let msPart := ms % 1000
  let three := if msPart < 10 then s!"00{msPart}" else if msPart < 100 then s!"0{msPart}" else s!"{msPart}"
  return s!"{y}-{Fmt.two m}-{Fmt.two d} {Fmt.two (rem / 3600)}:{Fmt.two (rem % 3600 / 60)}:{Fmt.two (rem % 60)}.{three} UTC"

def checkpointMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut seqText := ""
  let mut rest : Array String := #[]
  let mut walkers := 8
  let mut saveFile := ""
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print checkpointUsage
      return
    if k == "--walkers" || k == "--save" then
      if i + 1 >= argc then
        IO.eprint checkpointUsage
        Sys.exit 2
      let v ← Sys.arg (i + 1)
      if k == "--walkers" then
        walkers := ← Args.number k v
      else
        saveFile := v
      i := i + 2
      continue
    if Args.isNumber k && seqText == "" then
      seqText := k
      i := i + 1
      continue
    rest := rest.push k
    i := i + 1
  if walkers == 0 || walkers > Walkers.maxParts then
    Args.die s!"--walkers must be between 1 and {Walkers.maxParts}"
  -- the options shared with `follow` (sources, trust, bundle)
  let mut a : FollowArgs := ⟨#[], true, "", 0, false, "", "", "", "", false, 1, false, false, "", "", false, #[], .auto, false, false, 1, walkers, 64, 100, 0, true, false, false, "", 0, "", "", "", false, false⟩
  let mut dirs : Array Src.Source := #[]
  let mut nets : Array Src.Source := #[]
  let mut j := 0
  while j < rest.size do
    let k := rest[j]!
    if k == "--no-bootstrap" then
      a := { a with noBootstrap := true }
      j := j + 1
      continue
    if j + 1 >= rest.size then
      IO.eprint checkpointUsage
      Sys.exit 2
    let v := rest[j + 1]!
    if k == "--dir" then
      dirs := dirs.push (Src.parse v)
    else if k == "--source" then
      nets := nets.push (Src.parse v)
    else if k == "--trust-checkpoint" then
      a := { a with trust := v }
    else if k == "--bundle" then
      a := { a with bundle := v }
    else if k == "--authenticator-state" then
      a := { a with authState := v }
    else if k == "--rpc" then
      a := { a with rpc := v, rpcExplicit := true }
    else
      IO.eprint checkpointUsage
      Sys.exit 2
    j := j + 2
  let dirOnly := nets.size == 0 && dirs.size > 0
  a := { a with sources := (if dirs.size + nets.size == 0 then #[Src.bucket] else joinSources nets dirs), dirOnly := dirOnly,
                fromText := (if seqText == "" then "tip" else seqText) }
  let t0 ← IO.monoMsNow
  let path ← Startup.bundlePath a.bundle
  let bd := match (← Src.readWhole path) with
    | some b => Bundle.parse b
    | none => badBundle ByteArray.empty s!"cannot read {path}"
  if bd.err != "" then
    Args.die s!"{path}: {bd.err}"
  let b ← findBegin a bd
  let plan := b.plan
  let seq := b.start
  -- the walk runs while the checkpoint is fetched
  let parts := if plan.walkStop > plan.walkFirst then walkers else 0
  let page ← Walkers.create
  let pids ← Walkers.start bd mainnetGenesisDigest plan.walkFirst plan.walkStop parts page
  let mut f := Src.Fetcher.create a.sources
  let tf0 ← IO.monoMsNow
  let mut got : Src.Got := default
  for attempt in [0:4] do
    let (g, f2) ← f.fetch seq attempt false
    f := f2
    got := g
    if g.found || g.missing then
      break
  let tf1 ← IO.monoMsNow
  if !got.found then
    killAll pids
    Args.die s!"checkpoint {seq}: {if got.missing then "not in any source" else got.err}"
  if saveFile != "" then
    if !(← Sys.writeFileAtomic saveFile got.data) then
      Startup.log s!"cannot write {saveFile}"
  let o ← openRaw seq got.data got.proto
  -- the previous checkpoint's summary, to show what this one links to
  let mut prevNote := ""
  if o.verdict == vOk && o.summary.hasPrevious then
    let pd := o.blob.extract o.summary.previousDigest (o.summary.previousDigest + 32)
    if plan.hasPrev && plan.prev.sequenceNumber + 1 == seq then
      prevNote := if plan.prev.digest == pd then s!"= the end of epoch {plan.prev.epoch} (checkpoint {plan.prev.sequenceNumber}) in the verified chain of committees"
        else s!"DIFFERS from the end of epoch {plan.prev.epoch} (checkpoint {plan.prev.sequenceNumber})"
    else
      let r ← Startup.fetchOpened f (seq - 1)
      f := r.fetcher
      if r.opened.verdict == vOk then
        let d := summaryDigest r.opened.blob r.opened.idx.summary
        prevNote := if d == pd then s!"= checkpoint {seq - 1}'s summary digest (fetched and hashed)"
          else s!"DIFFERS from checkpoint {seq - 1}'s summary digest"
      else
        prevNote := s!"(checkpoint {seq - 1} could not be fetched: {r.opened.detail})"
  let _ ← f.close
  -- wait for the walk
  let t ← Walkers.wait page parts pids
  let tw ← IO.monoMsNow
  killAll pids
  if t.err != "" then
    Args.die s!"the epoch bundle does not verify: {t.err}"
  let src := a.sources[got.source]!.name
  IO.println s!"checkpoint   {seq} (from {src})"
  if o.verdict != vOk then
    IO.println s!"result       INVALID: {verdictName o.verdict} {o.detail}"
    Sys.exit 1
  let tv0 ← IO.monoMsNow
  let mut u : UserCtx := ⟨true, #[plan.epoch], #[plan.protocol], b.jwk.has, plan.epoch, 1, b.jwk.state, #[]⟩
  let mut c ← verifyOpenedWith plan.committee u o
  let mut resolvedAliases : Array String := #[]
  let mut bootstrapper := b.bootstrapper
  if c.ok && c.aliasMissing > 0 && a.bootstrapEnabled then
    let missing := decodeMissingAliases c.missingAliases 0
    let mut fetchedEntries : Array AliasEntry := #[]
    for m in missing do
      match bootstrapper with
      | none =>
        IO.println s!"result       INVALID: missing AddressAliases for 0x{Hex.encode m.signer} v{m.version} and bootstrapper is unavailable"
        Sys.exit 1
      | some bs0 =>
        let (rAl, bs1) ← bs0.resolveAddressAliases m.signer (some m.version)
        bootstrapper := some bs1
        match rAl with
        | .err e =>
          let _ ← bs1.close
          IO.println s!"result       INVALID: AddressAliases verification failed for 0x{Hex.encode m.signer} v{m.version} ({e.name}): {e.describe}"
          Sys.exit 1
        | .ok v =>
          fetchedEntries := fetchedEntries.push v.entry
          resolvedAliases := resolvedAliases.push s!"0x{Hex.encode v.entry.id} v{v.entry.version} ({v.entry.aliases.size} alias(es), verified at ckpt {v.obj.checkpointSeq} epoch {v.obj.epoch})"
    u := { u with aliases := addAliases u.aliases fetchedEntries }
    c ← verifyOpenedWith plan.committee u o
  match bootstrapper with
  | some bs0 =>
    let _ ← bs0.close
  | none => pure ()
  let tv1 ← IO.monoMsNow
  let s := o.summary
  let si := SigInfo.parse o.blob o.idx.sig
  let signers := Bitmap.members o.blob si.bitmap.off
  let mut stake : UInt64 := 0
  for k in signers do
    if k < plan.committee.committee.stakes.size then
      stake := stake + plan.committee.committee.stakes[k]!
  let mut outs := 0
  for x in o.idx.txs do
    outs := outs + x.outCount
  IO.println s!"epoch        {s.epoch}"
  IO.println s!"digest       {Base58.encode c.digest} ({Hex.encode c.digest})"
  if s.hasPrevious then
    let pd := o.blob.extract s.previousDigest (s.previousDigest + 32)
    IO.println s!"previous     {Base58.encode pd} {prevNote}"
  else
    IO.println "previous     none (genesis)"
  IO.println s!"time         {utcString s.timestampMs}"
  IO.println s!"certificate  {signers.size} of {plan.committee.committee.keys.size} validators, stake {Fmt.thousands stake} of 10,000 (quorum 6,667), BLS aggregate signature over the summary"
  IO.println (s!"committee    epoch {plan.epoch}: {plan.trust}" ++
    (if parts > 0 then s!"; bundle walk {t.checked} certificates ({parts} walkers, done {tw - t0} ms after start)"
     else if b.walkPreDone then s!"; bundle walk {b.walkChecked} certificates ({b.walkParts} walkers, {b.walkMs} ms)"
     else ""))
  IO.println s!"contents     {o.idx.txs.size} transactions, {Fmt.thousands s.networkTotalTransactions} since genesis"
  IO.println s!"objects      {outs} output objects"
  if s.endOfEpoch then
    IO.println s!"end of epoch yes: committee of epoch {s.epoch + 1} ({s.committeeCount} members), protocol version {s.nextProtocolVersion}"
  IO.println s!"sizes        {Fmt.thousands got.data.size.toUInt64} bytes {if got.proto then "compressed proto" else "blob"}, {Fmt.thousands o.blob.size.toUInt64} as a blob"
  let mut userTxs := 0
  for x in o.idx.txs do
    let sg := UserSig.txSigners o.blob x.data.off x.data.stop
    if sg.ok && !sg.isSystem then
      userTxs := userTxs + 1
  IO.println s!"user sigs    {c.userSigs} signatures of {userTxs} user transactions, protocol {plan.protocol}; JWK set {b.jwk.note}"
  for ra in resolvedAliases do
    IO.println s!"aliases      verified on demand: {ra}"
  if c.aliasMissing > 0 then
    IO.println s!"aliases      {c.aliasMissing} signer(s) signed through an address alias whose AddressAliases version is not known here: membership not checked (every signature itself verified)"
  IO.println s!"timing       fetch {tf1 - tf0} ms, zstd {FDash.avgMs c.timing.zstdUs 1}, convert {FDash.avgMs c.timing.convertUs 1}, decode {FDash.avgMs c.timing.indexUs 1}, bls {FDash.avgMs c.timing.blsUs 1}, digests and objects {FDash.avgMs c.timing.digestsUs 1}, user signatures {FDash.avgMs c.timing.userSigUs 1} ms (verify {tv1 - tv0} ms in all)"
  let linkBroken :=
    (s.sequenceNumber != 0 && !s.hasPrevious) ||
    (plan.hasPrev && plan.prev.sequenceNumber + 1 == seq && !linkOk plan.prev c)
  if c.ok && !linkBroken then
    IO.println ("checks       decode, epoch, signer bitmap, quorum, BLS certificate, contents digest, every transaction, effects and events digest, output objects, every user signature: all passed" ++
      (if c.aliasMissing > 0 then s!" (the alias membership of {c.aliasMissing} signer(s) not checked, above)" else ""))
    IO.println "result       VALID"
  else if c.ok && linkBroken then
    IO.println "result       INVALID: chain_break previous checkpoint digest or epoch link does not match"
    Sys.exit 1
  else
    IO.println s!"result       INVALID: {verdictName c.verdict}{if c.detail == "" then "" else " " ++ c.detail}"
    Sys.exit 1
