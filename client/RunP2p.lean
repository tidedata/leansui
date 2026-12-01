import Follower
import Net.Anemo
import Net.Dns

/-!
# `leansui p2p`: live Sui Anemo P2P discovery and state-sync over QUIC v1

Connects directly to Sui mainnet peers over UDP using our pure-Lean QUIC v1 + TLS 1.3 + mutual
Ed25519 X.509 + Anemo stack (`Net.Quic`, `Net.QuicX509`, `Net.AnemoWire`, `Net.Anemo`):
- Connects to `--peer HOST:PORT` (or tries `Anemo.mainnetSeeds` in order) and verifies the peer's
  Ed25519 X.509 certificate and Anemo version handshake.
- Queries `/sui.StateSync/GetCheckpointAvailability` and `/sui.StateSync/GetCheckpointSummary`
  (`latest` or `--seq N`), and optionally `/sui.StateSync/GetCheckpointContentsV2` (`--contents`).
- Optionally queries `/sui.Discovery/GetKnownPeersV2` (`--peers`) and verifies every peer's
  Ed25519 ZIP-215 signature.
- Optionally verifies the fetched `CertifiedCheckpointSummary` via BLS12-381 pairing (`--verify`),
  advancing past the epoch bundle over the same Anemo QUIC connection if needed.
-/

open Sui

def p2pUsage : String :=
  "leansui p2p — connect to Sui mainnet peers over QUIC v1 / Anemo P2P\n" ++
  "\n" ++
  "usage: leansui p2p [options]\n" ++
  "  --peer HOST:PORT       connect to a specific Anemo peer (default: try mainnet seeds)\n" ++
  "  --peer-id HEX          expected 32-byte Ed25519 peer ID (64 hex chars, with --peer)\n" ++
  "  --seq SEQ|latest       fetch checkpoint summary SEQ or latest (default: latest)\n" ++
  "  --contents             also fetch GetCheckpointContentsV2 for that checkpoint\n" ++
  "  --peers                query GetKnownPeersV2 and verify every peer's Ed25519 signature\n" ++
  "  --verify               BLS12-381 verify the fetched summary against its epoch committee\n" ++
  "  --follow               continuously follow and verify live checkpoints over QUIC/Anemo\n" ++
  "  --count N              follow N consecutive checkpoints over QUIC/Anemo (implies --follow --verify)\n" ++
  "  --transport MODE       packet I/O backend: auto (AF_XDP -> io_uring -> socket), xdp, io_uring, socket\n" ++
  "  --iface IFACE          Linux NIC interface for AF_XDP kernel bypass (e.g. eth0)\n" ++
  "  --queue N              NIC RX/TX queue ID for AF_XDP (default 0)\n" ++
  "  --gateway-mac MAC      next-hop gateway MAC for AF_XDP (auto-read from /proc/net/arp if omitted)\n" ++
  "  --sqpoll               enable io_uring IORING_SETUP_SQPOLL when supported\n" ++
  "  --bundle PATH          epoch bundle for --verify (default data/epochs/mainnet.epochs)\n" ++
  "  --timeout MS           handshake / RPC timeout in ms (default 10000)\n"

private def splitHostPort (s : String) : Option (String × UInt16) := Id.run do
  let b := s.toUTF8
  let mut colon := b.size
  for i in [0:b.size] do
    if b[i]! == 58 then
      colon := i
  if colon == 0 || colon >= b.size then
    return none
  let host := String.fromUTF8! (b.extract 0 colon)
  let portStr := String.fromUTF8! (b.extract (colon + 1) b.size)
  if !(Args.isNumber portStr) then
    return none
  let p := portStr.toNat!
  if p == 0 || p > 65535 then
    return none
  return some (host, p.toUInt16)

/-- Advances a committee across finished epochs past the bundle by finding each epoch's last
checkpoint via binary search over the live Anemo connection, checking every BLS certificate. -/
private def advanceCommitteeP2p (c0 : Anemo.Client) (startCom : PreparedCommittee)
    (prevEoeSeq : UInt64) (targetEpoch : UInt64) (tipSeq : UInt64)
    (timeoutMs : UInt64) : IO (Option PreparedCommittee × Anemo.Client × String) := do
  let mut c := c0
  let mut com := startCom
  let mut lastEoe := prevEoeSeq
  while com.committee.epoch < targetEpoch do
    let ep := com.committee.epoch
    let mut lo := lastEoe + 1
    let mut hi := tipSeq
    if lo > hi then
      return (none, c, s!"cannot advance epoch {ep}: tip {tipSeq} <= {lastEoe}")
    -- Binary search for the largest checkpoint seq whose epoch == ep
    while lo < hi do
      let mid := lo + (hi - lo + 1) / 2
      let r ← Anemo.getCheckpointSummary c (.seq mid) timeoutMs
      c := r.client
      if !r.ok || !r.found then
        return (none, c, s!"cannot fetch summary {mid} for epoch {ep}: {r.err}")
      match Certified.ofBytes r.bcs with
      | none => return (none, c, s!"malformed summary {mid}")
      | some cert =>
        let sm := Summary.parse cert.bytes cert.summary
        if !sm.ok then
          return (none, c, s!"cannot parse summary {mid}")
        if sm.epoch <= ep then
          lo := mid
        else
          hi := mid - 1
    let r ← Anemo.getCheckpointSummary c (.seq lo) timeoutMs
    c := r.client
    if !r.ok || !r.found then
      return (none, c, s!"cannot fetch end-of-epoch summary {lo}: {r.err}")
    match Certified.ofBytes r.bcs with
    | none => return (none, c, s!"malformed end-of-epoch summary {lo}")
    | some cert =>
      let v := cert.check com
      if !v.isOk then
        return (none, c, s!"end-of-epoch checkpoint {lo} (epoch {ep}) failed BLS check: {v.name}")
      let sm := Summary.parse cert.bytes cert.summary
      if !sm.ok || !sm.endOfEpoch then
        return (none, c, s!"checkpoint {lo} is not end of epoch {ep}")
      match Follow.committeeOfSummary (cert.summary.bytes cert.bytes) with
      | none => return (none, c, s!"checkpoint {lo} carries no usable next-epoch committee")
      | some p =>
        com := p
        lastEoe := lo
  return (some com, c, "")

def p2pMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut peerArg := ""
  let mut peerIdHex := ""
  let mut seqText := "latest"
  let mut wantContents := false
  let mut wantPeers := false
  let mut wantVerify := false
  let mut wantFollow := false
  let mut followCount : Nat := 0
  let mut bundleArg := ""
  let mut timeoutMs : UInt64 := 10000
  let mut tcfg := Net.Transport.defaultUdpConfig
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print p2pUsage
      return
    else if k == "--contents" then
      wantContents := true
      i := i + 1
    else if k == "--peers" then
      wantPeers := true
      i := i + 1
    else if k == "--verify" then
      wantVerify := true
      i := i + 1
    else if k == "--follow" then
      wantFollow := true
      wantVerify := true
      i := i + 1
    else if k == "--sqpoll" then
      tcfg := { tcfg with trySqpoll := true }
      i := i + 1
    else
      if i + 1 >= argc then
        IO.eprint p2pUsage
        Sys.exit 2
      let v ← Sys.arg (i + 1)
      if k == "--peer" then
        peerArg := v
      else if k == "--peer-id" then
        peerIdHex := v
      else if k == "--seq" then
        seqText := v
      else if k == "--count" then
        followCount := ← Args.number k v
        wantFollow := true
        wantVerify := true
      else if k == "--transport" then
        match Net.Transport.Mode.parse v with
        | some m => tcfg := { tcfg with mode := m }
        | none => Args.die s!"--transport expects auto|xdp|io_uring|socket, got '{v}'"
      else if k == "--iface" then
        tcfg := { tcfg with iface := v }
      else if k == "--queue" then
        tcfg := { tcfg with queueId := (← Args.number k v).toUInt32 }
      else if k == "--gateway-mac" then
        match Net.Packet.MacAddr.parse v with
        | some mac => tcfg := { tcfg with gatewayMac := mac }
        | none => Args.die s!"--gateway-mac expects aa:bb:cc:dd:ee:ff, got '{v}'"
      else if k == "--bundle" then
        bundleArg := v
      else if k == "--timeout" then
        timeoutMs := (← Args.number k v).toUInt64
      else
        IO.eprint p2pUsage
        Sys.exit 2
      i := i + 2

  let mut targetId : AnemoWire.CheckpointId := .latest
  if seqText != "latest" then
    if !(Args.isNumber seqText) then
      Args.die s!"--seq expects a sequence number or 'latest', got '{seqText}'"
    targetId := .seq seqText.toNat!.toUInt64

  -- Connect via QUIC v1 + TLS 1.3 + Ed25519 X.509 + Anemo handshake
  let t0 ← IO.monoMsNow
  let mut connected := false
  let mut client := Anemo.emptyClient
  let mut peerLabel := ""
  let mut lastErr := ""
  if peerArg != "" then
    match splitHostPort peerArg with
    | none => Args.die s!"--peer expects HOST:PORT, got '{peerArg}'"
    | some (host, port) =>
      let ip ← Dns.resolve host
      if ip == 0 then
        Args.die s!"DNS resolve failed for '{host}'"
      let mut ep : Option ByteArray := none
      if peerIdHex != "" then
        let pb := peerIdHex.toUTF8
        let clean :=
          if pb.size >= 2 && pb[0]! == 48 && (pb[1]! == 120 || pb[1]! == 88) then
            String.fromUTF8! (pb.extract 2 pb.size)
          else peerIdHex
        if clean.toUTF8.size != 64 then
          Args.die s!"--peer-id expects 64 hex characters, got '{peerIdHex}'"
        ep := some (Hex.decode clean)
      let res ← Anemo.connectWithTransport tcfg ip port AnemoWire.mainnetServerName ep timeoutMs
      if res.ok then
        connected := true
        client := res.client
        peerLabel := s!"{host}:{port} ({Ip.toString ip})"
      else
        lastErr := res.err
  else
    for s in Anemo.mainnetSeeds do
      let res ← Anemo.connectSeedWithTransport tcfg s timeoutMs
      if res.ok then
        connected := true
        client := res.client
        peerLabel := s!"{s.host}:{s.port}"
        break
      else
        lastErr := s!"{s.host}:{s.port}: {res.err}"

  if !connected then
    Args.die s!"cannot connect to any Anemo peer: {lastErr}"

  let tConn ← IO.monoMsNow
  IO.println s!"peer         {peerLabel}"
  IO.println s!"peer_id      {Hex.encode client.peerId}"
  IO.println s!"packet_io    {client.transport.backend.name} ({client.transport.note})"
  IO.println s!"transport    QUIC v1 + TLS 1.3 (Ed25519 X.509) + Anemo handshake in {tConn - t0} ms"

  -- Discovery: GetKnownPeersV2
  if wantPeers then
    let kpRes ← Anemo.getKnownPeers client timeoutMs
    client := kpRes.client
    if !kpRes.ok then
      Anemo.close client
      Args.die s!"GetKnownPeersV2 failed: {kpRes.err}"
    let kp := kpRes.knownPeers
    let ownOk := kp.own.verify
    let mut sigOk := 0
    let mut dialable := 0
    let mut samples : Array String := #[]
    for p in kp.peers do
      if p.verify then
        sigOk := sigOk + 1
      let mut hasDial := false
      for addr in p.addresses do
        match AnemoWire.parseMultiaddr addr with
        | some _ =>
          hasDial := true
          if samples.size < 5 then
            samples := samples.push addr
        | none => pure ()
      if hasDial then
        dialable := dialable + 1
    IO.println s!"discovery    own_sig={if ownOk then "ok" else "BAD"}, {kp.peers.size} peers ({sigOk} Ed25519-verified, {dialable} dialable)"
    if samples.size > 0 then
      let mut line := "sample peers "
      for idx in [0:samples.size] do
        if idx > 0 then line := line ++ ", "
        line := line ++ samples[idx]!
      IO.println line

  -- Availability: GetCheckpointAvailability
  let mut tipSeq : UInt64 := 0
  let avRes ← Anemo.getCheckpointAvailability client timeoutMs
  client := avRes.client
  if avRes.ok then
    match Certified.ofBytes avRes.avail.highestSyncedSummary with
    | some hiCert =>
      let hiSm := Summary.parse hiCert.bytes hiCert.summary
      if hiSm.ok then
        tipSeq := hiSm.sequenceNumber
        IO.println s!"availability epoch {hiSm.epoch}, highest {hiSm.sequenceNumber}, lowest {avRes.avail.lowestAvailableCheckpoint}"
    | none => pure ()

  -- Summary: GetCheckpointSummary
  let sumRes ← Anemo.getCheckpointSummary client targetId timeoutMs
  client := sumRes.client
  if !sumRes.ok then
    Anemo.close client
    Args.die s!"GetCheckpointSummary failed: {sumRes.err}"
  if !sumRes.found then
    Anemo.close client
    Args.die s!"peer does not have checkpoint {seqText}"

  match Certified.ofBytes sumRes.bcs with
  | none =>
    Anemo.close client
    Args.die "received malformed CertifiedCheckpointSummary"
  | some cert =>
    let sm := Summary.parse cert.bytes cert.summary
    if !sm.ok then
      Anemo.close client
      Args.die "received malformed CheckpointSummary"
    match targetId with
    | .seq wantSeq =>
      if sm.sequenceNumber != wantSeq then
        Anemo.close client
        Args.die s!"sequence mismatch: requested {wantSeq}, peer returned {sm.sequenceNumber}"
    | _ => pure ()
    let si := SigInfo.parse cert.bytes cert.sig
    let dig := cert.digest
    let signers := Bitmap.members cert.bytes si.bitmap.off
    let cd := cert.bytes.extract sm.contentDigest (sm.contentDigest + 32)
    IO.println s!"checkpoint   {sm.sequenceNumber} (epoch {sm.epoch}, {signers.size} signers, {sumRes.bcs.size} bytes)"
    IO.println s!"digest       {Base58.encode dig} ({Hex.encode dig})"
    IO.println s!"contents_dig {Base58.encode cd}"
    IO.println s!"txs_total    {Fmt.thousands sm.networkTotalTransactions}"
    if sm.endOfEpoch then
      IO.println s!"end_of_epoch yes (next epoch {sm.epoch + 1}, {sm.committeeCount} validators, protocol {sm.nextProtocolVersion})"

    -- Optional: GetCheckpointContentsDigests + GetCheckpointContentsV2
    if wantContents then
      let digRes ← Anemo.getCheckpointContentsDigests client sm.sequenceNumber timeoutMs
      client := digRes.client
      if digRes.ok && digRes.found then
        let gotCd := Sui.contentsDigest digRes.bcs ⟨0, digRes.bcs.size⟩
        let cdMatch := gotCd == cd
        IO.println s!"digests      {Fmt.thousands digRes.bcs.size.toUInt64} bytes, CheckpointContents digest {if cdMatch then "MATCHES summary" else "MISMATCH"}"
        if !cdMatch then
          Anemo.close client
          Args.die "checkpoint contents digest does not match summary"
      let ctRes ← Anemo.getCheckpointContents client cd true timeoutMs
      client := ctRes.client
      if !ctRes.ok then
        Anemo.close client
        Args.die s!"GetCheckpointContentsV2 failed: {ctRes.err}"
      if !ctRes.found then
        IO.println "contents_v2  not available on this peer"
      else
        IO.println s!"contents_v2  {Fmt.thousands ctRes.bcs.size.toUInt64} bytes (VersionedFullCheckpointContents)"

    -- Optional: BLS12-381 verification
    if wantVerify then
      let path ← Startup.bundlePath bundleArg
      let bd := match (← Src.readWhole path) with
        | some b => Bundle.parse b
        | none => badBundle ByteArray.empty s!"cannot read {path}"
      if bd.err != "" then
        Anemo.close client
        Args.die s!"{path}: {bd.err}"
      let n := bd.entries.size
      let targetEpoch := sm.epoch
      let walkStop := min targetEpoch.toNat n
      if walkStop > 0 then
        let (t, walkMs) ← Walkers.run bd mainnetGenesisDigest 0 walkStop 8
        if t.err != "" || !t.done then
          Anemo.close client
          Args.die s!"epoch bundle verification failed: {if t.err != "" then t.err else "incomplete walk"}"
        IO.println s!"bundle       verified {t.checked} epoch certificates (0..{walkStop - 1}) in {walkMs} ms"
      let mut comOpt : Option PreparedCommittee := none
      let mut baseEoeSeq : UInt64 := 0
      if targetEpoch == 0 then
        -- Genesis committee
        let genBlob := bd.genesis.bytes bd.data
        let (why, gc) := Sui.genesisCommittee genBlob mainnetGenesisDigest
        if why == "" then
          comOpt := prepare gc
      else if targetEpoch.toNat <= n then
        match bd.nextCommittee (targetEpoch.toNat - 1) with
        | some (c, prev) =>
          comOpt := prepare c
          baseEoeSeq := prev.sequenceNumber
        | none => pure ()
      else if n > 0 then
        match bd.nextCommittee (n - 1) with
        | some (c, prev) =>
          comOpt := prepare c
          baseEoeSeq := prev.sequenceNumber
        | none => pure ()
      match comOpt with
      | none =>
        Anemo.close client
        Args.die s!"cannot load committee for epoch {targetEpoch} from {path}"
      | some baseCom =>
        let mut useCom := baseCom
        if useCom.committee.epoch < targetEpoch then
          let hi := if tipSeq > sm.sequenceNumber then tipSeq else sm.sequenceNumber
          let (advOpt, c2, err) ← advanceCommitteeP2p client useCom baseEoeSeq targetEpoch hi timeoutMs
          client := c2
          match advOpt with
          | none =>
            Anemo.close client
            Args.die s!"committee advance failed: {err}"
          | some cAdv => useCom := cAdv
        let v := cert.check useCom
        if !v.isOk then
          Anemo.close client
          Args.die s!"BLS certificate check FAILED: {v.name}"
        IO.println s!"certificate  VALID (epoch {useCom.committee.epoch}, {useCom.committee.keys.size} committee members, BLS12-381 pairing passed)"

        if wantFollow then
          Sys.blockStopSignals
          let mut curCom := useCom
          let mut prevSeq := sm.sequenceNumber
          let mut prevDig := dig
          let mut prevEoe := sm.endOfEpoch
          if prevEoe then
            match Follow.committeeOfSummary (cert.summary.bytes cert.bytes) with
            | some nc => curCom := nc
            | none =>
              Anemo.close client
              Args.die s!"end-of-epoch checkpoint {prevSeq} carries no usable committee"
          let mut accepted : Nat := 1
          while (followCount == 0 || accepted < followCount) do
            if (← Sys.stopRequested) then
              break
            let nextSeq := prevSeq + 1
            let tr0 ← IO.monoMsNow
            let sr ← Anemo.getCheckpointSummary client (.seq nextSeq) timeoutMs
            client := sr.client
            if !sr.ok then
              Anemo.close client
              Args.die s!"p2p follow failed at {nextSeq}: {sr.err}"
            if !sr.found then
              IO.sleep 150
              continue
            match Certified.ofBytes sr.bcs with
            | none =>
              Anemo.close client
              Args.die s!"malformed summary at {nextSeq}"
            | some nCert =>
              let nSm := Summary.parse nCert.bytes nCert.summary
              if !nSm.ok || nSm.sequenceNumber != nextSeq then
                Anemo.close client
                Args.die s!"sequence mismatch at {nextSeq}"
              if !nSm.hasPrevious || nCert.bytes.extract nSm.previousDigest (nSm.previousDigest + 32) != prevDig then
                Anemo.close client
                Args.die s!"chain break at {nextSeq}: previous_digest mismatch"
              let nv := nCert.check curCom
              if !nv.isOk then
                Anemo.close client
                Args.die s!"BLS check failed at {nextSeq}: {nv.name}"
              let nCd := nCert.bytes.extract nSm.contentDigest (nSm.contentDigest + 32)
              let mut ctNote := ""
              if wantContents then
                let dr ← Anemo.getCheckpointContentsDigests client nextSeq timeoutMs
                client := dr.client
                if !dr.ok then
                  Anemo.close client
                  Args.die s!"GetCheckpointContentsDigests failed at {nextSeq}: {dr.err}"
                if !dr.found then
                  Anemo.close client
                  Args.die s!"GetCheckpointContentsDigests not found at {nextSeq}"
                if Sui.contentsDigest dr.bcs ⟨0, dr.bcs.size⟩ != nCd then
                  Anemo.close client
                  Args.die s!"contents digest mismatch at {nextSeq}"
                ctNote := s!", contents {dr.bcs.size}B ok"
              let nDig := nCert.digest
              let nSi := SigInfo.parse nCert.bytes nCert.sig
              let nSigners := Bitmap.members nCert.bytes nSi.bitmap.off
              let tr1 ← IO.monoMsNow
              IO.println s!"p2p accepted {nextSeq} epoch {nSm.epoch} signers {nSigners.size} digest {Base58.encode nDig}{ctNote} ({tr1 - tr0} ms)"
              prevSeq := nextSeq
              prevDig := nDig
              prevEoe := nSm.endOfEpoch
              accepted := accepted + 1
              if prevEoe then
                match Follow.committeeOfSummary (nCert.summary.bytes nCert.bytes) with
                | some nc =>
                  curCom := nc
                  IO.println s!"p2p epoch {nSm.epoch} ended at {nextSeq}: installed committee for epoch {nc.committee.epoch} ({nc.committee.keys.size} members)"
                | none =>
                  Anemo.close client
                  Args.die s!"end-of-epoch checkpoint {nextSeq} carries no usable committee"
          IO.println s!"p2p follow   done: {accepted} consecutive checkpoints verified over QUIC v1 / Anemo (head {prevSeq})"

  Anemo.close client
