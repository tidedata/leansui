import Sui.Follow
import Encoding.Hex

/-! The follower over local files: `leansui follow --dir tests/fixtures/binpb --from 342451157`,
in one process.

The trust comes from the bundle: a trusted start at the end of epoch 1302 (`--trust-checkpoint
342086715:39c146bf…`) gives epoch 1303's committee. Then checkpoints 342451157 to 342451161 go
through the code the tiles run: the scheduler hands out sequence numbers within a window of 3,
`checkRaw` verifies each (zstd, conversion, decode, certificate, contents, transactions, output
objects), and the committer accepts them in order, checking each link. Completions are taken in
reverse order to show the commit order holds. 342451161 is of epoch 1304: it is parked until
342451160, the last of epoch 1303, is accepted and installs the next committee.

Then the same over `.chk` blobs, the refusals (damaged bytes, the wrong file, a broken link, an
unknown epoch), the window's bounds, the result encoding, and the tip search.

Last, the supervisor's loop against a scripted source (`simulate`): 300 synthetic checkpoints
over three epochs, published one every 60 ms from a head start of 60, four fetch tiles with
random latencies and 4% network errors, verify results arriving in any order, one checkpoint
served with bad bytes twice, one that fails on the network three times, and one first served from
a fork (it verifies, but does not link). The commit must still be every checkpoint, in order,
each linked to the one before. -/

open Sui
open Follow

def short (b : ByteArray) : String := Hex.encode (b.extract 0 8)

def optStr (o : Option UInt64) : String :=
  match o with
  | none => "none"
  | some v => toString v

def listStr (a : Array UInt64) : String := Id.run do
  let mut s := ""
  for v in a do
    s := s ++ (if s == "" then "" else " ") ++ toString v
  return s

def readCheckpoint (dir : String) (seq : UInt64) (proto : Bool) : IO ByteArray :=
  IO.FS.readBinFile s!"{dir}/{seq}{if proto then ".binpb.zst" else ".chk"}"

structure Run where
  sched : Sched
  head : Head
  cs : Committees
  /-- Checkpoints of an epoch whose committee is not here yet: the sequence numbers. -/
  parked : Array UInt64
  log : Array String

/-- Commits whatever is ready, in order. -/
def commitReady (r0 : Run) (nowMs : Nat) : Run := Id.run do
  let mut r := r0
  let mut more := true
  while more do
    match r.sched.ready with
    | none => more := false
    | some c =>
      let (code, h) := r.head.accept c
      if code != vOk then
        let (fails, s) := r.sched.refetch nowMs
        r := { r with sched := s, log := r.log.push s!"{c.seq} refused: {verdictName code} {c.detail} (refusal {fails}), fetched again" }
        more := false
      else
        let mut line := s!"{c.seq} epoch {c.epoch} {c.txs} txs digest {short c.digest}… ok"
        if c.endOfEpoch then
          match committeeOfSummary c.eoeSummary with
          | none => line := line ++ "; end of epoch, but no usable committee"
          | some p =>
            r := { r with cs := r.cs.add p }
            line := line ++ s!"; end of epoch {c.epoch}: committee {p.committee.epoch} installed ({p.committee.keys.size} members)"
        r := { r with head := h, sched := r.sched.advance, log := r.log.push line }
  return r

def follow (dir : String) (proto : Bool) (cs : Committees) (first stop : UInt64) (window : Nat) : IO Run := do
  let mut sched := (Sched.create first window 2).sawTip (stop - 1)
  sched := { sched with stop := stop }
  let mut r : Run := ⟨sched, Head.start 1303, cs, #[], #[]⟩
  let mut rounds := 0
  while r.sched.base < stop && rounds < 20 do
    rounds := rounds + 1
    -- hand out everything the window allows
    let mut batch : Array UInt64 := #[]
    let mut more := true
    while more do
      match r.sched.wanted 0 with
      | none => more := false
      | some q =>
        batch := batch.push q
        r := { r with sched := r.sched.assign q }
    -- complete them last first
    let mut i := batch.size
    while i > 0 do
      i := i - 1
      let q := batch[i]!
      let raw ← readCheckpoint dir q proto
      r := { r with sched := r.sched.fetched q }
      let c ← checkRaw r.cs q raw proto
      if c.verdict == vNoCommittee then
        r := { r with parked := r.parked.push q, log := r.log.push s!"{q} is of epoch {c.epoch}: parked until its committee arrives" }
      else
        r := { r with sched := r.sched.checked c }
      r := commitReady r 0
      -- a committee may have arrived: retry what was parked
      let mut still : Array UInt64 := #[]
      for p in r.parked do
        let c2 ← checkRaw r.cs p (← readCheckpoint dir p proto) proto
        if c2.verdict == vNoCommittee then
          still := still.push p
        else
          r := { r with sched := r.sched.checked c2, log := r.log.push s!"{p} verified now that committee {c2.epoch} is here" }
      r := { r with parked := still }
      r := commitReady r 0
  return r

-- ------------------------------------------------------------------ a scripted source

def lcg (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def pick (x : UInt64) (n : Nat) : Nat := ((x >>> 33) % n.toUInt64).toNat

def hText (o : Option (UInt64 × Nat)) : String :=
  match o with
  | some (q, t) => s!"{q} from tile {t}"
  | none => "none"

def sameBytesList (a b : Array ByteArray) : Bool := Id.run do
  if a.size != b.size then
    return false
  for i in [0:a.size] do
    if a[i]! != b[i]! then
      return false
  return true

def sameWords (a b : Array UInt64) : Bool := Id.run do
  if a.size != b.size then
    return false
  for i in [0:a.size] do
    if a[i]! != b[i]! then
      return false
  return true

/-- Synthetic checkpoint digests: 32 bytes from the sequence number (another chain for a fork). -/
def fakeDigest (i : UInt64) (fork : Bool) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for k in [0:4] do
    b := Fast.push64 b (i * 0x9E3779B97F4A7C15 + k.toUInt64 + (if fork then 77 else 0))
  return b

/-- What a verify tile would report for synthetic checkpoint `seq`: 100 checkpoints per epoch,
the last of each ending it. -/
def fakeChecked (seq : UInt64) (verdict : Nat) (fork : Bool) : Checked :=
  ⟨seq, verdict, (if verdict == vOk then "" else "transaction 0"), seq / 100, seq % 100 == 99,
    1700000000000 + seq * 250, seq % 7, seq, fakeDigest seq fork, fakeDigest (seq - 1) fork,
    ByteArray.empty, 1000, 4000, noTiming, 0, 0, 0, false, ByteArray.empty, false, Array.replicate 8 0, 0, ByteArray.empty, ByteArray.empty⟩

/-- A request on its way: fetched by `tile` until `doneAt`, then (if a hit) verified until `verifyAt`. -/
structure Job where
  seq : UInt64
  tile : Nat
  doneAt : Nat
  verifyAt : Nat
  checked : Checked
  deriving Inhabited

/-- Checkpoints published by time `t` (ms): up to `1060 + t / 60`, at most 1299. -/
def published (t : Nat) : UInt64 := min 1299 (1060 + (t / 60).toUInt64)

def simulate : IO Unit := do
  let nf := 4
  let mut sched := { (Sched.create 1000 32 2) with stop := 1300 }
  let mut head := Head.start 10
  let mut loads : Array Nat := Array.replicate nf 0
  let mut busy : Array Nat := Array.replicate nf 0
  let mut fetching : Array Job := #[]
  let mut verifying : Array Job := #[]
  let mut rng : UInt64 := 2026
  let mut now := 0
  let mut requests := 0
  let mut hits := 0
  let mut misses := 0
  let mut errors := 0
  let mut accepted := 0
  let mut outOfOrder := 0
  let mut expected : UInt64 := 1000
  let mut maxFlight := 0
  let mut maxWaiting := 0
  let mut badServed := 0
  let mut netFails1211 := 0
  let mut forkServed := false
  let mut epochEnds := 0
  let mut lastDone := 0
  let mut log : Array String := #[]
  while sched.base < 1300 && now < 120000 do
    -- fetches that completed
    let mut still : Array Job := #[]
    for j in fetching do
      if j.doneAt > now then
        still := still.push j
        continue
      loads := loads.set! j.tile (loads[j.tile]! - 1)
      rng := lcg rng
      let netErr := pick rng 100 < 4 || (j.seq == 1211 && netFails1211 < 3)
      if netErr then
        if j.seq == 1211 then
          netFails1211 := netFails1211 + 1
        errors := errors + 1
        sched := sched.fetchFailed j.seq now
      else if j.seq > published j.doneAt then
        misses := misses + 1
        sched := sched.missed j.seq now 100
      else
        hits := hits + 1
        sched := sched.fetched j.seq
        rng := lcg rng
        let mut verdict := vOk
        let mut fork := false
        if j.seq == 1137 && badServed < 2 then
          verdict := vDigestMismatch
          badServed := badServed + 1
        if j.seq == 1250 && !forkServed then
          fork := true
          forkServed := true
        verifying := verifying.push { j with verifyAt := now + 5 + pick rng 45, checked := fakeChecked j.seq verdict fork }
    fetching := still
    -- verify results, in whatever order they finish
    let mut stillV : Array Job := #[]
    for j in verifying do
      if j.verifyAt > now then
        stillV := stillV.push j
      else
        if j.seq != sched.base then
          outOfOrder := outOfOrder + 1
        sched := sched.checked j.checked
    verifying := stillV
    if sched.waiting > maxWaiting then
      maxWaiting := sched.waiting
    -- the commit, in order
    let mut more := true
    while more do
      let st := commitNext sched head now
      sched := st.sched
      head := st.head
      if st.kind == commitNothing then
        more := false
      else if st.kind == commitAccepted then
        if st.checked.seq != expected then
          log := log.push s!"OUT OF ORDER: {st.checked.seq}, expected {expected}"
        expected := st.checked.seq + 1
        accepted := accepted + 1
        lastDone := now
        if st.checked.endOfEpoch then
          epochEnds := epochEnds + 1
      else
        log := log.push s!"t={now} ms: {st.checked.seq} refused ({verdictName st.code}), refusal {st.refusals}{if st.kind == commitFatal then ", fatal" else ""}"
        more := false
    -- hand out requests
    let mut give := true
    while give do
      match sched.wanted now with
      | none => give := false
      | some q =>
        let t := pickTile loads 3
        if t >= nf then
          give := false
        else
          rng := lcg rng
          let start := if busy[t]! > now then busy[t]! else now
          let done := start + 20 + pick rng 180
          busy := busy.set! t done
          loads := loads.set! t (loads[t]! + 1)
          fetching := fetching.push ⟨q, t, done, 0, default⟩
          sched := sched.assign q
          requests := requests + 1
    if sched.inFlight > maxFlight then
      maxFlight := sched.inFlight
    now := now + 5
  for l in log do
    IO.println l
  IO.println s!"accepted {accepted} of 300, in order: {expected == 1300}; last {head.prev.sequenceNumber}, linked to the scripted chain: {head.prev.digest == fakeDigest 1299 false}; epochs ended {epochEnds}, now at epoch {head.epoch}"
  IO.println s!"requests {requests}: {hits} fetched, {misses} not there yet (polled), {errors} network errors"
  IO.println s!"results out of order {outOfOrder}; at most {maxFlight} in flight, {maxWaiting} waiting for an earlier one"
  IO.println s!"finished at {lastDone} ms; the last checkpoint was published at {(1299 - 1060) * 60} ms"

def main : IO Unit := do
  let bd := Bundle.parse (← IO.FS.readBinFile "data/epochs/mainnet.epochs")
  let trusted := Hex.decode "39c146bf562aa6cccc8f6826f0477f6e764bf785f899121cdc607d9ba8176d99"
  let w := Walk.trusted bd 342086715 trusted
  IO.println s!"trusted checkpoint 342086715 (end of epoch 1302): {if w.err == "" then "committee " ++ toString w.epoch else w.err}"
  let cs := Committees.single w.committee

  let t0 ← IO.monoMsNow
  IO.println "-- tests/fixtures/binpb, window 3, completions in reverse"
  let r ← follow "tests/fixtures/binpb" true cs 342451157 342451162 3
  for l in r.log do
    IO.println l
  IO.println s!"accepted {r.head.accepted} checkpoints, {r.head.txs} transactions; now at epoch {r.head.epoch}, next {r.sched.base}"
  let t1 ← IO.monoMsNow
  IO.eprintln s!"binpb: {t1 - t0} ms"

  IO.println "-- tests/fixtures/chk, window 1"
  let r2 ← follow "tests/fixtures/chk" false r.cs 342451157 342451162 1
  for l in r2.log do
    IO.println l
  IO.println s!"same last digest as from the protos: {r2.head.prev.digest == r.head.prev.digest}"
  let t2 ← IO.monoMsNow
  IO.eprintln s!"chk: {t2 - t1} ms"

  IO.println "-- refusals"
  let z158 ← readCheckpoint "tests/fixtures/binpb" 342451158 true
  let c159 ← checkRaw r.cs 342451158 (← readCheckpoint "tests/fixtures/binpb" 342451159 true) true
  IO.println s!"158 asked, 159's file given: {verdictName c159.verdict} ({c159.detail})"
  let cut ← checkRaw r.cs 342451158 (z158.extract 0 (z158.size - 100)) true
  IO.println s!"158 cut short: {verdictName cut.verdict} ({cut.detail})"
  let blob ← readCheckpoint "tests/fixtures/chk" 342451158 false
  let ix := (index blob).idx
  let flipSig := blob.set! (ix.sig.off + 8 + 47) (blob[ix.sig.off + 8 + 47]! ^^^ 1)
  let cs1 ← checkRaw r.cs 342451158 flipSig false
  IO.println s!"158 with a signature bit flipped: {verdictName cs1.verdict}"
  let tx := ix.txs[3]!
  let flipTx := blob.set! (tx.data.off + 40) (blob[tx.data.off + 40]! ^^^ 1)
  let cs2 ← checkRaw r.cs 342451158 flipTx false
  IO.println s!"158 with a bit flipped in transaction 3: {verdictName cs2.verdict} ({cs2.detail})"
  let onlyOld := Committees.single w.committee
  let c161 ← checkRaw onlyOld 342451161 (← readCheckpoint "tests/fixtures/chk" 342451161 false) false
  IO.println s!"161 with only committee 1303 held: {verdictName c161.verdict} ({c161.detail})"
  -- links
  let c157 ← checkRaw r.cs 342451157 (← readCheckpoint "tests/fixtures/chk" 342451157 false) false
  let c158 ← checkRaw r.cs 342451158 blob false
  let c159b ← checkRaw r.cs 342451159 (← readCheckpoint "tests/fixtures/chk" 342451159 false) false
  let (a1, h1) := (Head.start 1303).accept c157
  let (a2, _) := h1.accept c159b
  IO.println s!"157 then 159: {verdictName a1}, then {verdictName a2}"
  let (a3, h3) := h1.accept c158
  let (a4, _) := h3.accept c158
  IO.println s!"157, 158, then 158 again: {verdictName a3}, then {verdictName a4}"
  let (a5, _) := (Head.start 1304).accept c157
  IO.println s!"157 as the first checkpoint of epoch 1304: {verdictName a5}"
  -- the bad-bytes path through the scheduler: refused, fetched again, accepted
  let mut s := (Sched.create 342451158 4 2).sawTip 342451161
  s := s.assign 342451158
  s := s.fetched 342451158
  s := s.checked cs2
  match s.ready with
  | none => IO.println "no result for 158"
  | some c =>
    let (code, _) := h1.accept c
    let (fails, s2) := s.refetch 1000
    IO.println s!"scheduler: 158 {verdictName code}, refusal {fails}; fetched again after {(s2.slot 342451158).retryAt - 1000} ms: wanted {optStr (s2.wanted 1000)} at 1000 ms, {optStr (s2.wanted 1100)} at 1100 ms"
  -- a checkpoint its verify tile parked for the committee of its epoch (161 while only 1303's is
  -- held): refused when the chain is not in that epoch (a summary claiming a later epoch must not
  -- hold the chain), waited for once it is, and then replaced by the tile's real result
  let c160 ← checkRaw r.cs 342451160 (← readCheckpoint "tests/fixtures/chk" 342451160 false) false
  let c161ok ← checkRaw r.cs 342451161 (← readCheckpoint "tests/fixtures/chk" 342451161 false) false
  let sp := ((((Sched.create 342451161 4 2).sawTip 342451161).assign 342451161).fetched 342451161).checked c161
  let mid := commitNext sp (Head.ofPrev ⟨c160.digest, 342451160, 1303, false⟩) 1000
  IO.println s!"parked 161 after a 160 that does not end epoch 1303: kind {mid.kind} (refused {commitRefused}), {verdictName mid.code}, refusal {mid.refusals}"
  let hEnd := Head.ofPrev ⟨c160.digest, 342451160, 1303, true⟩
  let wait := commitNext sp hEnd 1000
  IO.println s!"parked 161 after the end of epoch 1303: kind {wait.kind} (nothing {commitNothing}), still to commit {wait.sched.base}"
  let done := commitNext (wait.sched.checked c161ok) wait.head 1000
  IO.println s!"then the tile's result under committee 1304: kind {done.kind} (accepted {commitAccepted}), {verdictName done.code}, next {done.sched.base}"

  IO.println "-- user signatures (epoch 1303, protocol 140)"
  let obj ← IO.FS.readBinFile "tests/fixtures/usersig/authstate-342086723.obj"
  let jw := match UserSigJwk.ofObject obj ⟨0, obj.size⟩ with
    | some j => j
    | none => ZkLogin.Jwks.empty
  let u : UserCtx := ⟨true, #[1303], #[140], true, 1303, 1, UserSigJwk.State.start jw, #[]⟩
  let u157 ← checkRawWith r.cs u 342451157 (← readCheckpoint "tests/fixtures/chk" 342451157 false) false
  IO.println s!"157 with the JWK set ({jw.iss.size} keys): {verdictName u157.verdict}, {u157.userSigs} signatures (zkLogin {u157.byFlag[5]!}), JWK generation {u157.jwkGen}, changed {u157.jwkChanged}"
  let b159 ← readCheckpoint "tests/fixtures/chk" 342451159 false
  let u159 ← checkRawWith r.cs u 342451159 b159 false
  IO.println s!"159 with the JWK set: {verdictName u159.verdict}, {u159.userSigs} signatures (zkLogin {u159.byFlag[5]!})"
  let noJwk ← checkRawWith r.cs { u with hasJwks := false } 342451159 b159 false
  IO.println s!"159 with no JWK set: {verdictName noJwk.verdict} ({noJwk.detail})"
  let oldEpoch ← checkRawWith r.cs { u with jwkEpoch := 1302 } 342451157 (← readCheckpoint "tests/fixtures/chk" 342451157 false) false
  IO.println s!"157 with epoch 1302's JWK set: {verdictName oldEpoch.verdict}, JWK generation {oldEpoch.jwkGen}"
  -- an envelope signature is not under any digest, but the contents' copy is: a changed one is
  -- bytes a source changed (a digest mismatch), not a signature the validators checked
  let mut firstUser := 0
  for i in [0:ix.txs.size] do
    let sg := UserSig.txSigners blob ix.txs[i]!.data.off ix.txs[i]!.data.stop
    if firstUser == 0 && sg.ok && !sg.isSystem then
      firstUser := i
  let s0 := ix.sigs[ix.txs[firstUser]!.sigFirst]!
  let sigAt := (Bcs.length blob (Bcs.start s0.off)).cur.pos + 10
  let flipUser := blob.set! sigAt (blob[sigAt]! ^^^ 1)
  let u158 ← checkRawWith r.cs u 342451158 flipUser false
  IO.println s!"158 with a bit flipped in a user signature: {verdictName u158.verdict} ({u158.detail})"
  IO.println s!"158's envelopes carry the contents' signatures: {uncertifiedSigs blob ix == ix.txs.size}; flipped: from transaction {uncertifiedSigs flipUser ix}"
  let noPv ← checkRawWith r.cs { u with epochs := #[1302], pvs := #[139] } 342451158 blob false
  IO.println s!"158 with no protocol version for epoch 1303: {verdictName noPv.verdict} ({noPv.detail})"
  -- the supervisor's side: made under generation 1, committed under generation 2
  let mut us := (Sched.create 342451158 4 2).sawTip 342451161
  us := (us.assign 342451158).fetched 342451158
  us := us.checked noPv
  let st1 := commitNextGen us h1 1000 2
  IO.println s!"commit under generation 2 of a failure made under 1: kind {st1.kind} (reverify {commitReverify}), refusals {(st1.sched.slot 342451158).badFails}, wanted {optStr (st1.sched.wanted 1000)}"
  let st2 := commitNextGen us h1 1000 1
  IO.println s!"the same under generation 1: kind {st2.kind} (refused {commitRefused}), {verdictName st2.code}"
  let st2b := commitNextGen ((((Sched.create 342451158 4 2).sawTip 342451161).assign 342451158).checked u158) h1 1000 2
  IO.println s!"a changed envelope signature made under generation 1, committed under 2: kind {st2b.kind} (refused {commitRefused}), {verdictName st2b.code}"
  let st3 := commitNextGen ((((Sched.create 342451158 4 2).sawTip 342451161).assign 342451158).checked { c158 with jwkGen := 1 }) h1 1000 2
  IO.println s!"a pass made under generation 1, committed under 2: kind {st3.kind} (accepted {commitAccepted})"
  let jm := jwkMessage true 1304 7 (UserSigJwk.State.start jw)
  let u2 := UserCtx.off.applyMessage jm
  IO.println s!"JWK message: {jm.size} bytes; back: has {u2.hasJwks}, epoch {u2.jwkEpoch}, generation {u2.gen}, {u2.state.active.iss.size} keys, same {sameBytesList u2.state.active.n jw.n && sameBytesList u2.state.base.kid jw.kid}"
  let u3 := ((((u.addEpoch 1304 141).addEpoch 1305 142).addEpoch 1306 142).addEpoch 1307 143)
  IO.println s!"protocol versions kept: {u3.epochs.size} (epoch 1303 {optStr (u3.pvOf 1303)}, 1307 {optStr (u3.pvOf 1307)})"

  IO.println "-- no JWK set at the start of an epoch (mainnet epoch 1323; its end of epoch 1322 wrote none)"
  let pv1323 := match bd.certified 1322 with
    | some c => (Summary.parse c.bytes c.summary).nextProtocolVersion
    | none => 0
  let o179 ← openRaw 349229179 (← IO.FS.readBinFile "tests/fixtures/usersig/jwkupdate-349229179.binpb.zst") true
  let o212 ← openRaw 349229212 (← IO.FS.readBinFile "tests/fixtures/usersig/zklogin-349229212.binpb.zst") true
  let none0 : UserCtx := ⟨true, #[1323], #[pv1323], false, 1323, 1, ⟨ZkLogin.Jwks.empty, ZkLogin.Jwks.empty⟩, #[]⟩
  let w179 := userSignatures none0 o179.blob o179.idx 1323
  IO.println s!"349229179 (an AuthenticatorStateUpdate) with no set: {w179.bad} failed, changed {w179.changed}, a set held after it {w179.has}, {w179.state.active.iss.size} keys"
  let z0 := userSignatures none0 o212.blob o212.idx 1323
  IO.println s!"349229212 with no set: {z0.bad} failed (transaction {z0.firstBad}: {z0.reason})"
  let z1 := userSignatures { none0 with hasJwks := w179.has, state := w179.state } o212.blob o212.idx 1323
  IO.println s!"349229212 with the set 349229179 wrote: {z1.bad} failed, {z1.checked} signatures (zkLogin {z1.byFlag[5]!})"
  let com1323 := match bd.nextCommittee 1322 with
    | some (com, _) => prepare com
    | none => none
  match com1323 with
  | none => IO.println "no committee for epoch 1323 in the bundle"
  | some p =>
    let v179 := Checked.decode (← verifyOpenedWith p none0 o179).encode
    IO.println s!"349229179 verified under committee 1323 with no set: {verdictName v179.verdict}, changed {v179.jwkChanged}, has {v179.jwkHas} (through the result record)"
    let v212 ← verifyOpenedWith p none0 o212
    IO.println s!"349229212 the same: {verdictName v212.verdict} ({v212.detail}), has {v212.jwkHas}"

  IO.println "-- address aliases (mainnet checkpoint 349802530, transaction 100)"
  let az ← IO.FS.readBinFile "tests/fixtures/usersig/alias-349802530.binpb.zst"
  let oa ← openRaw 349802530 az true
  let ab := oa.blob
  let aix := oa.idx
  let pins := contentPins ab aix
  let atx := aix.txs[100]!
  let asg := UserSig.txSigners ab atx.data.off atx.data.stop
  let signer := asg.signers[0]!
  let (_, ap) := UserSig.parse (UserSig.sigBytes ab aix.sigs[atx.sigFirst]!)
  let (_, signedBy) := UserSig.address ap
  let pin := pins[100]![0]!
  IO.println s!"opened: {verdictName oa.verdict}; contents pin version {pin} for signer {Hex.encode signer}, signed by {Hex.encode signedBy}, alias object {Hex.encode (aliasObjectId signer)}"
  let ua : UserCtx := ⟨true, #[1324], #[142], true, 1324, 1, UserSigJwk.State.start jw, #[]⟩
  let r0 := userSignatures ua ab aix 1324
  IO.println s!"version not held: {r0.bad} failed, {r0.aliasMissing} signer checked without its alias list"
  let r1 := userSignatures { ua with aliases := #[⟨aliasObjectId signer, pin, #[signedBy]⟩] } ab aix 1324
  IO.println s!"held, listing the address that signed: {r1.bad} failed, {r1.aliasMissing} without its list"
  let r2 := userSignatures { ua with aliases := #[⟨aliasObjectId signer, pin, #[signer]⟩] } ab aix 1324
  IO.println s!"held, listing only the signer itself: {r2.bad} failed (transaction {r2.firstBad}: {r2.reason})"
  let r3 := userSignatures { ua with aliases := #[⟨aliasObjectId signer, pin + 1, #[signer]⟩] } ab aix 1324
  IO.println s!"another version held: {r3.bad} failed, {r3.aliasMissing} without its list"

  IO.println "-- the window"
  let mut ws := (Sched.create 100 8 2).sawTip 103
  let mut out : Array UInt64 := #[]
  let mut more := true
  while more do
    match ws.wanted 0 with
    | none => more := false
    | some q =>
      out := out.push q
      ws := ws.assign q
  IO.println s!"base 100, window 8, tip 103 (ahead starts at the whole window): handed out {listStr out}, in flight {ws.inFlight}"
  ws := ws.notYet 105 0 100
  ws := ws.fetchFailed 101 0
  ws := ws.fetchFailed 101 0
  IO.println s!"101 failed (a second report for it is ignored: it is no longer being fetched): retry after {(ws.slot 101).retryAt} ms"
  ws := (ws.assign 101).fetchFailed 101 0
  IO.println s!"105 not there yet, 101 failed twice: wanted at 50 ms {optStr (ws.wanted 50)}, at 150 ms {optStr (ws.wanted 150)}, at 250 ms {optStr (ws.wanted 250)}"
  ws := ws.fetched 104
  IO.println s!"104 arrived after a miss above the tip: tip {ws.tip}, ahead {ws.ahead}, limit {ws.limit}"
  ws := ws.fetched 106
  IO.println s!"106 arrived, at the edge (a burst): tip {ws.tip}, ahead {ws.ahead}, limit {ws.limit}"
  let hs := ((Sched.create 500 8 2).sawTip 510).assignTo 500 2 1000
  IO.println s!"hedge (500 with tile 2 since 1000 ms, after 1500 ms): at 2000 ms {hText (hs.hedge 2000 1500)}, at 2500 ms {hText (hs.hedge 2500 1500)}, once marked {hText (hs.markHedged.hedge 9000 1500)}; another tile than 2 of loads 0 0 0: {pickTileExcept #[0, 0, 0] 3 2}, of 0: {pickTileExcept #[0] 3 0}"
  IO.println s!"backoff: {backoffMs 0} {backoffMs 1} {backoffMs 2} {backoffMs 5} {backoffMs 6} {backoffMs 40} ms"

  IO.println "-- the result record"
  let c160 ← checkRaw r.cs 342451160 (← readCheckpoint "tests/fixtures/binpb" 342451160 true) true
  let back := Checked.decode c160.encode
  let same := back.seq == c160.seq && back.verdict == c160.verdict && back.epoch == c160.epoch &&
    back.endOfEpoch == c160.endOfEpoch && back.timestampMs == c160.timestampMs && back.txs == c160.txs &&
    back.networkTxs == c160.networkTxs && back.digest == c160.digest && back.previous == c160.previous &&
    back.eoeSummary == c160.eoeSummary && back.rawBytes == c160.rawBytes && back.blobBytes == c160.blobBytes &&
    back.timing.blsUs == c160.timing.blsUs && back.detail == c160.detail &&
    back.jwkGen == c160.jwkGen && back.jwkChanged == c160.jwkChanged && back.jwkState == c160.jwkState &&
    sameWords back.byFlag c160.byFlag
  IO.println s!"160 encoded in {c160.encode.size} bytes ({c160.eoeSummary.size} of them its summary), decoded unchanged: {same}"
  IO.println s!"160: {c160.rawBytes} bytes compressed, {c160.blobBytes} as a blob, timestamp {c160.timestampMs}, {c160.networkTxs} transactions since genesis"

  IO.println "-- the tip search (checkpoints 5000 to 123456 exist)"
  let guesses : Array UInt64 := #[100000, 123456, 123457, 200000, 900000, 5000, 4000]
  for g in guesses do
    let mut t := TipSearch.start g 1000
    while !t.done do
      let p := t.probe
      t := t.feed (p >= 5000 && p <= 123456)
    IO.println s!"guess {g}: {if t.found then "tip " ++ toString t.lo else "not found"} after {t.probes} probes"

  IO.println "-- messages between the tiles"
  let n : Notice := ⟨342451158, noticeMiss, 3, 1, 404, 0, 120345, "not there"⟩
  let n2 := Notice.decode n.encode
  IO.println s!"notice decoded unchanged: {n2.seq == n.seq && n2.kind == n.kind && n2.tile == n.tile && n2.source == n.source && n2.status == n.status && n2.us == n.us && n2.detail == n.detail}"
  let rq := requestBytes 342451158 5
  IO.println s!"request: {rq.size} bytes, seq {Fast.le64 rq 0}, attempt {Fast.le64 rq 8}"
  let tg := dataTag 349820729 (tagProto ||| tagInFile)
  IO.println s!"data tag: seq {tagSeq tg}, flags {tagFlags tg}"
  IO.println s!"pick a fetch tile: loads 2 0 1 -> {pickTile #[2, 0, 1] 3}; 3 3 2 -> {pickTile #[3, 3, 2] 3}; 3 3 3 -> {pickTile #[3, 3, 3] 3} (none)"

  IO.println "-- the supervisor against a scripted source"
  let t3 ← IO.monoMsNow
  simulate
  let t4 ← IO.monoMsNow
  IO.eprintln s!"simulation: {t4 - t3} ms"
