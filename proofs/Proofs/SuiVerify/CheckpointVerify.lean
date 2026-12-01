import Proofs.Prelude
import Sui.Verify
import Sui.VerifyBls
import Sui.Bundle

/-!
# Formal Verification of Checkpoint Verification, BLS Certification & Epoch Bundles

Kernel-checked Lean 4.36.0 proofs covering three production modules:
* `Sui.Verify` — exact chain continuity (`chainStep_iff`), committee certification soundness
  (`certify_ok_iff` — matching epoch, in-bounds nonzero-stake bitmap indices, quorum stake
  `≥ 6667` implying `3 * stake ≥ 2 * totalVotingPower`, and `bls.valid = true`), full checkpoint
  verification soundness (`verifyIndexed_ok_iff`, `verifyCheckpoint_ok_iff`), transaction digest
  header verification (`verifyTransactions_ok_header`), `certRequest` message/signature binding,
  and 72-byte output object reference invariants (`mkRef_size`, `outputRefWith_size`).
* `Sui.VerifyBls` — `prepare` soundness, `blsCheck_valid_iff`, `beforePairing` short-circuit
  invariance, and the crown-jewel `verifyCheckpointBls_ok_iff` proving `.ok` strictly requires
  valid BCS decoding, chain continuity, epoch match, valid nonzero-stake bitmap, quorum stake,
  passing BLS12-381 aggregate signature verification, contents digest match, and transaction digests.
* `Sui.Bundle` — `Certified.ofBytes` exact consumption, `checkCertificate_ok_iff`,
  `genesisCommittee_ok_sound` (anchored to `anchor`), `checkEntry_ok_sound`, `prepareCached`,
  `Walk.genesis`, `Walk.advance`, `Walk.step`, `Walk.trusted`, `Bundle.parse` header checks,
  `WalkShare.encode` sizing, and the **inductive chain-of-trust theorem**
  (`walkSteps_chain_of_trust`) over arbitrarily many epochs from genesis.

All proofs use zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.
-/

namespace Proofs.SuiVerify.CheckpointVerify

open Sui

-- ============================================================================
-- Shared Helpers
-- ============================================================================

private theorem push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16
  rw [ByteArray.size_push, ByteArray.size_push]

private theorem push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32
  rw [push16_size, push16_size]

private theorem push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64
  rw [push32_size, push32_size]

private theorem array_forIn_eq_list_forIn {α β : Type} (a : Array α) (b : β)
    (f : α → β → Id (ForInStep β)) :
    forIn (m := Id) a b f = forIn (m := Id) a.toList b f := by
  cases a
  simp

private theorem toString_str (s : String) : toString s = s := rfl

private theorem nonempty_str_eq_empty_elim {s : String} (h : s = "") (hlen : s.length > 0) : False := by
  rw [h] at hlen
  have h0 : ("").length = 0 := rfl
  omega

-- ============================================================================
-- Section 1: Sui.Verify — Chain Continuity, Quorum Certification & Verification
-- ============================================================================

/-- `What.name` is strictly injective across all 8 digest-mismatch categories. -/
theorem what_name_injective : Function.Injective Sui.What.name := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [Sui.What.name] at h)

/-- `Verdict.isOk` is `true` if and only if the verdict is `.ok`. -/
theorem verdict_isOk_iff (v : Verdict) : v.isOk = true ↔ v = .ok := by
  cases v <;> simp [Verdict.isOk]

/-- `Verdict.name v = "ok"` if and only if `v = .ok`. -/
theorem verdict_name_ok_iff (v : Verdict) : v.name = "ok" ↔ v = .ok := by
  cases v with
  | ok => simp [Verdict.name]
  | decode | badSignature | insufficientStake | badBitmap | epochMismatch | chainBreak =>
    simp [Verdict.name]
  | digestMismatch w i =>
    constructor
    · intro h
      unfold Verdict.name at h
      have hlen : ("digest_mismatch/" ++ w.name ++ "/" ++ toString i).length = "ok".length :=
        congrArg String.length h
      simp only [String.length_append] at hlen
      have h16 : ("digest_mismatch/").length = 16 := rfl
      have h2 : ("ok").length = 2 := rfl
      omega
    · intro h; cases h

/-- **Exact Chain Continuity Specification (`Sui.chainStep`).**
`Sui.chainStep s b p = true` iff:
1. `p.sequenceNumber ≠ 0xFFFFFFFFFFFFFFFF` (no `UInt64` wraparound),
2. `s.sequenceNumber = p.sequenceNumber + 1`,
3. `s.hasPrevious = true`,
4. `p.digest.size = 32` and `s.previousDigest` matches `p.digest` byte-for-byte,
5. `s.epoch = p.epoch`, OR (`s.epoch = p.epoch + 1` AND `p.endOfEpoch = true`). -/
theorem chainStep_iff (s : Summary) (b : ByteArray) (p : Prev) :
    Sui.chainStep s b p = true ↔
      p.sequenceNumber ≠ 0xFFFFFFFFFFFFFFFF ∧
      s.sequenceNumber = p.sequenceNumber + 1 ∧
      s.hasPrevious = true ∧
      p.digest.size = 32 ∧
      Fast.sameAt b s.previousDigest p.digest 0 32 = true ∧
      (s.epoch = p.epoch ∨ (s.epoch = p.epoch + 1 ∧ p.endOfEpoch = true)) := by
  unfold Sui.chainStep
  constructor
  · intro h
    by_cases h1 : (p.sequenceNumber == 0xFFFFFFFFFFFFFFFF || s.sequenceNumber != p.sequenceNumber + 1) = true
    · simp [h1] at h
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    have h1' : p.sequenceNumber ≠ 0xFFFFFFFFFFFFFFFF ∧ s.sequenceNumber = p.sequenceNumber + 1 := by
      simpa [Bool.or_eq_true, bne_iff_ne] using h1
    by_cases h2 : (!s.hasPrevious) = true
    · simp [h2] at h
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    have h2' : s.hasPrevious = true := by simpa using h2
    by_cases h3 : (p.digest.size != 32 || !Fast.sameAt b s.previousDigest p.digest 0 32) = true
    · simp [h3] at h
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
    have h3' : p.digest.size = 32 ∧ Fast.sameAt b s.previousDigest p.digest 0 32 = true := by
      simpa [Bool.or_eq_true, bne_iff_ne] using h3
    by_cases h4 : (s.epoch != p.epoch && s.epoch != p.epoch + 1) = true
    · simp [h4] at h
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h5 : (s.epoch == p.epoch + 1 && !p.endOfEpoch) = true
    · simp [h5] at h
    have h4' : s.epoch = p.epoch ∨ s.epoch = p.epoch + 1 := by
      by_cases he : s.epoch = p.epoch
      · exact Or.inl he
      · by_cases he1 : s.epoch = p.epoch + 1
        · exact Or.inr he1
        · exfalso; apply h4; simp [he, he1]
    refine ⟨h1'.1, h1'.2, h2', h3'.1, h3'.2, ?_⟩
    rcases h4' with he | he1
    · exact Or.inl he
    · refine Or.inr ⟨he1, ?_⟩
      by_cases heoe : p.endOfEpoch = true
      · exact heoe
      · exfalso; apply h5; simp [he1, heoe]
  · rintro ⟨hmax, hseq, hprev, hdigSz, hsame, hep⟩
    have h1 : (p.sequenceNumber == 0xFFFFFFFFFFFFFFFF || s.sequenceNumber != p.sequenceNumber + 1) = false := by
      simp [hmax, hseq]
    have h2 : (!s.hasPrevious) = false := by simp [hprev]
    have h3 : (p.digest.size != 32 || !Fast.sameAt b s.previousDigest p.digest 0 32) = false := by
      simp [hdigSz, hsame]
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    rcases hep with he | ⟨he1, heoe⟩
    · have h4 : (s.epoch != p.epoch && s.epoch != p.epoch + 1) = false := by simp [he]
      have h5 : (s.epoch == p.epoch + 1 && !p.endOfEpoch) = false := by
        have hpe : p.epoch ≠ p.epoch + 1 := by
          intro hpe
          have h1 : (p.epoch + 1).toNat = (p.epoch.toNat + 1) % 2^64 := by rw [UInt64.toNat_add]; rfl
          have h2 : p.epoch.toNat < 2^64 := p.epoch.toBitVec.isLt
          have h3 : p.epoch.toNat = (p.epoch + 1).toNat := congrArg UInt64.toNat hpe
          omega
        simp [he, hpe]
      simp [h4, h5]
    · have h4 : (s.epoch != p.epoch && s.epoch != p.epoch + 1) = false := by simp [he1]
      have h5 : (s.epoch == p.epoch + 1 && !p.endOfEpoch) = false := by simp [heoe]
      simp [h4, h5]

/-- `chainStep` strictly forbids epoch advancement when the previous checkpoint is not end-of-epoch. -/
theorem chainStep_no_epoch_advance_mid_epoch (s : Summary) (b : ByteArray) (p : Prev)
    (hnotEoe : p.endOfEpoch = false) (hnext : s.epoch = p.epoch + 1) :
    Sui.chainStep s b p = false := by
  cases hcs : Sui.chainStep s b p with
  | false => rfl
  | true =>
    have ⟨_, _, _, _, _, hep⟩ := (chainStep_iff s b p).mp hcs
    rcases hep with he | ⟨_, heoe⟩
    · rw [hnext] at he
      have h1 : (p.epoch + 1).toNat = (p.epoch.toNat + 1) % 2^64 := by rw [UInt64.toNat_add]; rfl
      have h2 : p.epoch.toNat < 2^64 := p.epoch.toBitVec.isLt
      have h3 : (p.epoch + 1).toNat = p.epoch.toNat := congrArg UInt64.toNat he
      omega
    · rw [hnotEoe] at heoe; cases heoe

/-- Wrapping `UInt64` voting weight sum over a list of signer indices, matching `Sui.certify`. -/
def signerWeightU64 (stakes : Array UInt64) (signers : List Nat) : UInt64 :=
  signers.foldl (fun acc i => acc + stakes[i]!) 0

/-- Exact natural-number voting weight sum over a list of signer indices. -/
def signerWeightNat (stakes : Array UInt64) (signers : List Nat) : Nat :=
  signers.foldl (fun acc i => acc + stakes[i]!.toNat) 0

private theorem foldl_weight_add (stakes : Array UInt64) (l : List Nat) (a : UInt64) :
    l.foldl (fun acc i => acc + stakes[i]!) a = a + signerWeightU64 stakes l := by
  unfold signerWeightU64
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a + stakes[x]!), ih (0 + stakes[x]!)]
    simp [UInt64.add_assoc]

private theorem foldl_weightNat_add (stakes : Array UInt64) (l : List Nat) (a : Nat) :
    l.foldl (fun acc i => acc + stakes[i]!.toNat) a = a + signerWeightNat stakes l := by
  unfold signerWeightNat
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a + stakes[x]!.toNat), ih (0 + stakes[x]!.toNat)]
    omega

/-- When the natural-number stake sum fits in `UInt64` (e.g., total committee stake is `10_000`),
`signerWeightU64` equals `signerWeightNat` without overflow. -/
theorem signerWeightU64_toNat_eq (stakes : Array UInt64) (signers : List Nat)
    (hnoOverflow : signerWeightNat stakes signers < UInt64.size) :
    (signerWeightU64 stakes signers).toNat = signerWeightNat stakes signers := by
  induction signers with
  | nil => rfl
  | cons x xs ih =>
    have hx : signerWeightU64 stakes (x :: xs) = stakes[x]! + signerWeightU64 stakes xs := by
      unfold signerWeightU64
      simp only [List.foldl_cons, UInt64.zero_add]
      exact foldl_weight_add stakes xs stakes[x]!
    have hxn : signerWeightNat stakes (x :: xs) = stakes[x]!.toNat + signerWeightNat stakes xs := by
      unfold signerWeightNat
      simp only [List.foldl_cons, Nat.zero_add]
      exact foldl_weightNat_add stakes xs stakes[x]!.toNat
    rw [hxn] at hnoOverflow
    rw [hx, hxn]
    have hxs : signerWeightNat stakes xs < UInt64.size := by omega
    have hrec := ih hxs
    rw [UInt64.toNat_add, hrec]
    exact Nat.mod_eq_of_lt hnoOverflow

/-- Every `UInt64` quorum weight (`≥ 6667`) strictly satisfies Byzantine supermajority
`3 * weight ≥ 2 * totalVotingPower` (`3 * 6667 = 20001 ≥ 20000 = 2 * 10000`). -/
theorem quorumThreshold_supermajority (w : UInt64) (hw : w ≥ Sui.quorumThreshold) :
    3 * w.toNat ≥ 2 * Sui.totalVotingPower.toNat := by
  have hq : Sui.quorumThreshold.toNat = 6667 := rfl
  have ht : Sui.totalVotingPower.toNat = 10000 := rfl
  have hle : Sui.quorumThreshold.toNat ≤ w.toNat := hw
  omega

/-- Exact characterization of the signer loop inside `Sui.certify`. -/
private theorem certify_loop_spec (stakes : Array UInt64) (l : List Nat) (w0 : UInt64) :
    let res := forIn (m := Id) l ((none : Option Verdict), w0) (fun i r =>
      if i ≥ stakes.size then ForInStep.done (some Verdict.badBitmap, r.2)
      else if (stakes[i]! == 0) = true then ForInStep.done (some Verdict.badBitmap, r.2)
      else ForInStep.yield (none, r.2 + stakes[i]!))
    (res.1 = none ↔ ∀ i ∈ l, i < stakes.size ∧ stakes[i]! ≠ 0) ∧
    (res.1 = none → res.2 = w0 + signerWeightU64 stakes l) ∧
    (res.1 ≠ none → res.1 = some Verdict.badBitmap) := by
  induction l generalizing w0 with
  | nil =>
    simp [signerWeightU64, pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, pure, Bind.bind]
    by_cases hge : x ≥ stakes.size
    · simp only [hge, ↓reduceIte]
      refine ⟨⟨(fun h => by cases h), (fun hall => ?_)⟩, (fun h => by cases h), (fun _ => trivial)⟩
      have := (hall x (List.Mem.head xs)).1
      omega
    · simp only [hge, ↓reduceIte]
      by_cases hz : (stakes[x]! == 0) = true
      · simp only [hz, ↓reduceIte]
        have hz' : stakes[x]! = 0 := by simpa using hz
        refine ⟨⟨(fun h => by cases h), (fun hall => ?_)⟩, (fun h => by cases h), (fun _ => trivial)⟩
        exact absurd hz' (hall x (List.Mem.head xs)).2
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        have hnz : stakes[x]! ≠ 0 := by simpa using hz
        have hlt : x < stakes.size := by omega
        have ⟨h1, h2, h3⟩ := ih (w0 + stakes[x]!)
        refine ⟨?_, ?_, h3⟩
        · rw [h1]
          constructor
          · intro hall i hi
            cases hi with
            | head => exact ⟨hlt, hnz⟩
            | tail _ hm => exact hall i hm
          · intro hall i hi
            exact hall i (List.Mem.tail x hi)
        · intro hnone
          have hw := h2 hnone
          rw [hw]
          have hstep : signerWeightU64 stakes (x :: xs) = stakes[x]! + signerWeightU64 stakes xs := by
            unfold signerWeightU64
            simp only [List.foldl_cons, UInt64.zero_add]
            exact foldl_weight_add stakes xs stakes[x]!
          rw [hstep, UInt64.add_assoc]

/-- **CROWN JEWEL: Exact Characterization of Committee Certification (`Sui.certify`).**
`Sui.certify c b s si bls = .ok` IF AND ONLY IF:
1. `s.epoch = si.epoch` (summary epoch matches signature info epoch),
2. `si.epoch = c.epoch` (signature info epoch matches committee epoch),
3. Every signer index in `Bitmap.members b si.bitmap.off` is `< c.stakes.size` with nonzero stake,
4. The accumulated stake weight reaches `quorumThreshold` (`≥ 6667`, hence `3 * weight ≥ 2 * 10000`),
5. The signer set is non-empty, AND
6. `bls.valid = true`. -/
theorem certify_ok_iff (c : Committee) (b : ByteArray) (s : Summary) (si : SigInfo) (bls : BlsCheck) :
    Sui.certify c b s si bls = .ok ↔
      s.epoch = si.epoch ∧
      si.epoch = c.epoch ∧
      (∀ i ∈ (Bitmap.members b si.bitmap.off).toList, i < c.stakes.size ∧ c.stakes[i]! ≠ 0) ∧
      signerWeightU64 c.stakes (Bitmap.members b si.bitmap.off).toList ≥ Sui.quorumThreshold ∧
      (Bitmap.members b si.bitmap.off).size > 0 ∧
      bls.valid = true := by
  unfold Sui.certify
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_list_forIn]
  by_cases he1 : (s.epoch != si.epoch) = true
  · have hne : s.epoch ≠ si.epoch := by simpa using he1
    simp [he1, hne]
  simp only [he1, Bool.false_eq_true, ↓reduceIte]
  have he1' : s.epoch = si.epoch := by simpa using he1
  by_cases he2 : (si.epoch != c.epoch) = true
  · have hne : si.epoch ≠ c.epoch := by simpa using he2
    simp [he2, hne]
  simp only [he2, Bool.false_eq_true, ↓reduceIte]
  have he2' : si.epoch = c.epoch := by simpa using he2
  have hloop := certify_loop_spec c.stakes (Bitmap.members b si.bitmap.off).toList 0
  generalize hres :
    (forIn (m := Id) (Bitmap.members b si.bitmap.off).toList ((none : Option Verdict), (0 : UInt64)) _ :
      Option Verdict × UInt64) = r at hloop ⊢
  rcases hloop with ⟨hnone_iff, hweight, hbad⟩
  cases hr1 : r.1 with
  | some v =>
    have hv : v = .badBitmap := Option.some.inj (by rw [← hr1]; exact hbad (by rw [hr1]; simp))
    subst hv
    simp only [he1', he2', true_and]
    constructor
    · intro h; cases h
    · rintro ⟨hall, _, _, _⟩
      have := hnone_iff.mpr hall
      rw [hr1] at this; cases this
  | none =>
    have hall := hnone_iff.mp hr1
    have hw : r.2 = signerWeightU64 c.stakes (Bitmap.members b si.bitmap.off).toList := by
      simpa using hweight hr1
    rw [hw]
    simp only [he1', he2', true_and]
    by_cases hq : signerWeightU64 c.stakes (Bitmap.members b si.bitmap.off).toList < Sui.quorumThreshold
    · have hnotge : ¬ signerWeightU64 c.stakes (Bitmap.members b si.bitmap.off).toList ≥ Sui.quorumThreshold := by
        intro hge
        have h1 : (signerWeightU64 c.stakes (Bitmap.members b si.bitmap.off).toList).toNat < Sui.quorumThreshold.toNat := hq
        have h2 : Sui.quorumThreshold.toNat ≤ (signerWeightU64 c.stakes (Bitmap.members b si.bitmap.off).toList).toNat := hge
        omega
      simp only [hq, ↓reduceIte]
      exact ⟨(fun h => by cases h), (fun ⟨_, hge, _, _⟩ => absurd hge hnotge)⟩
    · have hge : signerWeightU64 c.stakes (Bitmap.members b si.bitmap.off).toList ≥ Sui.quorumThreshold := by
        change Sui.quorumThreshold.toNat ≤ (signerWeightU64 c.stakes (Bitmap.members b si.bitmap.off).toList).toNat
        have h1 : ¬ (signerWeightU64 c.stakes (Bitmap.members b si.bitmap.off).toList).toNat < Sui.quorumThreshold.toNat := hq
        omega
      simp only [hq, ↓reduceIte]
      by_cases hsz : ((Bitmap.members b si.bitmap.off).size == 0) = true
      · have hz : (Bitmap.members b si.bitmap.off).size = 0 := by simpa using hsz
        simp only [hsz, ↓reduceIte]
        exact ⟨(fun h => by cases h), (fun ⟨_, _, hpos, _⟩ => by omega)⟩
      · have hpos : (Bitmap.members b si.bitmap.off).size > 0 := by
          have : (Bitmap.members b si.bitmap.off).size ≠ 0 := by simpa using hsz
          omega
        simp only [hsz, Bool.false_eq_true, ↓reduceIte]
        cases hbv : bls.valid with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨(fun h => by cases h), (fun ⟨_, _, _, hv⟩ => by cases hv)⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun _ => ⟨hall, hge, hpos, trivial⟩), (fun _ => trivial)⟩

/-- Corollary: when `Sui.certify` accepts and the signer stake sum does not wrap `UInt64`,
the exact natural-number signer stake satisfies Byzantine supermajority `3 * stake ≥ 2 * totalVotingPower`. -/
theorem certify_ok_supermajority (c : Committee) (b : ByteArray) (s : Summary) (si : SigInfo)
    (bls : BlsCheck) (hok : Sui.certify c b s si bls = .ok)
    (hnoOverflow : signerWeightNat c.stakes (Bitmap.members b si.bitmap.off).toList < UInt64.size) :
    3 * signerWeightNat c.stakes (Bitmap.members b si.bitmap.off).toList ≥ 2 * Sui.totalVotingPower.toNat := by
  have ⟨_, _, _, hq, _, _⟩ := (certify_ok_iff c b s si bls).mp hok
  have hnat := quorumThreshold_supermajority _ hq
  rwa [signerWeightU64_toNat_eq c.stakes _ hnoOverflow] at hnat

/-- `Sui.certify` never returns `.ok` when `bls.valid = false`. -/
theorem certify_invalid_bls_not_ok (c : Committee) (b : ByteArray) (s : Summary) (si : SigInfo)
    (sigDec : Bool) :
    Sui.certify c b s si ⟨sigDec, false⟩ ≠ .ok := by
  intro h
  have ⟨_, _, _, _, _, hv⟩ := (certify_ok_iff c b s si ⟨sigDec, false⟩).mp h
  cases hv

/-- `Sui.certify` returns `.epochMismatch` whenever summary, signature, or committee epochs disagree. -/
theorem certify_epoch_mismatch (c : Committee) (b : ByteArray) (s : Summary) (si : SigInfo)
    (bls : BlsCheck) (h : s.epoch ≠ si.epoch ∨ si.epoch ≠ c.epoch) :
    Sui.certify c b s si bls = .epochMismatch := by
  unfold Sui.certify
  simp only [Id.run, pure, Bind.bind]
  rcases h with h1 | h2
  · have hb : (s.epoch != si.epoch) = true := bne_iff_ne.mpr h1
    simp [hb]
  · by_cases hb1 : (s.epoch != si.epoch) = true
    · simp [hb1]
    · have hb2 : (si.epoch != c.epoch) = true := bne_iff_ne.mpr h2
      simp [hb1, hb2]

/-- **Transaction Digest Verification Soundness (`Sui.verifyTransactions`).**
When `Sui.verifyTransactions b ix = .ok`:
1. The contents enum variant is V1 (`0`) or V2 (`1`),
2. The contents transaction count header decoded cleanly and equals `ix.txs.size`. -/
theorem verifyTransactions_ok_header (b : ByteArray) (ix : Index)
    (hok : Sui.verifyTransactions b ix = .ok) :
    let variant := Bcs.uleb32 b (Bcs.start ix.contents.off)
    let n := Bcs.length b variant.cur
    variant.val ≤ 1 ∧ n.cur.err = 0 ∧ n.val = ix.txs.size := by
  unfold Sui.verifyTransactions at hok
  simp only [Id.run, pure, Bind.bind] at hok
  dsimp only
  by_cases h1 : ((Bcs.length b (Bcs.uleb32 b (Bcs.start ix.contents.off)).cur).cur.err != 0) = true
  · simp [h1] at hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  have herr : (Bcs.length b (Bcs.uleb32 b (Bcs.start ix.contents.off)).cur).cur.err = 0 := by
    simpa using h1
  by_cases h2 : ((Bcs.length b (Bcs.uleb32 b (Bcs.start ix.contents.off)).cur).val != ix.txs.size) = true
  · simp [h2] at hok
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
  have hcnt : (Bcs.length b (Bcs.uleb32 b (Bcs.start ix.contents.off)).cur).val = ix.txs.size := by
    simpa using h2
  by_cases h3 : (Bcs.uleb32 b (Bcs.start ix.contents.off)).val > 1
  · simp [h3] at hok
  exact ⟨by omega, herr, hcnt⟩

/-- **Full Indexed Checkpoint Verification Soundness (`Sui.verifyIndexed`).** -/
theorem verifyIndexed_ok_iff (c : Committee) (b : ByteArray) (ix : Index) (prev : Option Prev)
    (bls : BlsCheck) :
    Sui.verifyIndexed c b ix prev bls = .ok ↔
      let s := Summary.parse b ix.summary
      let si := SigInfo.parse b ix.sig
      s.ok = true ∧
      bls.sigDecodes = true ∧
      (∀ p, prev = some p → Sui.chainStep s b p = true) ∧
      Sui.certify c b s si bls = .ok ∧
      Sui.digestAt b s.contentDigest (Sui.contentsDigest b ix.contents) = true ∧
      Sui.verifyTransactions b ix = .ok := by
  unfold Sui.verifyIndexed
  simp only [Id.run, pure]
  cases hs : (Summary.parse b ix.summary).ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hd : bls.sigDecodes with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      have hchain_body : ∀ bval : Bool,
          (if (!bval) = true then Verdict.chainBreak
           else if (!(certify c b (Summary.parse b ix.summary) (SigInfo.parse b ix.sig) bls).isOk) = true then
             certify c b (Summary.parse b ix.summary) (SigInfo.parse b ix.sig) bls
           else if (!digestAt b (Summary.parse b ix.summary).contentDigest (contentsDigest b ix.contents)) = true then
             Verdict.digestMismatch What.contents 0
           else verifyTransactions b ix) = Verdict.ok ↔
          bval = true ∧
          certify c b (Summary.parse b ix.summary) (SigInfo.parse b ix.sig) bls = Verdict.ok ∧
          digestAt b (Summary.parse b ix.summary).contentDigest (contentsDigest b ix.contents) = true ∧
          verifyTransactions b ix = Verdict.ok := by
        intro bval
        cases bval with
        | false => simp
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
          cases hcv : certify c b (Summary.parse b ix.summary) (SigInfo.parse b ix.sig) bls with
          | ok =>
            simp only [Verdict.isOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
            cases hcd : digestAt b (Summary.parse b ix.summary).contentDigest (contentsDigest b ix.contents) <;> simp
          | decode | badSignature | insufficientStake | badBitmap | epochMismatch | digestMismatch _ _ | chainBreak =>
            simp [Verdict.isOk]
      cases prev with
      | none => simpa using hchain_body true
      | some p => simpa using hchain_body (chainStep (Summary.parse b ix.summary) b p)

/-- **Full Checkpoint Verification Soundness (`Sui.verifyCheckpoint`).** -/
theorem verifyCheckpoint_ok_iff (c : Committee) (blob : ByteArray) (prev : Option Prev)
    (bls : BlsCheck) :
    Sui.verifyCheckpoint c blob prev bls = .ok ↔
      (Sui.index blob).err = 0 ∧
      Sui.verifyIndexed c blob (Sui.index blob).idx prev bls = .ok := by
  unfold Sui.verifyCheckpoint
  by_cases he : ((Sui.index blob).err != 0) = true
  · have hne : (Sui.index blob).err ≠ 0 := by simpa using he
    simp [he, hne]
  · have hz : (Sui.index blob).err = 0 := by simpa using he
    simp [hz]

/-- `Sui.mkRef` produces a 72-byte `(id || version || digest)` reference whenever both 32-byte slices
are in bounds. -/
theorem mkRef_size (b : ByteArray) (id : Nat) (version : UInt64) (dg : Nat)
    (hid : id + 32 ≤ b.size) (hdg : dg + 32 ≤ b.size) :
    (Sui.mkRef b id version dg).size = 72 := by
  unfold Sui.mkRef
  rw [Proofs.byteArray_append_size, push64_size, ByteArray.size_extract, ByteArray.size_extract]
  omega

/-- `Sui.outputRefWith` returns a 72-byte reference whenever it succeeds on an in-bounds object
with a 32-byte digest. -/
theorem outputRefWith_size (b : ByteArray) (o : Bcs.Span) (d : ByteArray) (ref : ByteArray)
    (hd : d.size = 32)
    (hres : Sui.outputRefWith b o d = some ref)
    (hbounds : (Bcs.u8At b o.off = 0 →
      let k := Bcs.tag b (Bcs.enter (Bcs.enter (Bcs.enter (Bcs.start (o.off + 1))))) 6
      let c := if k.val == 0 then Sui.structTag b k.cur
        else if k.val == 3 || k.val == 5 then Sui.typeTag b k.cur else k.cur
      let n := Bcs.length b (Bcs.take b c 9)
      n.cur.pos + 32 ≤ b.size) ∧
      (Bcs.u8At b o.off ≠ 0 → o.off + 33 ≤ b.size)) :
    ref.size = 72 := by
  unfold Sui.outputRefWith at hres
  by_cases h0 : (Bcs.u8At b o.off == 0) = true
  · simp only [h0, ↓reduceIte] at hres
    have hu0 : Bcs.u8At b o.off = 0 := by simpa using h0
    have hb := hbounds.1 hu0
    dsimp only at hb
    generalize hc : (if (Bcs.tag b (Bcs.enter (Bcs.enter (Bcs.enter (Bcs.start (o.off + 1))))) 6).val == 0 then
        Sui.structTag b (Bcs.tag b (Bcs.enter (Bcs.enter (Bcs.enter (Bcs.start (o.off + 1))))) 6).cur
      else if (Bcs.tag b (Bcs.enter (Bcs.enter (Bcs.enter (Bcs.start (o.off + 1))))) 6).val == 3 ||
          (Bcs.tag b (Bcs.enter (Bcs.enter (Bcs.enter (Bcs.start (o.off + 1))))) 6).val == 5 then
        Sui.typeTag b (Bcs.tag b (Bcs.enter (Bcs.enter (Bcs.enter (Bcs.start (o.off + 1))))) 6).cur
      else (Bcs.tag b (Bcs.enter (Bcs.enter (Bcs.enter (Bcs.start (o.off + 1))))) 6).cur) = c at hres hb
    generalize hn : Bcs.length b (Bcs.take b c 9) = n at hres hb
    by_cases hbad : (n.cur.err != 0 || decide (n.val < 32)) = true
    · simp [hbad] at hres
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      rw [← hres, Proofs.byteArray_append_size, push64_size, ByteArray.size_extract, hd]
      omega
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
    have hnu0 : Bcs.u8At b o.off ≠ 0 := by simpa using h0
    rw [← hres, Proofs.byteArray_append_size, push64_size, ByteArray.size_extract, hd]
    have hb := hbounds.2 hnu0
    omega

/-- `Sui.certRequest` always binds the exact `checkpointSignedMessage` and 48-byte signature slice. -/
theorem certRequest_message_and_sig (c : Committee) (b : ByteArray) (ix : Index) :
    let si := SigInfo.parse b ix.sig
    let req := Sui.certRequest c b ix
    req.signers = Bitmap.members b si.bitmap.off ∧
    req.message = checkpointSignedMessage b ix.summary si.epoch ∧
    req.signature = b.extract si.signature (si.signature + 48) := by
  let si := SigInfo.parse b ix.sig
  let signers := Bitmap.members b si.bitmap.off
  let msg := checkpointSignedMessage b ix.summary si.epoch
  let sig := b.extract si.signature (si.signature + 48)
  have hloop : ∀ (l : List Nat) (ks : Array ByteArray) (q : CertRequest),
      (forIn (m := Id) l ((none : Option CertRequest), ks) (fun i st =>
        if i ≥ c.keys.size then ForInStep.done (some ⟨signers, #[], msg, sig⟩, st.2)
        else ForInStep.yield (none, st.2.push c.keys[i]!))).1 = some q →
      q.signers = signers ∧ q.message = msg ∧ q.signature = sig := by
    intro l
    induction l with
    | nil => intro ks q h; simp [pure] at h
    | cons x xs ih =>
      intro ks q h
      simp only [List.forIn_cons, pure, Bind.bind] at h
      by_cases hge : x ≥ c.keys.size
      · simp only [hge, ↓reduceIte, Option.some.injEq] at h
        rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · simp only [hge, ↓reduceIte] at h
        exact ih (ks.push c.keys[x]!) q h
  unfold Sui.certRequest
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_list_forIn]
  generalize hr :
    (forIn (m := Id) (Bitmap.members b (SigInfo.parse b ix.sig).bitmap.off).toList ((none : Option CertRequest), #[]) _ :
      Option CertRequest × Array ByteArray) = r
  cases hr1 : r.1 with
  | some q =>
    have hq := hloop signers.toList #[] q (by rw [hr]; exact hr1)
    exact hq
  | none => exact ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- Section 2: Sui.VerifyBls — BLS12-381 Aggregate Certification Soundness
-- ============================================================================

/-- `Sui.prepare` succeeds iff `Bls.Committee.ofBytes` decodes every validator G2 key. -/
theorem prepare_some_iff (c : Committee) (pc : PreparedCommittee) :
    Sui.prepare c = some pc ↔ ∃ k, Bls.Committee.ofBytes c.keys = some k ∧ pc = ⟨c, k⟩ := by
  unfold Sui.prepare
  cases hk : Bls.Committee.ofBytes c.keys with
  | none => simp
  | some k =>
    constructor
    · intro h; cases h; exact ⟨k, rfl, rfl⟩
    · rintro ⟨k', hk', rfl⟩; cases hk'; rfl

/-- Exact characterization of `Sui.blsCheck`: `valid = true` strictly requires both G1 signature
decoding and passing `p.bls.verifyCertificate` over the bitmap signers and `checkpointSignedMessage`. -/
theorem blsCheck_valid_iff (p : PreparedCommittee) (b : ByteArray) (ix : Index) :
    let si := SigInfo.parse b ix.sig
    let sig := b.extract si.signature (si.signature + 48)
    let signers := Bitmap.members b si.bitmap.off
    let msg := checkpointSignedMessage b ix.summary si.epoch
    (Sui.blsCheck p b ix).valid = true ↔
      (Bls.signatureOfBytes sig).isSome = true ∧
      p.bls.verifyCertificate signers msg sig = .ok := by
  unfold Sui.blsCheck
  dsimp only
  cases hs : Bls.signatureOfBytes (b.extract (SigInfo.parse b ix.sig).signature
      ((SigInfo.parse b ix.sig).signature + 48)) with
  | none => simp
  | some g1 =>
    simp only [Option.isSome_some, true_and]
    cases hv : p.bls.verifyCertificate (Bitmap.members b (SigInfo.parse b ix.sig).bitmap.off)
      (checkpointSignedMessage b ix.summary (SigInfo.parse b ix.sig).epoch)
      (b.extract (SigInfo.parse b ix.sig).signature ((SigInfo.parse b ix.sig).signature + 48)) <;> simp

/-- `beforePairing .ok = false`: a `.ok` verdict NEVER bypasses the BLS12-381 pairing check. -/
theorem beforePairing_ok_false : Sui.beforePairing .ok = false := rfl

/-- Pre-pairing failures return immediately without depending on the pairing check. -/
theorem verifyCheckpointBls_beforePairing (p : PreparedCommittee) (blob : ByteArray) (prev : Option Prev)
    (hidx : (Sui.index blob).err = 0)
    (hbp : Sui.beforePairing (Sui.verifyIndexed p.committee blob (Sui.index blob).idx prev
      ⟨(Bls.signatureOfBytes (blob.extract (SigInfo.parse blob (Sui.index blob).idx.sig).signature
        ((SigInfo.parse blob (Sui.index blob).idx.sig).signature + 48))).isSome, true⟩) = true) :
    Sui.verifyCheckpointBls p blob prev =
      Sui.verifyIndexed p.committee blob (Sui.index blob).idx prev
        ⟨(Bls.signatureOfBytes (blob.extract (SigInfo.parse blob (Sui.index blob).idx.sig).signature
          ((SigInfo.parse blob (Sui.index blob).idx.sig).signature + 48))).isSome, true⟩ := by
  unfold Sui.verifyCheckpointBls
  have he : ((Sui.index blob).err != 0) = false := by simp [hidx]
  simp only [he, Bool.false_eq_true, ↓reduceIte, hbp]

/-- **CROWN JEWEL: Full End-to-End Checkpoint + BLS Verification Soundness (`Sui.verifyCheckpointBls`).**
`Sui.verifyCheckpointBls p blob prev = .ok` IF AND ONLY IF EVERY security invariant holds:
1. Canonical `CheckpointData` BCS indexing succeeds (`err = 0`),
2. `Summary.parse` succeeds (`s.ok = true`),
3. If `prev = some pr`, strict chain continuity (`Sui.chainStep s blob pr = true`),
4. Epoch consistency: `s.epoch = si.epoch = p.committee.epoch`,
5. Every bitmap signer index is valid (`< p.committee.stakes.size`) with nonzero stake,
6. Quorum stake met: `signerWeightU64 ≥ 6667` (supermajority `3 * stake ≥ 2 * 10000` absent overflow)
   and non-empty signer set,
7. 48-byte BLS signature decodes on G1 AND `p.bls.verifyCertificate` passes over `signers` and
   `checkpointSignedMessage blob ix.summary si.epoch`,
8. `contentDigest` matches `contentsDigest blob ix.contents`,
9. `verifyTransactions blob ix = .ok`. -/
theorem verifyCheckpointBls_ok_iff (p : PreparedCommittee) (blob : ByteArray) (prev : Option Prev) :
    Sui.verifyCheckpointBls p blob prev = .ok ↔
      (Sui.index blob).err = 0 ∧
      let ix := (Sui.index blob).idx
      let s := Summary.parse blob ix.summary
      let si := SigInfo.parse blob ix.sig
      let sig := blob.extract si.signature (si.signature + 48)
      let signers := Bitmap.members blob si.bitmap.off
      s.ok = true ∧
      (∀ pr, prev = some pr → Sui.chainStep s blob pr = true) ∧
      s.epoch = si.epoch ∧
      si.epoch = p.committee.epoch ∧
      (∀ i ∈ signers.toList, i < p.committee.stakes.size ∧ p.committee.stakes[i]! ≠ 0) ∧
      signerWeightU64 p.committee.stakes signers.toList ≥ Sui.quorumThreshold ∧
      signers.size > 0 ∧
      (Bls.signatureOfBytes sig).isSome = true ∧
      p.bls.verifyCertificate signers (checkpointSignedMessage blob ix.summary si.epoch) sig = .ok ∧
      Sui.digestAt blob s.contentDigest (Sui.contentsDigest blob ix.contents) = true ∧
      Sui.verifyTransactions blob ix = .ok := by
  unfold Sui.verifyCheckpointBls
  by_cases herr : ((Sui.index blob).err != 0) = true
  · have hne : (Sui.index blob).err ≠ 0 := by simpa using herr
    simp [herr, hne]
  simp only [herr, Bool.false_eq_true, ↓reduceIte]
  have hz : (Sui.index blob).err = 0 := by simpa using herr
  simp only [hz, true_and]
  generalize hix : (Sui.index blob).idx = ix
  generalize hsi : SigInfo.parse blob ix.sig = si
  generalize hsig : blob.extract si.signature (si.signature + 48) = sig
  have hvi_iff := verifyIndexed_ok_iff p.committee blob ix prev ⟨(Bls.signatureOfBytes sig).isSome, true⟩
  have hcert_iff := certify_ok_iff p.committee blob (Summary.parse blob ix.summary) si ⟨(Bls.signatureOfBytes sig).isSome, true⟩
  have hbls_iff := blsCheck_valid_iff p blob ix
  dsimp only at hvi_iff hcert_iff hbls_iff
  rw [hsi] at hvi_iff hbls_iff
  rw [hsig] at hbls_iff
  let v := verifyIndexed p.committee blob ix prev ⟨(Bls.signatureOfBytes sig).isSome, true⟩
  constructor
  · intro hok
    have hvOk : v = .ok := by
      change (if beforePairing v then v else if (blsCheck p blob ix).valid then v else .badSignature) = .ok at hok
      cases hv : v with
      | ok => rfl
      | decode | chainBreak | epochMismatch | badBitmap | insufficientStake | badSignature =>
        rw [hv] at hok; simp [beforePairing] at hok
      | digestMismatch _ _ =>
        rw [hv] at hok; simp [beforePairing] at hok; split at hok <;> cases hok
    have hblsOk : (blsCheck p blob ix).valid = true := by
      change (if beforePairing v then v else if (blsCheck p blob ix).valid then v else .badSignature) = .ok at hok
      rw [hvOk] at hok
      simp only [beforePairing_ok_false, Bool.false_eq_true, ↓reduceIte] at hok
      cases hb : (blsCheck p blob ix).valid
      · rw [hb] at hok; cases hok
      · rfl
    have ⟨hsok, hdec, hch, hcert, hcd, htx⟩ := hvi_iff.mp hvOk
    have ⟨he1, he2, hmem, hw, hsz, _⟩ := hcert_iff.mp hcert
    have ⟨_, hpv⟩ := hbls_iff.mp hblsOk
    exact ⟨hsok, hch, he1, he2, hmem, hw, hsz, hdec, hpv, hcd, htx⟩
  · rintro ⟨hsok, hch, he1, he2, hmem, hw, hsz, hdec, hpv, hcd, htx⟩
    have hcert : certify p.committee blob (Summary.parse blob ix.summary) si ⟨(Bls.signatureOfBytes sig).isSome, true⟩ = .ok :=
      hcert_iff.mpr ⟨he1, he2, hmem, hw, hsz, rfl⟩
    have hvOk : v = .ok := hvi_iff.mpr ⟨hsok, hdec, hch, hcert, hcd, htx⟩
    have hblsOk : (blsCheck p blob ix).valid = true := hbls_iff.mpr ⟨hdec, hpv⟩
    change (if beforePairing v then v else if (blsCheck p blob ix).valid then v else .badSignature) = .ok
    rw [hvOk, beforePairing_ok_false, hblsOk]
    rfl

-- ============================================================================
-- Section 3: Sui.Bundle — Certified Summaries, Genesis Anchor & Epoch Chain of Trust
-- ============================================================================

/-- `Certified.ofBytes` guarantees clean BCS parsing with exact buffer consumption and contiguous
`(summary, sig)` spans covering `[0, b.size)`. -/
theorem certified_ofBytes_some_sound (b : ByteArray) (cert : Certified)
    (h : Sui.Certified.ofBytes b = some cert) :
    let c1 := Sui.checkpointSummary b (Bcs.enter (Bcs.start 0))
    let c2 := Bcs.leave (Sui.quorumSignInfo b c1)
    c2.err = 0 ∧ c2.pos = b.size ∧
    cert = ⟨b, ⟨0, c1.pos⟩, ⟨c1.pos, c2.pos - c1.pos⟩⟩ := by
  unfold Sui.Certified.ofBytes at h
  dsimp only at h ⊢
  by_cases hbad : ((Bcs.leave (quorumSignInfo b (checkpointSummary b (Bcs.enter (Bcs.start 0))))).err != 0 ||
      (Bcs.leave (quorumSignInfo b (checkpointSummary b (Bcs.enter (Bcs.start 0))))).pos != b.size) = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    have hok : (Bcs.leave (quorumSignInfo b (checkpointSummary b (Bcs.enter (Bcs.start 0))))).err = 0 ∧
        (Bcs.leave (quorumSignInfo b (checkpointSummary b (Bcs.enter (Bcs.start 0))))).pos = b.size := by
      simpa [Bool.or_eq_true, bne_iff_ne] using hbad
    exact ⟨hok.1, hok.2, h.symm⟩

/-- **Standalone Certificate Soundness (`Sui.checkCertificate`).** -/
theorem checkCertificate_ok_iff (p : PreparedCommittee) (b : ByteArray) (summary sig : Bcs.Span) :
    Sui.checkCertificate p b summary sig = .ok ↔
      let s := Summary.parse b summary
      let si := SigInfo.parse b sig
      let sigBytes := b.extract si.signature (si.signature + 48)
      let signers := Bitmap.members b si.bitmap.off
      s.ok = true ∧
      (Bls.signatureOfBytes sigBytes).isSome = true ∧
      s.epoch = si.epoch ∧
      si.epoch = p.committee.epoch ∧
      (∀ i ∈ signers.toList, i < p.committee.stakes.size ∧ p.committee.stakes[i]! ≠ 0) ∧
      signerWeightU64 p.committee.stakes signers.toList ≥ Sui.quorumThreshold ∧
      signers.size > 0 ∧
      p.bls.verifyCertificate signers (checkpointSignedMessage b summary si.epoch) sigBytes = .ok := by
  unfold Sui.checkCertificate
  dsimp only
  cases hs : (Summary.parse b summary).ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hg1 : Bls.signatureOfBytes (b.extract (SigInfo.parse b sig).signature
        ((SigInfo.parse b sig).signature + 48)) with
    | none => simp
    | some _ =>
      simp only [Option.isSome_some, true_and]
      have hcert_iff := certify_ok_iff p.committee b (Summary.parse b summary) (SigInfo.parse b sig) ⟨true, true⟩
      cases hcv : certify p.committee b (Summary.parse b summary) (SigInfo.parse b sig) ⟨true, true⟩ with
      | ok =>
        have ⟨he1, he2, hmem, hw, hsz, _⟩ := hcert_iff.mp hcv
        simp only [Verdict.isOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hpv : p.bls.verifyCertificate (Bitmap.members b (SigInfo.parse b sig).bitmap.off)
          (checkpointSignedMessage b summary (SigInfo.parse b sig).epoch)
          (b.extract (SigInfo.parse b sig).signature ((SigInfo.parse b sig).signature + 48)) with
        | ok =>
          exact ⟨fun _ => ⟨he1, he2, hmem, hw, hsz, rfl⟩, fun _ => rfl⟩
        | _ =>
          exact ⟨(fun h => by cases h), (fun ⟨_, _, _, _, _, hp⟩ => by cases hp)⟩
      | decode | badSignature | insufficientStake | badBitmap | epochMismatch | digestMismatch _ _ | chainBreak =>
        simp only [Verdict.isOk, Bool.not_false, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨he1, he2, hmem, hw, hsz, _⟩
          have := hcert_iff.mpr ⟨he1, he2, hmem, hw, hsz, rfl⟩
          rw [hcv] at this; cases this

/-- `prepareCached` always preserves the underlying `Committee` whenever it returns `some pc`. -/
theorem prepareCached_committee_eq (bd : Bundle) (cache0 : KeyCache) (com : Committee)
    (pc : PreparedCommittee) (cache1 : KeyCache)
    (hp : Sui.prepareCached bd cache0 com = (some pc, cache1)) :
    pc.committee = com := by
  have hloop : ∀ (l : List ByteArray) (cache : KeyCache) (keys : Array Bls.G2A) (total : Bls.G2)
      (out : Option PreparedCommittee × KeyCache),
      (forIn (m := Id) l ((none : Option (Option PreparedCommittee × KeyCache)), cache, keys, total)
        (fun kb st =>
          let cache := st.2.1
          let keys := st.2.2.1
          let total := st.2.2.2
          let i := bd.findKey kb
          if i < bd.keyCount then
            if (cache.state[i]! == 2) = true then ForInStep.done (some (none, cache), cache, keys, total)
            else if (cache.state[i]! == 1) = true then
              ForInStep.yield (none, cache, keys.push cache.points[i]!, Bls.G2.addAffine total cache.points[i]!)
            else
              match Bls.publicKeyOfBytes kb with
              | none =>
                let c' := { cache with state := cache.state.set! i 2 }
                ForInStep.done (some (none, c'), c', keys, total)
              | some k =>
                let c' := { cache with points := cache.points.set! i k, state := cache.state.set! i 1, decoded := cache.decoded + 1 }
                ForInStep.yield (none, c', keys.push k, Bls.G2.addAffine total k)
          else
            match Bls.publicKeyOfBytes kb with
            | none => ForInStep.done (some (none, cache), cache, keys, total)
            | some k =>
              let c' := { cache with decoded := cache.decoded + 1 }
              ForInStep.yield (none, c', keys.push k, Bls.G2.addAffine total k))).1 = some out →
      out.1 = none := by
    intro l
    induction l with
    | nil =>
      intro cache keys total out h
      simp [pure] at h
    | cons kb rest ih =>
      intro cache keys total out h
      simp only [List.forIn_cons, pure, Bind.bind] at h
      by_cases hlt : bd.findKey kb < bd.keyCount
      · simp only [hlt, ↓reduceIte] at h
        by_cases hs2 : (cache.state[bd.findKey kb]! == 2) = true
        · simp only [hs2, ↓reduceIte, Option.some.injEq] at h; rw [← h]
        simp only [hs2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hs1 : (cache.state[bd.findKey kb]! == 1) = true
        · simp only [hs1, ↓reduceIte] at h
          exact ih cache (keys.push cache.points[bd.findKey kb]!) (Bls.G2.addAffine total cache.points[bd.findKey kb]!) out h
        simp only [hs1, Bool.false_eq_true, ↓reduceIte] at h
        cases hpk : Bls.publicKeyOfBytes kb with
        | none => simp only [hpk, Option.some.injEq] at h; rw [← h]
        | some k =>
          simp only [hpk] at h
          exact ih _ _ _ out h
      · simp only [hlt, ↓reduceIte] at h
        cases hpk : Bls.publicKeyOfBytes kb with
        | none => simp only [hpk, Option.some.injEq] at h; rw [← h]
        | some k =>
          simp only [hpk] at h
          exact ih _ _ _ out h
  unfold Sui.prepareCached at hp
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_list_forIn] at hp
  generalize hr :
    (forIn (m := Id) com.keys.toList ((none : Option (Option PreparedCommittee × KeyCache)), cache0, Array.emptyWithCapacity com.keys.size, Bls.G2.infinity) _ :
      Option (Option PreparedCommittee × KeyCache) × KeyCache × Array Bls.G2A × Bls.G2) = r at hp
  cases hr1 : r.1 with
  | some out =>
    have hnone := hloop com.keys.toList cache0 (Array.emptyWithCapacity com.keys.size) Bls.G2.infinity out
      ((congrArg Prod.fst hr).trans hr1)
    rw [hr1] at hp
    dsimp only at hp
    rw [hp] at hnone
    cases hnone
  | none =>
    rw [hr1] at hp
    simp only [Prod.mk.injEq, Option.some.injEq] at hp
    rw [← hp.1]

/-- **Genesis Anchor Verification Soundness (`Sui.genesisCommittee`).** -/
theorem genesisCommittee_ok_sound (blob anchor : ByteArray) (com : Committee)
    (hok : Sui.genesisCommittee blob anchor = ("", com)) :
    (Sui.index blob).err = 0 ∧
    let ix := (Sui.index blob).idx
    let s := Summary.parse blob ix.summary
    s.ok = true ∧
    Sui.summaryDigest blob ix.summary = anchor ∧
    s.epoch = 0 ∧ s.sequenceNumber = 0 ∧ s.hasPrevious = false ∧
    Sui.digestAt blob s.contentDigest (Sui.contentsDigest blob ix.contents) = true ∧
    Sui.verifyTransactions blob ix = .ok ∧
    Sui.verifyOutputObjects blob ix = .ok ∧
    (Committee.ofGenesis blob ix).err = 0 ∧
    com = (Committee.ofGenesis blob ix).committee := by
  unfold Sui.genesisCommittee at hok
  simp only [Id.run, pure] at hok
  by_cases h1 : ((Sui.index blob).err != 0) = true
  · simp only [h1, ↓reduceIte, Prod.mk.injEq] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok.1 (by simp only [String.length_append, toString_str]; have : ("genesis checkpoint does not decode (").length = 36 := rfl; omega))
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  have h1' : (Sui.index blob).err = 0 := by simpa using h1
  by_cases h2 : (!(Summary.parse blob (Sui.index blob).idx.summary).ok) = true
  · simp [h2] at hok
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
  have h2' : (Summary.parse blob (Sui.index blob).idx.summary).ok = true := by simpa using h2
  by_cases h3 : (summaryDigest blob (Sui.index blob).idx.summary != anchor) = true
  · simp [h3] at hok
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
  have h3' : summaryDigest blob (Sui.index blob).idx.summary = anchor := by simpa using h3
  by_cases h4 : ((Summary.parse blob (Sui.index blob).idx.summary).epoch != 0 ||
      (Summary.parse blob (Sui.index blob).idx.summary).sequenceNumber != 0 ||
      (Summary.parse blob (Sui.index blob).idx.summary).hasPrevious) = true
  · simp [h4] at hok
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok
  have h4' : (Summary.parse blob (Sui.index blob).idx.summary).epoch = 0 ∧
      (Summary.parse blob (Sui.index blob).idx.summary).sequenceNumber = 0 ∧
      (Summary.parse blob (Sui.index blob).idx.summary).hasPrevious = false := by
    have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h4)
    have hp1 := Bool.or_eq_false_iff.mp hp.1
    exact ⟨by simpa using hp1.1, by simpa using hp1.2, hp.2⟩
  by_cases h5 : (!digestAt blob (Summary.parse blob (Sui.index blob).idx.summary).contentDigest
      (contentsDigest blob (Sui.index blob).idx.contents)) = true
  · simp [h5] at hok
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hok
  have h5' : digestAt blob (Summary.parse blob (Sui.index blob).idx.summary).contentDigest
      (contentsDigest blob (Sui.index blob).idx.contents) = true := by simpa using h5
  by_cases h6 : (!(verifyTransactions blob (Sui.index blob).idx).isOk) = true
  · simp only [h6, ↓reduceIte, Prod.mk.injEq] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok.1 (by simp only [String.length_append, toString_str]; have : ("genesis transactions: ").length = 22 := rfl; omega))
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hok
  have h6' : verifyTransactions blob (Sui.index blob).idx = .ok := (verdict_isOk_iff _).mp (by simpa using h6)
  by_cases h7 : (!(verifyOutputObjects blob (Sui.index blob).idx).isOk) = true
  · simp only [h7, ↓reduceIte, Prod.mk.injEq] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok.1 (by simp only [String.length_append, toString_str]; have : ("genesis objects: ").length = 17 := rfl; omega))
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hok
  have h7' : verifyOutputObjects blob (Sui.index blob).idx = .ok := (verdict_isOk_iff _).mp (by simpa using h7)
  by_cases h8 : ((Committee.ofGenesis blob (Sui.index blob).idx).err != 0) = true
  · simp only [h8, ↓reduceIte, Prod.mk.injEq] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok.1 (by simp only [String.length_append, toString_str]; have : ("genesis committee (error ").length = 25 := rfl; omega))
  simp only [h8, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hok
  have h8' : (Committee.ofGenesis blob (Sui.index blob).idx).err = 0 := by simpa using h8
  exact ⟨h1', h2', h3', h4'.1, h4'.2.1, h4'.2.2, h5', h6', h7', h8', hok.2.symm⟩

/-- **Bundle Entry Certification Soundness (`Sui.checkEntry`).** -/
theorem checkEntry_ok_sound (p : PreparedCommittee) (epoch : UInt64) (hasPrev : Bool)
    (prevSeq : UInt64) (c : Certified) (i : Nat)
    (hok : Sui.checkEntry p epoch hasPrev prevSeq c i = "") :
    let s := Summary.parse c.bytes c.summary
    s.epoch = epoch ∧
    i.toUInt64 = epoch ∧
    s.endOfEpoch = true ∧
    (hasPrev = true → prevSeq < s.sequenceNumber) ∧
    c.check p = .ok := by
  unfold Sui.checkEntry at hok
  dsimp only at hok ⊢
  by_cases h1 : ((Summary.parse c.bytes c.summary).epoch != epoch || i.toUInt64 != epoch) = true
  · simp only [h1, ↓reduceIte] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("entry ").length = 6 := rfl; omega))
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  have h1' : (Summary.parse c.bytes c.summary).epoch = epoch ∧ i.toUInt64 = epoch := by
    simpa [Bool.or_eq_true, bne_iff_ne] using h1
  by_cases h2 : (!(Summary.parse c.bytes c.summary).endOfEpoch) = true
  · simp only [h2, ↓reduceIte] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("entry ").length = 6 := rfl; omega))
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
  have h2' : (Summary.parse c.bytes c.summary).endOfEpoch = true := by simpa using h2
  by_cases h3 : (hasPrev && decide ((Summary.parse c.bytes c.summary).sequenceNumber ≤ prevSeq)) = true
  · simp only [h3, ↓reduceIte] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("entry ").length = 6 := rfl; omega))
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
  have h3' : hasPrev = true → prevSeq < (Summary.parse c.bytes c.summary).sequenceNumber := by
    intro hp
    have hnotle : ¬ (Summary.parse c.bytes c.summary).sequenceNumber ≤ prevSeq := by
      intro hle; apply h3; simp [hp, hle]
    change prevSeq.toNat < (Summary.parse c.bytes c.summary).sequenceNumber.toNat
    have hnotle' : ¬ (Summary.parse c.bytes c.summary).sequenceNumber.toNat ≤ prevSeq.toNat := hnotle
    omega
  by_cases h4 : (!(c.check p).isOk) = true
  · simp only [h4, ↓reduceIte] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("entry ").length = 6 := rfl; omega))
  have h4' : c.check p = .ok := (verdict_isOk_iff _).mp (by simpa using h4)
  exact ⟨h1'.1, h1'.2, h2', h3', h4'⟩

/-- `Walk.genesis` succeeding strictly guarantees genesis anchor verification, self-certification
under committee 0, and initial state `epoch = 0, next = 0, pairings = 1`. -/
theorem walk_genesis_ok_sound (bd : Bundle) (anchor : ByteArray)
    (hok : (Sui.Walk.genesis bd anchor).err = "") :
    let w := Sui.Walk.genesis bd anchor
    let blob := bd.genesis.bytes bd.data
    let ix := (Sui.index blob).idx
    bd.err = "" ∧
    bd.genesis.len > 0 ∧
    Sui.genesisCommittee blob anchor = ("", w.committee.committee) ∧
    Sui.checkCertificate w.committee blob ix.summary ix.sig = .ok ∧
    w.epoch = 0 ∧ w.next = 0 ∧ w.pairings = 1 ∧
    w.last = Prev.ofIndex blob ix := by
  unfold Sui.Walk.genesis at hok ⊢
  simp only [Id.run, pure] at hok ⊢
  by_cases h1 : (bd.err != "") = true
  · simp only [h1, ↓reduceIte, Walk.failed] at hok
    exact absurd hok (by simpa using h1)
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hbd : bd.err = "" := by simpa using h1
  by_cases h2 : (bd.genesis.len == 0) = true
  · simp [h2, Walk.failed] at hok
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hgl : bd.genesis.len > 0 := by
    have : bd.genesis.len ≠ 0 := by simpa using h2
    omega
  generalize hgc : genesisCommittee (bd.genesis.bytes bd.data) anchor = gc at hok ⊢
  rcases gc with ⟨why, com⟩
  by_cases h3 : (why != "") = true
  · simp only [h3, ↓reduceIte, Walk.failed] at hok
    exact absurd hok (by simpa using h3)
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hwhy : why = "" := by simpa using h3
  subst hwhy
  generalize hpc : prepareCached bd (emptyWalk bd).cache com = pcRes at hok ⊢
  rcases pcRes with ⟨optPc, cache'⟩
  cases optPc with
  | none => simp [Walk.failed] at hok
  | some pc =>
    dsimp only at hok ⊢
    by_cases h4 : (!(checkCertificate pc (bd.genesis.bytes bd.data) (index (bd.genesis.bytes bd.data)).idx.summary (index (bd.genesis.bytes bd.data)).idx.sig).isOk) = true
    · simp only [h4, ↓reduceIte, Walk.failed] at hok
      exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("genesis certificate: ").length = 21 := rfl; omega))
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hcert : checkCertificate pc (bd.genesis.bytes bd.data) (index (bd.genesis.bytes bd.data)).idx.summary (index (bd.genesis.bytes bd.data)).idx.sig = .ok :=
      (verdict_isOk_iff _).mp (by simpa using h4)
    have hpc_com : pc.committee = com := prepareCached_committee_eq bd (emptyWalk bd).cache com pc cache' hpc
    refine ⟨hbd, hgl, ?_, hcert, rfl, rfl, trivial, trivial⟩
    rw [hpc_com]

/-- `Walk.advance` succeeding extracts epoch `s.epoch + 1`'s committee from `EndOfEpochData` and
advances `epoch`, `next`, and `last` consistently. -/
theorem walk_advance_ok_sound (bd : Bundle) (w : Walk) (c : Certified) (i : Nat)
    (hok : (Sui.Walk.advance bd w c i).err = "") :
    let s := Summary.parse c.bytes c.summary
    let nc := Committee.ofSummary c.bytes s
    let w' := Sui.Walk.advance bd w c i
    w.err = "" ∧
    nc.err = 0 ∧
    w'.epoch = s.epoch + 1 ∧
    w'.next = i + 1 ∧
    w'.committee.committee = nc.committee ∧
    w'.last = ⟨c.digest, s.sequenceNumber, s.epoch, true⟩ ∧
    w'.pairings = w.pairings := by
  unfold Sui.Walk.advance at hok ⊢
  dsimp only at hok ⊢
  by_cases h1 : ((Committee.ofSummary c.bytes (Summary.parse c.bytes c.summary)).err != 0) = true
  · simp only [h1, ↓reduceIte, Walk.failed] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("entry ").length = 6 := rfl; omega))
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hnc : (Committee.ofSummary c.bytes (Summary.parse c.bytes c.summary)).err = 0 := by simpa using h1
  generalize hp : prepareCached bd w.cache (Committee.ofSummary c.bytes (Summary.parse c.bytes c.summary)).committee = res at hok ⊢
  rcases res with ⟨optPc, cache'⟩
  cases optPc with
  | none =>
    simp only [Walk.failed] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("entry ").length = 6 := rfl; omega))
  | some pc =>
    dsimp only at hok ⊢
    exact ⟨hok, hnc, rfl, rfl, prepareCached_committee_eq bd w.cache _ pc cache' hp, rfl, rfl⟩

/-- **Single Epoch-Bundle Step Soundness (`Sui.Walk.step`).** -/
theorem walk_step_ok_sound (bd : Bundle) (w : Walk)
    (hnotDone : Walk.done bd w = false)
    (hok : (Sui.Walk.step bd w).err = "") :
    w.err = "" ∧
    w.next < bd.entries.size ∧
    ∃ c, bd.certified w.next = some c ∧
      let s := Summary.parse c.bytes c.summary
      let w' := Sui.Walk.step bd w
      s.epoch = w.epoch ∧
      w.next.toUInt64 = w.epoch ∧
      s.endOfEpoch = true ∧
      (w.last.digest.size ≠ 0 → w.last.sequenceNumber < s.sequenceNumber) ∧
      c.check w.committee = .ok ∧
      (Committee.ofSummary c.bytes s).err = 0 ∧
      w'.epoch = w.epoch + 1 ∧
      w'.next = w.next + 1 ∧
      w'.committee.committee = (Committee.ofSummary c.bytes s).committee ∧
      w'.last = ⟨c.digest, s.sequenceNumber, w.epoch, true⟩ ∧
      w'.pairings = w.pairings + 1 := by
  have hd : w.err = "" ∧ w.next < bd.entries.size := by
    unfold Walk.done at hnotDone
    have h1 : (w.err != "") = false ∧ decide (w.next ≥ bd.entries.size) = false := by
      simpa [Bool.or_eq_false_iff] using hnotDone
    exact ⟨by simpa using h1.1, by simp only [decide_eq_false_iff_not] at h1; omega⟩
  unfold Sui.Walk.step at hok ⊢
  simp only [Id.run, pure, hnotDone, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  cases hc : bd.certified w.next with
  | none =>
    simp only [hc, Walk.failed] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("entry ").length = 6 := rfl; omega))
  | some c =>
    simp only [hc] at hok ⊢
    let why := checkEntry w.committee w.epoch (w.last.digest.size != 0) w.last.sequenceNumber c w.next
    by_cases hw : (why != "") = true
    · simp only [why, hw, ↓reduceIte, Walk.failed] at hok
      exact absurd hok (by simpa using hw)
    simp only [why, hw, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hwhy : why = "" := by simpa using hw
    have ⟨hep, hi, heoe, hseq, hchk⟩ :=
      checkEntry_ok_sound w.committee w.epoch (w.last.digest.size != 0) w.last.sequenceNumber c w.next hwhy
    have hpairCond : ((Summary.parse c.bytes c.summary).epoch == w.epoch &&
        (Summary.parse c.bytes c.summary).endOfEpoch) = true := by
      simp [hep, heoe]
    simp only [hpairCond, ↓reduceIte] at hok ⊢
    have ⟨_, hncErr, hwEp, hwNext, hwCom, hwLast, hwPair⟩ :=
      walk_advance_ok_sound bd { w with pairings := w.pairings + 1 } c w.next hok
    refine ⟨hd.1, hd.2, c, rfl, hep, hi, heoe, ?_, hchk, hncErr, ?_, hwNext, hwCom, ?_, hwPair⟩
    · intro hnz; exact hseq (bne_iff_ne.mpr hnz)
    · rw [hwEp, hep]
    · rw [hwLast, hep]

/-- Iterated bundle walk: `n` sequential applications of `Sui.Walk.step`. -/
def walkSteps (bd : Bundle) : Nat → Walk → Walk
  | 0, w => w
  | n + 1, w => walkSteps bd n (Sui.Walk.step bd w)

private theorem walk_step_preserves_err (bd : Bundle) (w : Walk) (hne : w.err ≠ "") :
    (Sui.Walk.step bd w).err ≠ "" := by
  have hd : Walk.done bd w = true := by unfold Walk.done; simp [hne]
  unfold Sui.Walk.step
  simp [Id.run, pure, hd, hne]

private theorem walkSteps_err_empty_imp_init (bd : Bundle) (n : Nat) (w : Walk)
    (hok : (walkSteps bd n w).err = "") :
    w.err = "" := by
  induction n generalizing w with
  | zero => exact hok
  | succ k ih =>
    by_cases hwe : w.err = ""
    · exact hwe
    · exact absurd (ih (Walk.step bd w) hok) (walk_step_preserves_err bd w hwe)

/-- **CROWN JEWEL: Inductive Chain-of-Trust Theorem Over Epoch Bundles (`walkSteps_chain_of_trust`).**
Starting from `w0 := Walk.genesis bd anchor`, if `n` steps of `Walk.step` succeed (`w_n.err = ""`)
with `n ≤ bd.entries.size`, then:
1. Genesis checkpoint 0 was cryptographically anchored to `anchor`, decoded, content/tx/output
   verified, and certified under committee 0,
2. The walk reached `epoch = n.toUInt64`, `next = n`, `pairings = n + 1`,
3. For EVERY epoch `k < n`, entry `k` decoded to a certified end-of-epoch summary `c_k` of epoch `k`
   whose BLS + quorum certificate verified under epoch `k`'s committee `w_k.committee`, AND epoch
   `k + 1`'s committee `w_{k+1}.committee` was extracted from `c_k`'s `EndOfEpochData`! -/
theorem walkSteps_chain_of_trust (bd : Bundle) (anchor : ByteArray) (n : Nat)
    (hle : n ≤ bd.entries.size)
    (hok : (walkSteps bd n (Sui.Walk.genesis bd anchor)).err = "") :
    let w0 := Sui.Walk.genesis bd anchor
    let wn := walkSteps bd n w0
    Sui.genesisCommittee (bd.genesis.bytes bd.data) anchor = ("", w0.committee.committee) ∧
    wn.epoch = n.toUInt64 ∧
    wn.next = n ∧
    wn.pairings = n + 1 ∧
    ∀ k, k < n →
      let wk := walkSteps bd k w0
      ∃ c, bd.certified k = some c ∧
        let s := Summary.parse c.bytes c.summary
        s.epoch = k.toUInt64 ∧
        s.endOfEpoch = true ∧
        c.check wk.committee = .ok ∧
        (Committee.ofSummary c.bytes s).err = 0 ∧
        (walkSteps bd (k + 1) w0).committee.committee = (Committee.ofSummary c.bytes s).committee := by
  have hstep_snoc : ∀ m (w : Walk), walkSteps bd (m + 1) w = Walk.step bd (walkSteps bd m w) := by
    intro m
    induction m with
    | zero => intro w; rfl
    | succ k ih => intro w; exact ih (Walk.step bd w)
  have hgenOk : (Walk.genesis bd anchor).err = "" :=
    walkSteps_err_empty_imp_init bd n (Walk.genesis bd anchor) hok
  have hgen := walk_genesis_ok_sound bd anchor hgenOk
  have hmain : ∀ m, m ≤ bd.entries.size → (walkSteps bd m (Walk.genesis bd anchor)).err = "" →
      (walkSteps bd m (Walk.genesis bd anchor)).epoch = m.toUInt64 ∧
      (walkSteps bd m (Walk.genesis bd anchor)).next = m ∧
      (walkSteps bd m (Walk.genesis bd anchor)).pairings = m + 1 ∧
      ∀ k, k < m →
        let wk := walkSteps bd k (Walk.genesis bd anchor)
        ∃ c, bd.certified k = some c ∧
          let s := Summary.parse c.bytes c.summary
          s.epoch = k.toUInt64 ∧
          s.endOfEpoch = true ∧
          c.check wk.committee = .ok ∧
          (Committee.ofSummary c.bytes s).err = 0 ∧
          (walkSteps bd (k + 1) (Walk.genesis bd anchor)).committee.committee =
            (Committee.ofSummary c.bytes s).committee := by
    intro m
    induction m with
    | zero =>
      intro _ _
      exact ⟨hgen.2.2.2.2.1, hgen.2.2.2.2.2.1, hgen.2.2.2.2.2.2.1, fun _ hk => by omega⟩
    | succ k ih =>
      intro hkle hsuccOk
      rw [hstep_snoc] at hsuccOk
      have hkOk : (walkSteps bd k (Walk.genesis bd anchor)).err = "" := by
        by_cases he : (walkSteps bd k (Walk.genesis bd anchor)).err = ""
        · exact he
        · exact absurd hsuccOk (walk_step_preserves_err bd _ he)
      have ⟨hkEp, hkNext, hkPair, hkAll⟩ := ih (by omega) hkOk
      have hnotDone : Walk.done bd (walkSteps bd k (Walk.genesis bd anchor)) = false := by
        unfold Walk.done
        simp only [hkOk, bne_self_eq_false, hkNext, Bool.false_or, decide_eq_false_iff_not]
        omega
      have hst := walk_step_ok_sound bd (walkSteps bd k (Walk.genesis bd anchor)) hnotDone hsuccOk
      obtain ⟨_, _, c, hcertSome, hsEp, _, hsEoe, _, hchk, hncErr, hwEp, hwNext, hwCom, _, hwPair⟩ := hst
      rw [hkNext] at hcertSome hwNext
      rw [hkEp] at hsEp hwEp
      rw [hkPair] at hwPair
      have hsuccEp : k.toUInt64 + 1 = (k + 1).toUInt64 := by simp [Nat.toUInt64]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep_snoc, hwEp, hsuccEp]
      · rw [hstep_snoc, hwNext]
      · rw [hstep_snoc, hwPair]
      · intro j hj
        by_cases hjk : j < k
        · exact hkAll j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          refine ⟨c, hcertSome, hsEp, hsEoe, hchk, hncErr, ?_⟩
          rw [hstep_snoc]
          exact hwCom
  have ⟨h1, h2, h3, h4⟩ := hmain n hle hok
  exact ⟨hgen.2.2.1, h1, h2, h3, h4⟩

/-- Weak-subjectivity entry (`Walk.trusted`) soundness: accepts ONLY an end-of-epoch entry at `seq`
matching `digest` and carrying epoch `i = bd.entryAt seq`. -/
theorem walk_trusted_ok_sound (bd : Bundle) (seq : UInt64) (digest : ByteArray)
    (hok : (Sui.Walk.trusted bd seq digest).err = "") :
    let i := bd.entryAt seq
    bd.err = "" ∧
    i < bd.entries.size ∧
    ∃ c, bd.certified i = some c ∧
      let s := Summary.parse c.bytes c.summary
      c.digest = digest ∧
      s.endOfEpoch = true ∧
      s.epoch = i.toUInt64 ∧
      (Sui.Walk.trusted bd seq digest).epoch = i.toUInt64 + 1 ∧
      (Sui.Walk.trusted bd seq digest).next = i + 1 := by
  unfold Sui.Walk.trusted at hok ⊢
  simp only [Id.run, pure] at hok ⊢
  by_cases h1 : (bd.err != "") = true
  · simp only [h1, ↓reduceIte, Walk.failed] at hok
    exact absurd hok (by simpa using h1)
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hbd : bd.err = "" := by simpa using h1
  by_cases h2 : bd.entryAt seq ≥ bd.entries.size
  · simp only [h2, ↓reduceIte, Walk.failed] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("checkpoint ").length = 11 := rfl; omega))
  simp only [h2, ↓reduceIte] at hok ⊢
  have hilt : bd.entryAt seq < bd.entries.size := by omega
  cases hc : bd.certified (bd.entryAt seq) with
  | none =>
    simp only [hc, Walk.failed] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("entry ").length = 6 := rfl; omega))
  | some c =>
    simp only [hc] at hok ⊢
    by_cases h3 : (c.digest != digest) = true
    · simp only [h3, ↓reduceIte, Walk.failed] at hok
      exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("checkpoint ").length = 11 := rfl; omega))
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hdig : c.digest = digest := by simpa using h3
    by_cases h4 : (!(Summary.parse c.bytes c.summary).endOfEpoch ||
        (Summary.parse c.bytes c.summary).epoch != (bd.entryAt seq).toUInt64) = true
    · simp only [h4, ↓reduceIte, Walk.failed] at hok
      exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("entry ").length = 6 := rfl; omega))
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have h4' : (Summary.parse c.bytes c.summary).endOfEpoch = true ∧
        (Summary.parse c.bytes c.summary).epoch = (bd.entryAt seq).toUInt64 := by
      simpa [Bool.or_eq_true, bne_iff_ne] using h4
    have ⟨_, _, hwEp, hwNext, _, _, _⟩ := walk_advance_ok_sound bd (emptyWalk bd) c (bd.entryAt seq) hok
    exact ⟨hbd, hilt, c, rfl, hdig, h4'.1, h4'.2, by rw [hwEp, h4'.2], hwNext⟩

/-- `Bundle.parse` rejects any input shorter than 16 bytes, missing `"SUIEPOCH"` magic, or with
bundle version `≠ 1`. -/
theorem bundle_parse_header_sound (d : ByteArray) (hok : (Sui.Bundle.parse d).err = "") :
    d.size ≥ 16 ∧ Fast.sameAt d 0 Sui.bundleMagic 0 8 = true ∧ Bcs.u32At d 8 = 1 := by
  unfold Sui.Bundle.parse at hok
  simp only [Id.run, pure, Bind.bind] at hok
  by_cases h1 : (decide (d.size < 16) || !Fast.sameAt d 0 bundleMagic 0 8) = true
  · simp [h1, badBundle] at hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  have h1' : d.size ≥ 16 ∧ Fast.sameAt d 0 bundleMagic 0 8 = true := by
    have hp : decide (d.size < 16) = false ∧ (!Fast.sameAt d 0 bundleMagic 0 8) = false := by
      simpa [Bool.or_eq_false_iff] using h1
    exact ⟨by simp only [decide_eq_false_iff_not] at hp; omega, by simpa using hp.2⟩
  by_cases h2 : (Bcs.u32At d 8 != 1) = true
  · simp only [h2, ↓reduceIte, badBundle] at hok
    exact False.elim (nonempty_str_eq_empty_elim hok (by simp only [String.length_append, toString_str]; have : ("bundle version ").length = 15 := rfl; omega))
  exact ⟨h1'.1, h1'.2, by simpa using h2⟩

/-- `WalkShare.encode` always has size `28 + w.err.toUTF8.size`. -/
theorem walkShare_encode_size (w : WalkShare) :
    w.encode.size = 28 + w.err.toUTF8.size := by
  unfold WalkShare.encode
  rw [Proofs.byteArray_append_size, push32_size, push64_size, push64_size, push64_size]
  have hempty : (ByteArray.emptyWithCapacity 64).size = 0 := rfl
  omega

end Proofs.SuiVerify.CheckpointVerify
