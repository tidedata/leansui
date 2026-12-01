import Sui.VerifyBls
import ConfJson

/-!
# Committees as the client derives them

Epoch 0's committee from the genesis checkpoint (`chk/0.chk`, the active validators of its
system state object: `Committee.ofGenesis`), epoch `e`'s from the end-of-epoch data of epoch
`e - 1`'s last checkpoint (`Committee.ofSummary`), whose sequence number comes from the corpus's
`epochs.jsonl` (`GetEpoch` from Mysten's archive). Every key is decoded once (`Sui.prepare`, the
"every key decodes" rule of `Committee::new`). zui's suites derive theirs the same way (zui
`src/checkpoint/conformance.zig`, `Store`); nothing here reads a committee from the truth.
-/

namespace Conf
open Sui

structure Store where
  corpus : String
  /-- Last checkpoint of epoch `e` (meaningful when `hasLast[e]`). -/
  last : Array Nat
  hasLast : Array Bool
  /-- First checkpoint and protocol version of epoch `e`. -/
  first : Array Nat
  pv : Array Nat
  /-- Committees derived so far: `ready[e]`, then `why[e]` ("" when it was derived) and the
  committee. -/
  ready : Array Bool
  why : Array String
  comms : Array PreparedCommittee
  deriving Inhabited

/-- Reads `<corpus>/epochs.jsonl`; `none` when its epochs are not 0, 1, 2, ... in order. -/
def Store.load (corpus : String) : IO (Option Store) := do
  let raw ← IO.FS.readBinFile (corpus ++ "/epochs.jsonl")
  let mut st : Store := ⟨corpus, #[], #[], #[], #[], #[], #[], #[]⟩
  for l in lines raw do
    let e := numAt l (field l "epoch")
    if e != st.last.size then
      return none
    let lp := field l "last"
    let has := !(isNull l lp)
    st := { st with last := st.last.push (if has then numAt l lp else 0), hasLast := st.hasLast.push has,
                    first := st.first.push (numAt l (field l "first")), pv := st.pv.push (numAt l (field l "pv")),
                    ready := st.ready.push false, why := st.why.push "", comms := st.comms.push default }
  return some st

/-- The committee of epoch `e`, derived from the corpus: ("", committee) or (why not, _). -/
def derive (st : Store) (e : Nat) : IO (String × PreparedCommittee) := do
  let mut nc : NewCommittee := default
  if e == 0 then
    let b ← IO.FS.readBinFile (st.corpus ++ "/chk/0.chk")
    let r := index b
    if r.err != 0 then
      return ("the genesis checkpoint does not decode", default)
    nc := Committee.ofGenesis b r.idx
  else
    if e - 1 >= st.last.size || !st.hasLast[e - 1]! then
      return (s!"epoch {e - 1} has no last checkpoint", default)
    let seq := st.last[e - 1]!
    let b ← IO.FS.readBinFile s!"{st.corpus}/chk/{seq}.chk"
    let r := index b
    if r.err != 0 then
      return (s!"checkpoint {seq} does not decode", default)
    let s := Summary.parse b r.idx.summary
    if !s.endOfEpoch || s.epoch.toNat != e - 1 then
      return (s!"checkpoint {seq} is not the end of epoch {e - 1}", default)
    nc := Committee.ofSummary b s
  if nc.err != 0 then
    return (s!"Committee::new refuses it (code {nc.err})", default)
  match prepare nc.committee with
  | none => return ("a key does not decode", default)
  | some p => return ("", p)

/-- `st` with epoch `e`'s committee derived (when `e` is an epoch of the index). -/
def Store.get (st : Store) (e : Nat) : IO Store := do
  if e >= st.ready.size || st.ready[e]! then
    return st
  let res ← derive st e
  return { st with ready := st.ready.set! e true, why := st.why.set! e res.1, comms := st.comms.set! e res.2 }

/-- Why epoch `e` has no committee ("" when it has one; call `get` first). -/
def Store.missing (st : Store) (e : Nat) : String :=
  if e >= st.ready.size then s!"epoch {e} is not in epochs.jsonl"
  else if !st.ready[e]! then s!"epoch {e} not derived"
  else st.why[e]!

end Conf
