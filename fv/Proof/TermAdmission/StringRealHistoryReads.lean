/- Use the proof of a reached history to look up exact typed slots. This
   avoids unfolding hundreds of accumulated context disjunctions per read. -/
import Proof.TermAdmission.StringRealReadSupport
import Proof.TermAdmission.HistoryExactReads

set_option autoImplicit false
namespace VLean.TermAdmission.StringRealHistoryReads
open scoped StringRealReadSupport

scoped macro "replayHistoryReads" "(" s:term "," h:term ")" : tactic => `(tactic| (
  let r := $s
  let a := r.basic
  have := a.literals
  have := a.literals.slots
  have := a.recf
  have := a.zerof
  have := a.fam.indData
  have := a.pprod
  have := a.proj
  have := a.bool
  have := a.ofnat
  have := a.le
  have := a.lt
  have := a.add
  have := a.hadd
  have := a.sub
  have := a.hsub
  have := a.recf.recData
  have := a.bool.data
  have := r.decidable
  have := r.mul
  have := r.hmul
  have := r.mod
  have := r.hmod
  have := r.natpow
  have := r.pow
  have := r.hpow
  constructor <;> first
  | exact HistoryExactReads.typeAt $h rfl
  | exact HistoryExactReads.valueAt $h rfl
  | recordedSlot))


end VLean.TermAdmission.StringRealHistoryReads
