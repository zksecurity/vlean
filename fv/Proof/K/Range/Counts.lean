import Proof.K.Compression.Counts

/-! Additional bit constraints for lookup counts with a leading constant one.
The exporter drops the leading zero when normalizing their bit polynomials. -/

set_option autoImplicit false
namespace VLean.K.Range

open Swirl

private def withoutOne : Expr → Expr
  | .add a b => if a = .lit 1 then b else .add (withoutOne a) b
  | e => .sub e (.lit 1)

private theorem total_withoutOne (params : Array F) (r : Frame) (e : Expr) :
    total params r (withoutOne e) = total params r e - 1 := by
  induction e <;> try rfl
  case add a b ih _ =>
    rw [withoutOne]
    split
    · next eq => subst a; simp only [total]; grind
    · simp only [total, ih]; grind

private def gatedComplementBit (zeros : List Expr) : Expr → Bool
  | .mul gate count =>
    Compression.countBit zeros gate &&
      decide (.mul gate (.mul count (withoutOne count)) ∈ zeros)
  | _ => false

private theorem gatedComplementBit_sound {zeros : List Expr} {count : Expr}
    {params : Array F} {r : Frame}
    (checked : gatedComplementBit zeros count = true)
    (satisfied : ∀ poly ∈ zeros, total params r poly = 0) :
    total params r count = 0 ∨ total params r count = 1 := by
  cases count <;> simp only [gatedComplementBit, Bool.and_eq_true, decide_eq_true_eq,
    Bool.false_eq_true] at checked
  rename_i gate count
  rcases Compression.countBit_sound checked.1 satisfied with off | on
  · left
    simp only [total, off, Fin.zero_mul]
  · have z := satisfied _ checked.2
    simp only [total, total_withoutOne, on, Fin.one_mul] at z
    simpa only [total, on, Fin.one_mul] using babyBear_bit _ z

def requestCountBit (zeros : List Expr) (count : Expr) : Bool :=
  count == .lit 1 || Compression.countBit zeros count || gatedComplementBit zeros count

theorem requestCountBit_sound {zeros : List Expr} {count : Expr}
    {params : Array F} {r : Frame}
    (checked : requestCountBit zeros count = true)
    (satisfied : ∀ poly ∈ zeros, total params r poly = 0) :
    total params r count = 0 ∨ total params r count = 1 := by
  simp only [requestCountBit, Bool.or_eq_true, beq_iff_eq] at checked
  rcases checked with (rfl | bit) | complement
  · exact .inr rfl
  · exact Compression.countBit_sound bit satisfied
  · exact gatedComplementBit_sound complement satisfied

def routingMatches (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    a.id == 0 || a.id == 1 || a.interactions.all fun i =>
      (i.bus != 0 && i.bus != 124) || requestCountBit a.zeros i.count

end VLean.K.Range
