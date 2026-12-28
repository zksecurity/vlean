import Proof.K.Slot.Interface
import Proof.K.ExportCore.Static

/-! Quotient interface hashes are supplied by the setup replay. Check
the slot positions on each of the four import selectors and recover the
same type opening as for the dynamically hashed interfaces. -/

set_option autoImplicit false
namespace VLean.K.Slot.Interface
open Swirl J0 Expressions ExportCore
open private staticLayout from Proof.K.ExportCore.Static

variable {key : OracleCircuit} {a : Air} {r : Frame} {params : Array F}
  {out events : List Event} {arena : Nat → Vector F 8} {log : Log}

set_option maxRecDepth 8192 in
private theorem typeRoots :
    SetupData.roots[106]? = some 9657 ∧ SetupData.roots[111]? = some 9668 ∧
    SetupData.roots[116]? = some 9693 ∧ SetupData.roots[121]? = some 9721 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

attribute [local irreducible] SetupData.literals SetupData.steps SetupData.roots

def quotientArity (i : Nat) : F := if i = 2 then 2 else 1

theorem quotient_type (replay : SetupReplay arena params log) {i : Nat} (hi : i < 4) :
    TypeOpening log (paramDigest params (1728 + 80 * i)) (quotientArity i)
      (paramDigest params (1696 + 80 * i)) := by
  obtain ⟨size, z, _, one, two, _, h1, h2, q0, q1, q2, q3, _, r0, r1, r2, r3⟩ := staticLayout
  obtain ⟨t0, t1, t2, t3⟩ := typeRoots
  have ho := replay.step _ _ _ h1
  have ht := replay.step _ _ _ h2
  rw [size, replay.literal _ _ z, replay.literal _ _ one] at ho
  rw [size, replay.literal _ _ z, replay.literal _ _ two] at ht
  have step0 := replay.step _ _ _ q0
  have step1 := replay.step _ _ _ q1
  have step2 := replay.step _ _ _ q2
  have step3 := replay.step _ _ _ q3
  rw [size] at step0 step1 step2 step3
  interval_cases i
  · change TypeOpening log (paramDigest params (16 * 108)) 1 (paramDigest params (16 * 106))
    rw [root_digest replay r0, root_digest replay t0]
    exact ⟨72, List.replicate 6 0, [_], .step ho (.step step0 .done), rfl⟩
  · change TypeOpening log (paramDigest params (16 * 113)) 1 (paramDigest params (16 * 111))
    rw [root_digest replay r1, root_digest replay t1]
    exact ⟨72, List.replicate 6 0, [_], .step ho (.step step1 .done), rfl⟩
  · change TypeOpening log (paramDigest params (16 * 118)) 2 (paramDigest params (16 * 116))
    rw [root_digest replay r2, root_digest replay t2]
    exact ⟨72, List.replicate 6 0, [_], .step ht (.step step2 .done), rfl⟩
  · change TypeOpening log (paramDigest params (16 * 123)) 1 (paramDigest params (16 * 121))
    rw [root_digest replay r3, root_digest replay t3]
    exact ⟨72, List.replicate 6 0, [_], .step ho (.step step3 .done), rfl⟩

local notation "c" => Swirl.Expr.cur

def checkQuotient (a : Air) (i : Nat) : Bool :=
  let gate := c (6 + i)
  a.zeros.contains (.mul gate (.sub (c 34) (.lit (quotientArity i)))) &&
  Address.tied a gate (Limbs.row 35).exprs (Limbs.params (1696 + 80 * i)).exprs &&
  Address.tied a gate (Limbs.row 59).exprs (Limbs.params (1728 + 80 * i)).exprs

def checkQuotients (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.id != 211 || (List.range 4).all (checkQuotient a)

theorem quotient_opening (checked : checkQuotients key = true)
    (replay : SetupReplay arena params log) (member : a ∈ key.circuit.airs) (air : a.id = 211)
    (accepted : row a params r = some out) {i : Nat} (hi : i < 4)
    (live : cell r.cur (6+i) = 1) :
    TypeOpening log ((Limbs.row 59).read params r) (cell r.cur 34)
      ((Limbs.row 35).read params r) := by
  have test := List.all_eq_true.mp checked _ member
  simp only [air, bne_self_eq_false, Bool.false_or] at test
  have layout := List.all_eq_true.mp test i (List.mem_range.mpr hi)
  simp only [checkQuotient, Bool.and_eq_true, List.contains_iff_mem] at layout
  obtain ⟨⟨size, ty⟩, info⟩ := layout
  have zero := L.row_zero accepted size
  simp only [total, live, Fin.one_mul] at zero
  have arity : cell r.cur 34 = quotientArity i := by grind
  have on : total params r (c (6 + i)) = 1 := live
  have bind {off slot : Nat} (h : Address.tied a (c (6+i)) (Limbs.row off).exprs
      (Limbs.params slot).exprs = true) :
      (Limbs.row off).read params r = paramDigest params slot := by
    rw [← read_params params r slot]
    exact Address.tied_sound (row_total accepted).1 on h
  rw [bind info, bind ty, arity]
  exact quotient_type replay hi

end VLean.K.Slot.Interface
