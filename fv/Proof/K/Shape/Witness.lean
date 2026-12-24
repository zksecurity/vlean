import Proof.K.Shape
import Spec.TermAdmission.PointDeclarations

/-! Rows on which the hypotheses of the Shape interpretation hold.

Each row below is accepted by AIR 236 of the production fixture, with
every polynomial of that AIR, and provides one Shape fact. The same rows
satisfy `Selected`, so the branch checks of `Proof.K.Shape.Rows` are
derived from hypotheses that hold on accepted rows. The last section
gives an environment with a primitive for which `ReadsNatOp` holds on the
record that a row requests.

The rows are single rows. No evaluation of the whole circuit is built
here, so this is not a `Batch`. -/

set_option autoImplicit false
namespace VLean.K.Shape.Witness

open Swirl Core Expressions

/-- A row of `width` columns that holds the listed cells and zero elsewhere. -/
def sparse (width : Nat) (cells : List (Nat × F)) : Array F :=
  ⟨(List.range width).map fun i => (cells.lookup i).getD 0⟩

/-- An interior frame over the row. Its next row is zero. -/
def frame (width : Nat) (cells : List (Nat × F)) : Frame :=
  ⟨sparse width cells, sparse width [], #[], false, false⟩

/-- `shape-const` on the term 40. Its head 30 is the constant of slot 5
and its arguments are the array 11 of length one. The NatOp record of the
slot has class 3 and no eliminator flag. Columns 60, 62 and 64 are the
inverses of 3, -12 and -1. -/
def constRow : Frame := frame 71
  [(0, 1), (2, 11), (3, 1), (4, 10), (5, 21), (6, 1), (9, 5),
    (33, 40), (42, 30), (43, 3), (44, 5), (45, 8), (51, 8),
    (57, 3), (60, 1342177281), (62, 167772160), (64, 2013265920), (65, 1), (69, 1)]

/-- `shape-other` on the term 40, a lambda, with the empty array 10.
Columns 28, 30, 32, 34 and 36 are the inverses of 4, 3, -1, -4 and -5. -/
def otherRow : Frame := frame 71
  [(1, 1), (2, 10), (9, 40), (18, 40), (19, 5),
    (28, 1509949441), (30, 1342177281), (32, 2013265920), (34, 503316480),
    (36, 402653184), (37, 1), (39, 1), (41, 1), (70, 1)]

/-- The AIR at `index` accepts the row with all of its polynomials and
the row emits the event. -/
def accepts (key : OracleCircuit) (index : Nat) (r : Frame) (event : Event) : Bool :=
  (key.circuit.airs[index]?).any fun a =>
    (row a #[] r).any fun events => events.contains event

/- Executable check against the decoded production fixture: each row is
accepted and provides its fact once. -/
#guard Generated.candidateCircuit.any fun key =>
  accepts key air constRow ((bus, [40]), -1) &&
  accepts key air otherRow ((bus, [40]), -1)

/- Controls on the same fixture. A binary primitive on two arguments, a
successor on one argument, an eliminator head and a lambda with an
argument are not accepted. -/
#guard Generated.candidateCircuit.any fun key =>
  !accepts key air
    (frame 71 [(0, 1), (2, 11), (3, 1), (4, 10), (5, 21), (6, 2), (9, 5),
      (33, 40), (42, 30), (43, 3), (44, 5), (45, 8), (51, 8),
      (57, 3), (60, 1342177281), (62, 167772160), (63, 1), (66, 1), (67, 1), (69, 1)])
    ((bus, [40]), -1) &&
  !accepts key air
    (frame 71 [(0, 1), (2, 11), (3, 1), (4, 10), (5, 21), (6, 1), (9, 5),
      (33, 40), (42, 30), (43, 3), (44, 5), (45, 8), (51, 8),
      (57, 15), (60, 1879048193), (61, 1), (64, 2013265920), (65, 1), (68, 1), (69, 1)])
    ((bus, [40]), -1) &&
  !accepts key air
    (frame 71 [(0, 1), (2, 11), (3, 1), (4, 10), (5, 21), (6, 1), (9, 5),
      (33, 40), (42, 30), (43, 3), (44, 5), (45, 8), (51, 8),
      (58, 1), (59, 1), (62, 134217728), (64, 2013265920), (65, 1), (69, 1)])
    ((bus, [40]), -1) &&
  !accepts key air
    (frame 71 [(1, 1), (2, 11), (3, 1), (4, 10), (5, 21), (6, 1), (9, 40), (18, 30), (19, 5),
      (28, 1509949441), (30, 1342177281), (32, 2013265920), (34, 503316480),
      (36, 402653184), (37, 1), (40, 1), (70, 1)])
    ((bus, [40]), -1)

/-- The row of `shape-const` is selected and provides the guard of 40. -/
theorem constRow_selected :
    Selected .const #[] constRow (Member.const.requests.map (emit #[] constRow)) 40 :=
  ⟨by decide, by decide, by decide, fun _ mem => List.mem_map.mpr ⟨_, mem, rfl⟩⟩

/-- The row of `shape-other` is selected and provides the guard of 40. -/
theorem otherRow_selected :
    Selected .other #[] otherRow (Member.other.requests.map (emit #[] otherRow)) 40 :=
  ⟨by decide, by decide, by decide, fun _ mem => List.mem_map.mpr ⟨_, mem, rfl⟩⟩

/-- An environment without primitives and without eliminators satisfies
the NatOp premise on every list of events. -/
theorem readsNatOp_of_plain {d : Decoders} {env : Environment} {events : List Event}
    (plain : ∀ i, env.natOpClass i = 0) (kept : ∀ i, env.eliminator i = false) :
    ReadsNatOp d env events where
  natOpClass _ primitive := absurd (plain _) primitive
  eliminator _ on := by
    rw [kept] at on
    cases on

/-- The only NatOp record that `constRow` requests is the one of slot 5,
with class 3 and no eliminator flag. -/
theorem constRow_records :
    ∀ event ∈ Member.const.requests.map (emit #[] constRow), event.1.1 = 147 →
      event.1.2 = [5, 3, 0] := by
  decide

/-- The NatOp premise holds on the requests of `constRow` in an
environment whose slots are primitives of class 3. The class of the
environment is the class of the requested record. -/
theorem constRow_natOp (d : Decoders) :
    ReadsNatOp d { Admission.empty.1 with natOpClass := fun _ => 3 }
      (Member.const.requests.map (emit #[] constRow)) where
  natOpClass sent _ := by
    have fields := constRow_records _ sent rfl
    simp only [List.cons.injEq, and_true] at fields
    obtain ⟨-, rfl, -⟩ := fields
    rfl
  eliminator _ on := by
    cases on

end VLean.K.Shape.Witness
