import Proof.K.Shape.Rows
import Proof.K.Judgment.Equality.Premises
import Proof.K.Judgment.Application.Stores

/-! Interpretation of the Shape guard, bus 154, in the exported K circuit.

`shapeGuards` derives `Judgment.Equality.ShapeGuards` for every unit
request of a checked batch. A request is served by a selected row of the
grouped AIR 236 (`selected_of_request`), and the member of that row gives
the constructor of `VLean.Core.Shape`.

| member | theorem | constructor | reads |
| --- | --- | --- | --- |
| `shape-const` | `shape_of_const` | `shape_const` | Spine, head record, array record, NatOp |
| `shape-other` | `shape_of_other` | `shape_other` | Spine, head record, array record |

The head record and the array record are read from the expression and
array stores of the same batch. Two auxiliary buses enter as premises on
the unit requests that are actually issued.

| premise | bus | providers | status |
| --- | --- | --- | --- |
| `ReadsSpine` | 15 | AIRs 122 and 123 | derived in `Proof.K.Shape.Spine` |
| `ReadsNatOp` | 147 | the slot store, AIR 11 | open |

`ReadsNatOp` relates the class and the eliminator flag of a requested
slot record to the environment at the slot of its identifier. -/

set_option autoImplicit false
namespace VLean.K.Shape

open Swirl Core Expressions
open Judgment.Application (Store)

/-- Interpretation of the Spine bus (15) on the unit requests that are
actually issued: the subject decomposes into the head applied to the
entries of the argument array. Terms and arrays use the readers of the
expression and array stores. -/
def ReadsSpine (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {e head args : F}, ((15, [e, head, args]), (1 : F)) ∈ events →
    Core.Spine (readExpr d traces e) (readExpr d traces head) (Arrays.readArray d traces args)

/-- Correspondence between the NatOp records (bus 147) that are actually
requested and the environment, at the slot that the decoders assign to the
identifier. Only the direction from the environment to the record is
needed: a primitive of the environment has its class in the record, and an
eliminator of the environment has a nonzero flag. -/
structure ReadsNatOp (d : Decoders) (env : Environment) (events : List Event) : Prop where
  natOpClass : ∀ {slot cls elim : F}, ((147, [slot, cls, elim]), (1 : F)) ∈ events →
    env.natOpClass (d.slot slot) ≠ 0 → cls.val = env.natOpClass (d.slot slot)
  eliminator : ∀ {slot cls elim : F}, ((147, [slot, cls, elim]), (1 : F)) ∈ events →
    env.eliminator (d.slot slot) = true → elim ≠ 0

/-- Records that carry the class and the eliminator flag of the
environment satisfy the correspondence. -/
theorem ReadsNatOp.of_records {d : Decoders} {env : Environment} {events : List Event}
    (cls_eq : ∀ {slot cls elim : F}, ((147, [slot, cls, elim]), (1 : F)) ∈ events →
      env.natOpClass (d.slot slot) = cls.val)
    (elim_eq : ∀ {slot cls elim : F}, ((147, [slot, cls, elim]), (1 : F)) ∈ events →
      (env.eliminator (d.slot slot) = true ↔ elim = 1)) :
    ReadsNatOp d env events where
  natOpClass sent _ := (cls_eq sent).symm
  eliminator sent on := by
    rw [(elim_eq sent).mp on]
    decide

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {x : F} {env : Environment} {m : Member}

/-- The number of arguments is the length column of the array record. -/
theorem Selected.args_length (h : Selected m params r events x)
    (store : Store key params pvs heights traces events d) :
    (Arrays.readArray d traces (cell r.cur 2)).length = (cell r.cur Member.length).val :=
  (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    h.argsRecord).1

/-- `shape-const`: the subject is a spine over a constant whose slot is
not an eliminator, and it is not a primitive application. -/
theorem shape_of_const (store : Store key params pvs heights traces events d)
    (spine : ReadsSpine d traces events) (natOp : ReadsNatOp d env events)
    (h : Selected .const params r events x) : Core.Shape env (readExpr d traces x) := by
  have checks := h.constChecks
  have sent : ((3, [cell r.cur 42, cell r.cur 43, cell r.cur 44, cell r.cur 45, cell r.cur 46,
      cell r.cur 47, cell r.cur 48, cell r.cur 49, cell r.cur 50]), (1 : F)) ∈ events :=
    h.headRecord
  obtain ⟨row, eq, tag, slot, levels⟩ := store.read_ctor sent
  have head : readExpr d traces (cell r.cur 42) =
      .const (d.slot (cell r.cur 9)) (d.readLevels (cell r.cur 45)) := by
    simpa [construct, tag, slot, levels, checks.kind, checks.slot] using eq
  have decomposition : Core.Spine (readExpr d traces x) (readExpr d traces (cell r.cur 42))
      (Arrays.readArray d traces (cell r.cur 2)) := spine h.spine
  rw [head] at decomposition
  have length := h.args_length store
  have record := h.natOp
  refine .shape_const _ _ _ _ decomposition ?_ ?_ ?_
  · cases on : env.eliminator (d.slot (cell r.cur 9)) with
    | false => rfl
    | true => exact absurd checks.elim (natOp.eliminator record on)
  · intro notNone notSucc two
    have cls := natOp.natOpClass record notNone
    rw [length] at two
    refine checks.binary ?_ ?_ (Fin.ext two)
    · intro zero
      rw [zero] at cls
      exact notNone cls.symm
    · intro fifteen
      rw [fifteen] at cls
      exact notSucc cls.symm
  · intro isSucc one
    have cls := natOp.natOpClass record (by rw [isSucc]; decide)
    rw [length] at one
    exact checks.unary (Fin.ext (cls.trans isSucc)) (Fin.ext one)

/-- `shape-other`: the subject is a spine over a free variable, sort, pi,
natural literal or string literal, or it is a lambda without arguments. -/
theorem shape_of_other (store : Store key params pvs heights traces events d)
    (spine : ReadsSpine d traces events) (h : Selected .other params r events x) :
    Core.Shape env (readExpr d traces x) := by
  have sent : ((3, [cell r.cur 18, cell r.cur 19, cell r.cur 20, cell r.cur 21, cell r.cur 22,
      cell r.cur 23, cell r.cur 24, cell r.cur 25, cell r.cur 26]), (1 : F)) ∈ events :=
    h.headRecord
  obtain ⟨row, eq, tag, _, _⟩ := store.read_ctor sent
  have decomposition : Core.Spine (readExpr d traces x) (readExpr d traces (cell r.cur 18))
      (Arrays.readArray d traces (cell r.cur 2)) := spine h.spine
  have length := h.args_length store
  refine .shape_other _ _ _ decomposition ?_
  rw [eq]
  rcases h.otherCheck with kind | kind | kind | kind | kind | ⟨kind, bare⟩
  · simp [construct, tag, kind, otherHead]
  · simp [construct, tag, kind, otherHead]
  · simp [construct, tag, kind, otherHead]
  · simp [construct, tag, kind, otherHead, Primitive.Literal.expr]
  · simp [construct, tag, kind, otherHead]
  · have empty : (Arrays.readArray d traces (cell r.cur 2)).length = 0 := by
      rw [length, bare]
      rfl
    simpa [construct, tag, kind, otherHead] using empty

/-- Every unit request on the Shape bus of a checked batch is a Shape
fact about the term read at its identifier. -/
theorem shapeGuards {Γ : Families.Context}
    (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true)
    (spine : ReadsSpine d traces events) (natOp : ReadsNatOp d Γ.1 events) :
    Judgment.Equality.ShapeGuards (d.reading traces) Γ events := by
  intro x sent
  obtain ⟨m, r, h⟩ := selected_of_request store.batch inventory sent
  cases m with
  | const => exact shape_of_const store spine natOp h
  | other => exact shape_of_other store spine h

end VLean.K.Shape
