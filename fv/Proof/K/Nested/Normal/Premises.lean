import Proof.K.Nested.Normal.Reading
import Proof.K.Nested.Shift.Rows
import Proof.K.Spine
import Proof.K.Judgment.Quotient.Apps

/-! The facts that the normalization rows read on buses they do not provide.
Each one is stated at the unit requests of its bus and nowhere else.

The header, stage and view tables belong to other rule families of the
nested public certificate; their readings are premises of this module's
theorems. The readings of NpInst1, NpLInst, NpLpIn, NpLBB, Spine and Apps
are derived from their checked inventories in `Proof/K/Nested/Normal.lean`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open Swirl Expressions
open CoreSoundness (Names)
open VLean.Core (exprLpb)
open VLean.Core.Families.Nested.PublicCheck
open Substitution (substExpr positionalLookup)
open Shift (readTerm)
open Occur (bit paramNames)

/-! ## Buses with a checked provider inventory -/

/-- NpInst1 instantiates the loose variable at the stated depth. -/
def Inst1Reads (names : Names) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop :=
  ∀ {e v depth out : F}, ((165, [e, v, depth, out]), (1 : F)) ∈ events →
    readTerm names d traces out =
      (readTerm names d traces e).instantiate1 (readTerm names d traces v) depth.val

/-- NpLInst substitutes the stored level arguments by position. -/
def LInstReads (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {e us out : F}, ((174, [e, us, out]), (1 : F)) ∈ events →
    readExpr d traces out = substExpr (positionalLookup (d.readLevels us)) (readExpr d traces e)

/-- NpLpIn bounds the universe indices of the stored term. -/
def RangeReads (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {e lo hi : F}, ((190, [e, lo, hi]), (1 : F)) ∈ events →
    (readTerm indexNames d traces e).allLevelParamsDefined
      (paramNames indexNames lo.val hi.val) = true

/-- NpLBB bounds the loose bound variables. -/
def ClosedReads (names : Names) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop :=
  ∀ {e depth : F}, ((194, [e, depth]), (1 : F)) ∈ events →
    (readTerm names d traces e).looseBVarsBounded depth.val = true

/-- A unit record of the level-array store carries the length of the
decoded list. -/
def LengthReads (d : Decoders) (events : List Event) : Prop :=
  ∀ {id snoc prior entry len lpb : F},
    ((6, [id, snoc, prior, entry, len, lpb]), (1 : F)) ∈ events → (d.readLevels id).length = len.val

/-! ## Tables of the block -/

/-- A unit NpHdr read of the block `(block, first)` carries its number of
universes and its elimination bit. -/
def HeaderReads (events : List Event) (block first : F) (nu : Nat) (large : Bool) : Prop :=
  ∀ {q n nP l members nRecs nAux nSlots nCls nMinors nRulesTot nTbls recPrefix sort isProp
      recursive : F},
    ((222, [block, first, q, n, nP, l, members, nRecs, nAux, nSlots, nCls, nMinors, nRulesTot,
      nTbls, recPrefix, sort, isProp, recursive]), (1 : F)) ∈ events →
    n.val = nu ∧ l = bit large

/-- A unit NpStage read at stage `s`: with the family bit, the slot has a
type at the stage and is one of its inductive types; without it, the slot
is a typed axiom or opaque constant that no rule unfolds. -/
structure StageReads (d : Decoders) (events : List Event) (block first : F)
    (stage : Nat → Core.Families.Context) : Prop where
  family : ∀ {s slot : F}, ((246, [block, first, s, slot, 1]), (1 : F)) ∈ events →
    (∃ arity template provider,
      (stage s.val).1.constType (d.slot slot) arity template provider) ∧
    (stage s.val).2.isInd (d.slot slot) = true
  stuck : ∀ {s slot : F}, ((246, [block, first, s, slot, 0]), (1 : F)) ∈ events →
    (∃ arity template provider,
      (stage s.val).1.constType (d.slot slot) arity template provider) ∧
    ((stage s.val).1.kind (d.slot slot) = .axiomSlot ∨
      (stage s.val).1.kind (d.slot slot) = .opaqueSlot) ∧
    (stage s.val).1.eliminator (d.slot slot) = false ∧
    (stage s.val).1.natOpClass (d.slot slot) = 0

/-- Unit view reads. An entry published at view `lvl` resolves in every
view from `lvl` to the last, the fourth. Its type is the encoding of the
stored type at the entry's own universe names, of which there are `arity`.
A definition entry also stores the encoding of its body, whose universe
indices are below `arity`, and its universe names are distinct. -/
structure ViewReads (d : Decoders) (traces : List (Option Trace)) (events : List Event)
    (block first : F) (view : Nat → ConLeche.Env) : Prop where
  any : ∀ {lvl slot arity type : F},
    ((240, [block, first, lvl, slot, arity, type]), (1 : F)) ∈ events →
    ∀ v, lvl.val ≤ v → v ≤ 3 →
      ∃ ci, (view v).find? (indexNames.constant (d.slot slot)) = some ci ∧
        ci.toConstantVal.levelParams.length = arity.val ∧
        ci.toConstantVal.type = encode ci.toConstantVal.levelParams (readExpr d traces type)
  defn : ∀ {lvl slot arity type value : F},
    ((243, [block, first, lvl, slot, arity, type, value]), (1 : F)) ∈ events →
    ∀ v, lvl.val ≤ v → v ≤ 3 →
      ∃ cv hint, (view v).find? (indexNames.constant (d.slot slot)) =
          some (.defnInfo cv (encode cv.levelParams (readExpr d traces value)) hint) ∧
        cv.levelParams.length = arity.val ∧ cv.levelParams.Nodup ∧
        exprLpb (readExpr d traces value) ≤ arity.val

/-! ## Stage bundles

The bundle index `b` is 0 before the block, 1 with its formers, 2 and 3 with
its constructors, and 4 with its recursors. Bundles 3 and 4 use the
recursors' universe names. -/

/-- The stage and the view of a bundle. -/
def stageOf (b : Nat) : Nat := if b ≤ 2 then b else b - 1

/-- The `ps` code of a bundle. -/
def psOf (b : Nat) : F := if b ≤ 2 then 0 else 1

/-- The keyed buses carry the stage of a bundle as its index less its `ps`
code. -/
theorem stageOf_code (b : F) : (b - psOf b.val).val = stageOf b.val := by
  by_cases low : b.val ≤ 2
  · simp only [psOf, stageOf, low, ↓reduceIte, sub_zero]
  · simp only [psOf, stageOf, low, ↓reduceIte]
    rw [Fin.val_sub]
    have := b.isLt
    change (2013265921 - 1 + b.val) % 2013265921 = b.val - 1
    omega

/-! ## The table premises are satisfiable -/

/-- Without stored rows every identifier reads as the default term. -/
theorem readExpr_nil (d : Decoders) (id : F) : readExpr d [] id = .bvar 0 := by
  have noRow : ¬ ∃ a, Expressions.HasRow [] id a := by
    rintro ⟨a, arity, trace, j, fields, row, _⟩
    have := row.traceAt
    simp at this
  have absent : Expressions.rowAt [] id = none := by
    unfold Expressions.rowAt
    exact dite_eq_right noRow
  rw [readExpr, absent]

/-- A stage whose slot 5 is an inductive type and whose slot 6 is an axiom. -/
def witnessStage : Core.Families.Context :=
  ({ kind := fun c => if c = 6 then .axiomSlot else .other
     natOpClass := fun _ => 0
     eliminator := fun _ => false
     eagerReduce := fun _ => false
     constType := fun c arity template provider =>
       (c = 5 ∨ c = 6) ∧ arity = 1 ∧ template = .sort .zero ∧ provider = 0
     constValue := fun _ _ _ => False
     natAddress := fun _ => false
     natCtorAddress := fun _ => none
     boolCtorAddress := fun _ => none
     stringAddress := fun _ => none
     quotAddress := fun _ => none
     slotType := fun _ => .sort .zero
     slotPrivate := fun _ => false
     recData := fun _ _ _ _ => False },
   { Core.RecursorRows.emptyDeclarations with isInd := fun c => c == 5 })

/-- A view with a type entry for slot 5 and a definition for slot 8, each
with one universe name. -/
def witnessView : ConLeche.Env :=
  ⟨[.axiomInfo ⟨indexNames.constant 5, formals 1, encode (formals 1) (.bvar 0)⟩,
    .defnInfo ⟨indexNames.constant 8, formals 1, encode (formals 1) (.bvar 0)⟩
      (encode (formals 1) (.bvar 0)) (.regular 0)], []⟩

/-- The table premises hold together on real-shaped unit requests of one
block with one universe and large elimination: its header, a family read
and a stuck constant read at stage one, and a type entry and a definition
entry published at view one. Neither entry resolves in view zero. -/
theorem tables_satisfiable (d : Decoders) :
    ∃ (events : List Event) (stage : Nat → Core.Families.Context) (view : Nat → ConLeche.Env),
      ((222, [1, 2, 0, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1, 0, 0, 3, 0, 0]), (1 : F)) ∈ events ∧
      ((246, [1, 2, 1, 5, 1]), (1 : F)) ∈ events ∧ ((246, [1, 2, 1, 6, 0]), (1 : F)) ∈ events ∧
      ((240, [1, 2, 1, 5, 1, 7]), (1 : F)) ∈ events ∧
      ((243, [1, 2, 1, 8, 1, 7, 9]), (1 : F)) ∈ events ∧
      (view 0).find? (indexNames.constant 5) = none ∧
      (view 0).find? (indexNames.constant 8) = none ∧
      HeaderReads events 1 2 1 true ∧ Represents (repNames 1 true) 1 true ∧
      StageReads { d with slot := Fin.val } events 1 2 stage ∧
      ViewReads { d with slot := Fin.val } [] events 1 2 view := by
  refine ⟨[((222, [1, 2, 0, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1, 0, 0, 3, 0, 0]), 1),
      ((246, [1, 2, 1, 5, 1]), 1), ((246, [1, 2, 1, 6, 0]), 1), ((240, [1, 2, 1, 5, 1, 7]), 1),
      ((243, [1, 2, 1, 8, 1, 7, 9]), 1)],
    fun _ => witnessStage, fun v => if v = 0 then .empty else witnessView,
    by decide, by decide, by decide, by decide, by decide, rfl, rfl, ?_,
    represents_repNames 1 true, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro q n nP l members nRecs nAux nSlots nCls nMinors nRulesTot nTbls recPrefix sort isProp
      recursive sent
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at sent
    rcases sent with ⟨⟨_, _, _, _, rfl, _, rfl, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩ |
      ⟨⟨bus, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩
    · exact ⟨rfl, rfl⟩
    all_goals exact absurd bus (by decide)
  · intro s slot sent
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at sent
    rcases sent with ⟨⟨bus, _⟩, _⟩ | ⟨⟨_, _, _, rfl, rfl, _⟩, _⟩ | ⟨⟨_, _, _, _, _, bad, _⟩, _⟩ |
      ⟨⟨bus, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩
    · exact absurd bus (by decide)
    · exact ⟨⟨1, .sort .zero, 0, .inl rfl, rfl, rfl, rfl⟩, rfl⟩
    · exact absurd bad (by decide)
    all_goals exact absurd bus (by decide)
  · intro s slot sent
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at sent
    rcases sent with ⟨⟨bus, _⟩, _⟩ | ⟨⟨_, _, _, _, _, bad, _⟩, _⟩ | ⟨⟨_, _, _, rfl, rfl, _⟩, _⟩ |
      ⟨⟨bus, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩
    · exact absurd bus (by decide)
    · exact absurd bad (by decide)
    · exact ⟨⟨1, .sort .zero, 0, .inr rfl, rfl, rfl, rfl⟩, .inl rfl, rfl, rfl⟩
    all_goals exact absurd bus (by decide)
  · intro lvl slot arity type sent v low _
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at sent
    rcases sent with ⟨⟨bus, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩ |
      ⟨⟨_, _, _, rfl, rfl, rfl, rfl, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩
    iterate 3 exact absurd bus (by decide)
    · have positive : v ≠ 0 := fun zero => by
        rw [zero] at low
        exact absurd low (by decide)
      simp only [positive, ↓reduceIte]
      exact ⟨_, rfl, rfl, by rw [readExpr_nil]; rfl⟩
    · exact absurd bus (by decide)
  · intro lvl slot arity type value sent v low _
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at sent
    rcases sent with ⟨⟨bus, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩ |
      ⟨⟨_, _, _, rfl, rfl, rfl, rfl, rfl, _⟩, _⟩
    iterate 4 exact absurd bus (by decide)
    have positive : v ≠ 0 := fun zero => by
      rw [zero] at low
      exact absurd low (by decide)
    simp only [positive, ↓reduceIte]
    refine ⟨⟨indexNames.constant 8, formals 1, encode (formals 1) (.bvar 0)⟩, .regular 0, ?_, rfl,
      by decide, ?_⟩
    · rw [readExpr_nil]
      rfl
    · rw [readExpr_nil]
      exact Nat.zero_le _

end VLean.K.Nested.Normal
