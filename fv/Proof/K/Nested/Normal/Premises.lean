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

end VLean.K.Nested.Normal
