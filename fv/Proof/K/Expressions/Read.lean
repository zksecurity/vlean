import Proof.K.Expressions.Rows
import Spec.Rules.NatLiteral

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores

/-- External stores used by expression constructors. For a literal, the
arguments are the expression index, the stored digit count and the eight
limbs of its commitment. The literal store supplies a canonical payload
with that count. These functions are also used for rows without a literal
hash opening, where the AIR supplies no authenticated digits. -/
structure Decoders where
  readLevel : F → Level
  readLevels : F → List Level
  slot : F → Nat
  readNat : F → (count : F) → EndToEnd.Digest →
    {n : Core.Primitive.Literal // n.digits.length = count.val}
  readString : F → (count : F) → EndToEnd.Digest →
    {s : String // s.toList.length = count.val}

/-- Only the bound fields of the level and level-array stores are needed
here. The level record is recovered using store balance and uniqueness;
the array bound is supplied on the actual unit records of bus 6. -/
structure Decoders.Agrees (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop where
  level : ∀ (trace : Trace) (j : Nat) (id kind x y lpb zero positive : F),
    ReadAt traces .level trace j id [kind, x, y, lpb, zero, positive] →
      Core.lpb (d.readLevel id) = lpb.val
  levels : ∀ (id snoc prior entry len lpb : F),
    ((6, [id, snoc, prior, entry, len, lpb]), (1 : F)) ∈ events →
      ((d.readLevels id).foldr (fun u b => max (Core.lpb u) b) 0) = lpb.val

def construct (d : Decoders) (read : F → VLean.Expr) (id : F) (a : Array F) : VLean.Expr :=
  let x := cell a 10
  let y := cell a 11
  let z := cell a 12
  match (cell a 9).val with
  | 0 => .bvar x.val
  | 1 => .fvar x.val (read y)
  | 2 => .sort (d.readLevel x)
  | 3 => .const (d.slot x) (d.readLevels y)
  | 4 => .app (read x) (read y)
  | 5 => .lam (read x) (read y)
  | 6 => .pi (read x) (read y)
  | 7 => .letE (read x) (read y) (read z)
  | 8 => .proj (d.slot x) y.val (read z)
  | 9 => (d.readNat id x (Vector.ofFn fun i => cell a (102 + i.val))).val.expr
  | 10 => .strLit (d.readString id x (Vector.ofFn fun i => cell a (102 + i.val))).val
  | _ => .bvar 0

def HasRow (traces : List (Option Trace)) (id : F) (a : Array F) : Prop :=
  ∃ (arity : Fin 4) (trace : Trace) (j : Nat) (fields : List F),
    ReadAt traces (.expr arity) trace j id fields ∧ a = (frameAt trace #[] j).cur

noncomputable def rowAt (traces : List (Option Trace)) (id : F) : Option (Array F) := by
  classical
  exact if h : ∃ a, HasRow traces id a then some (Classical.choose h) else none

theorem Batch.rowAt_eq {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arity : Fin 4} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events)
    (found : ReadAt traces (.expr arity) trace j id fields) :
    rowAt traces id = some (frameAt trace #[] j).cur := by
  have existsRow : ∃ a, HasRow traces id a := ⟨_, arity, trace, j, fields, found, rfl⟩
  rw [rowAt, dite_eq_left existsRow]
  obtain ⟨arity', trace', j', _, choice, eq⟩ := Classical.choose_spec existsRow
  obtain ⟨_, rfl, rfl, _⟩ := found.unique batch.stores batch.evaluation batch.bounds (show (Store.expr arity).bus = (Store.expr arity').bus from rfl) choice
  exact congrArg some eq

/-- Decode only along edges to smaller natural indices. Unallocated
identifiers have an arbitrary default, which no validated child uses. -/
noncomputable def readExpr (d : Decoders) (traces : List (Option Trace)) (id : F) : VLean.Expr :=
  match rowAt traces id with
  | none => .bvar 0
  | some a => construct d
      (fun child => if child.val < id.val then readExpr d traces child else .bvar 0) id a
termination_by id.val

theorem Batch.read_at {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arity : Fin 4} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (d : Decoders)
    (found : ReadAt traces (.expr arity) trace j id fields) :
    readExpr d traces id =
      construct d (fun child => if child.val < id.val then readExpr d traces child else .bvar 0)
        id (frameAt trace #[] j).cur := by
  rw [readExpr, batch.rowAt_eq found]

/-- Every checked sort row reads as a sort of the decoded level at its first
payload column. This constructor result needs only the supplied level map. -/
theorem Batch.read_sort {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arity : Fin 4} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (d : Decoders)
    (found : ReadAt traces (.expr arity) trace j id fields)
    (kind : cell (frameAt trace #[] j).cur 9 = 2) :
    readExpr d traces id = .sort (d.readLevel (cell (frameAt trace #[] j).cur 10)) := by
  rw [batch.read_at d found]
  simp [construct, kind]

end VLean.K.Expressions

#print axioms VLean.K.Expressions.Batch.read_sort
