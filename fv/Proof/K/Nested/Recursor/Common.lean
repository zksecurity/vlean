import Proof.K.Nested.Recursor.Maps
import Proof.K.Nested.Tele

/-! The common inputs of the `recursor` interpretations, and the facts that
several rows derive in the same way from their entries. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)
open Typing (levelNames Request)

/-- The inputs shared by the rules at one certificate key: the stores of a
batch, the layout checks, and the entries of the header and generator
families. -/
structure Setting (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) (b first : F) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  store : Store key params pvs heights traces events d
  checked : checkInventory key = true
  helpers : HelperChecks key
  levels : Occur.LevelRangeReads d traces events
  block : View.BlockTables events d traces b first p w
  entries : EntryReads events d traces b first p w
  generator : GeneratorReads events d traces b first p w
  shaped : GeneratorShape p w

/-- A raw recursor term in the level representation. -/
noncomputable abbrev stored (p : PublicBlock) (e : VLean.Expr) : ConLeche.Expr :=
  term (levelNames p.original.large) id e

/-- An encoded term with declared universe names has one reading. -/
theorem stored_eq {p : PublicBlock} {e : VLean.Expr}
    (defined : (encode (recursorFormals p.original) e).allLevelParamsDefined
      (recursorFormals p.original) = true) :
    stored p e = encode (recursorFormals p.original) e := by
  refine Typing.term_recursorFormals _
    ((Typing.bounded_of_defined (Typing.recursorFormals_named _) defined).trans ?_)
  cases large : p.original.large <;> simp [recursorFormals, large, Typing.formals_length]

/-- The encoded record of the recursor at index `r`. -/
def recordAt (p : PublicBlock) (r : Nat) (rc : RecursorRecord) : ConLeche.RecShape :=
  { cvR := encodeConstant (recursorFormals p.original) rc.constant, rP := p.recPrefix
    mI := p.recPrefix + rc.numIndices, tgt := min r p.original.members.length
    rules := rc.rules.map fun row =>
      { ctor := indexNames.constant row.ctor, nfields := row.numFields, fire := .plain,
        rhs := encode (recursorFormals p.original) row.rhs }
    isK := false }

theorem shape_recs (p : PublicBlock) (s : ConLeche.Level) (r : Nat) :
    (shape p s).recs[r]? = p.recursors[r]?.map (recordAt p r) := by
  simp only [shape, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases p.recursors[r]? <;> simp [recordAt]

theorem shape_k (p : PublicBlock) (s : ConLeche.Level) :
    (shape p s).k = p.original.members.length := by
  simp [ConLeche.BlockShape.k, shape]

theorem getD_of_some {α : Type} {xs : List α} {i : Nat} {x y : α} (hit : xs[i]? = some x) :
    xs.getD i y = x := by
  rw [List.getD_eq_getElem?_getD, hit]
  rfl

theorem val_add_small {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) :
    (x + y).val = x.val + y.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]

theorem val_add_three {x y z : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) (hz : z.val < 2 ^ 28) :
    (x + y + z).val = x.val + y.val + z.val := by
  rw [Fin.val_add, val_add_small hx hy, Nat.mod_eq_of_lt (by omega)]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}

/-- What the three attribute requests on one term establish. -/
structure ClosedTerm (p : PublicBlock) (e : VLean.Expr) : Prop where
  bound : (stored p e).looseBVarsBounded 0 = true
  noFvar : (stored p e).hasFvar = false
  defined : (stored p e).allLevelParamsDefined (recursorFormals p.original) = true

theorem ClosedTerm.encoded {e : VLean.Expr} (closed : ClosedTerm p e) :
    stored p e = encode (recursorFormals p.original) e :=
  Typing.term_recursorFormals _ (small_of_defined closed.defined)

theorem Setting.closed (set : Setting key params pvs heights traces events d b first p w)
    {e nu large : F} (smallLarge : large.val < 2 ^ 28) (small : nu.val < 2 ^ 28)
    (universes : p.original.numUniverses = nu.val) (isLarge : p.original.large.toNat = large.val)
    (bound : Request events 194 [e, 0]) (noFvar : Request events 195 [e])
    (range : Request events 190 [e, 0, large + nu]) : ClosedTerm p (readExpr d traces e) where
  bound := Occur.npLBB_of_request set.store set.helpers.bound _ bound
  noFvar := Occur.npNoFv_of_request set.store set.helpers.noFvar _ noFvar
  defined := by
    have here := Occur.npLpIn_of_request set.store set.helpers.levels set.helpers.levelConcat
      set.helpers.levelIn set.helpers.levelsIn set.helpers.levelRange set.levels
      (levelNames p.original.large) range
    rwa [val_add_small smallLarge small, ← universes, ← isLarge, Nat.add_comm, show (0 : F).val = 0 from rfl,
      paramNames_recursor] at here

/-- The is-zero gadget of a row: the tested value is not zero. -/
theorem nonzero_of_live {params : Array F} {m : LevelNorm.Member} {r : Frame} (live : Active params events m r)
    {value : Swirl.Expr} {bit : Nat} (mem : ∀ z ∈ nonzero m.selector value bit, z ∈ m.zeros) :
    total params r value ≠ 0 := by
  intro zero
  have test := live.test (value := value) (bit := bit) (inverse := bit + 1)
    fun z hz => mem z (List.mem_append_left _ hz)
  have off := live.poly (e := .cur bit) (mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  rw [ite_eq_left zero] at test
  exact (by decide : (1 : F) ≠ 0) (test.symm.trans off)

/-- A record of kind 2 reads as a sort. -/
theorem sort_at (store : Store key params pvs heights traces events d) {m : LevelNorm.Member}
    {r : Frame} (live : Active params events m r) (names : Names) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (kind : LevelNorm.eq m.selector (start + 1) (.lit 2) ∈ m.zeros) :
    ∃ u, readTerm names d traces (cell r.cur start) = .sort u := by
  obtain ⟨_, decoded, tag, _⟩ := Apps.expr_at store live record
  simp [readTerm, decoded, construct, tag, live.column kind, total, term]

end VLean.K.Nested.Recursor
