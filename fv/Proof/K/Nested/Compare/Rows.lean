import Proof.K.Nested.Compare.Inventory
import Proof.K.Nested.Compare.LevelNames
import Proof.K.Nested.ArrayOps
import Proof.K.Nested.Tele.Rows
import Proof.K.LevelNorm.Routing
import Spec.Rules.Families.NestedPublicStreamComparison

/-! The setting of the comparison proofs: the meaning of a certificate
bundle, the unit lookups that other families answer, and the fields that a
selected row reads from the checked stores. -/

set_option autoImplicit false
namespace VLean.K.Nested.Compare
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural array)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- What one certificate key `K` and one bundle index `b` select
(`docs/nested-public/contract.md` §0). `levelParam` names the parameters of
the certificate's common level representation. -/
structure Bundle where
  source : Core.Environment
  stage : Core.Families.Context
  params : List ConLeche.Name
  view : ConLeche.Env
  levelParam : Nat → ConLeche.Name
  distinct : Function.Injective levelParam

def Bundle.names (B : Bundle) : Names := { indexNames with levelParam := B.levelParam }

/-- The parameter-list code of bundle `b`: 0 up to 2, 1 from 3. -/
def psCode (b : F) : F := if b.val ≤ 2 then 0 else 1

/-- The stage and view index of bundle `b`. -/
def stageCode (b : F) : F := b - psCode b

abbrev UnitRequest (events : List Event) (bus : Nat) (args : List F) : Prop :=
  ((bus, args), (1 : F)) ∈ events

/-- The unit lookups of the comparison rules on the buses of the `view` and
`infer` families, at one key and bundle: `NpViewDefn`, `NpRigid`, `NpHR` and
`NpNonProof` with result 1. None of these families reads a comparison. A view
entry exposes its raw type and value (contract §0, "View representation"),
each read at the declaration's own parameters, which bound the raw value. -/
structure Reads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first b : F) (B : Bundle) : Prop where
  viewDefn : ∀ {lvl slot arity ty value},
    UnitRequest events 243 [block, first, lvl, slot, arity, ty, value] → lvl.val ≤ (stageCode b).val →
    ∃ (cv : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint),
      B.view.find? (indexNames.constant (d.slot slot)) =
        some (.defnInfo cv (encode cv.levelParams (readExpr d traces value)) hint) ∧
      cv.levelParams.length = arity.val ∧
      cv.type = encode cv.levelParams (readExpr d traces ty) ∧
      Core.exprLpb (readExpr d traces value) ≤ arity.val
  rigid : ∀ {e}, UnitRequest events 258 [block, first, stageCode b, psCode b, e] →
    EncodedRigid B.stage B.params (readTerm B.names d traces e)
  headReduction : ∀ {h e e'}, UnitRequest events 255 [h, e, e'] →
    HeadReduction (readTerm B.names d traces e) (readTerm B.names d traces e')
  nonProof : ∀ {e}, UnitRequest events 261 [block, first, b, e, 1] →
    nonProofHead B.view (readTerm B.names d traces e) = true

/-- The inventories of the shared helper providers. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  levels : LevelChecks key
  get : Arrays.checkGet key = true
  concat : Judgment.Stuck.checkConcat key = true
  list : Shift.checkList key = true
  take : ArrayOps.checkTake key = true
  reverse : ArrayOps.checkReverse key = true

/-- The checked stores and helpers, with the two level readers of the decoder
fixed to the level and level-array stores. -/
structure Setting (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) : Prop where
  store : Store key params pvs heights traces events d
  checks : HelperChecks key
  readLevel : d.readLevel = Levels.read traces
  readLevels : d.readLevels = Arrays.readLevels traces

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {m : Member} {r : Frame}

local notation "v" => cell r.cur

theorem instList (set : Setting key params pvs heights traces events d) (names : Names)
    {e xs out : F} (sent : UnitRequest events 166 [e, xs, 0, out]) :
    readTerm names d traces out =
      (readTerm names d traces e).instantiateList (readTerms names d traces xs) :=
  ArrayOps.npInstL_of_request set.store set.checks.list set.checks.get set.checks.take
    set.checks.reverse set.checks.concat names sent

/-! ### Naturals -/

theorem below_at (live : Active params events m r) {parent child lo : Nat}
    (p : natural m.selector parent ∈ m.splits) (q : natural m.selector child ∈ m.splits)
    (split : below m.selector parent child lo ∈ m.splits) : (v child).val < (v parent).val :=
  live.child_lt p split (live.natBound q)

/-- The range check of `n - 1` makes `n` positive, and gives its predecessor. -/
theorem pred_at (live : Active params events m r) {n lo : Nat}
    (split : positive m.selector n lo ∈ m.splits) :
    (v n).val = (-1 + v n).val + 1 := by
  have bound := live.bound split live.live
  simp only [positive, total] at bound
  rw [← valAddOne bound]
  congr 1
  grind

theorem limited_at (live : Active params events m r) {n lo : Nat}
    (small : natural m.selector n ∈ m.splits) (split : limited m.selector n lo ∈ m.splits) :
    (v n).val ≤ comparisonLimit := by
  have bound := live.bound split live.live
  simp only [limited, total] at bound
  exact le28 (right := 4096) (live.natBound small) bound (by grind)

theorem bundle_at (live : Active params events m r) {b ps low high lo : Nat}
    (zeros : ∀ z ∈ bundleZeros m.selector ps low high, z ∈ m.zeros)
    (splits : ∀ s ∈ bundleSplits m.selector b low high lo, s ∈ m.splits) :
    v ps = psCode (v b) ∧ total params r (stage b ps) = stageCode (v b) ∧ (v b).val ≤ 4 := by
  have bit := live.poly (e := .mul (c ps) (.add (k (-1)) (c ps))) (zeros _ (by simp [bundleZeros]))
  have lowEq := live.poly (e := .sub (.add (k 1) (.mul (c ps) (k (-1)))) (c low))
    (zeros _ (by simp [bundleZeros]))
  have highEq := live.poly (e := .sub (c ps) (c high)) (zeros _ (by simp [bundleZeros]))
  simp only [total] at bit lowEq highEq
  have small := live.natBound (col := b) (splits _ (by simp [bundleSplits]))
  suffices v ps = psCode (v b) ∧ (v b).val ≤ 4 by
    refine ⟨this.1, ?_, this.2⟩
    simp only [stage, total, stageCode, ← this.1]
    grind
  rcases (babyBear_mul_eq_zero _ _).mp bit with off | yes
  · have active : v low = 1 := by grind
    have split := live.bound
      (s := ⟨.mul (c m.selector) (c low), .add (k 2) (.mul (c b) (k (-1))), lo, lo+1⟩)
      (splits _ (by simp [bundleSplits])) (by simp [total, live.live, active])
    have le := le28 (right := 2) small split (by simp only [total]; grind)
    change (v b).val ≤ 2 at le
    exact ⟨by simp [psCode, le, off], by omega⟩
  · have on : v ps = 1 := by grind
    have active : v high = 1 := by grind
    have lower := live.bound
      (s := ⟨.mul (c m.selector) (c high), .add (k (-3)) (c b), lo+2, lo+3⟩)
      (splits _ (by simp [bundleSplits])) (by simp [total, live.live, active])
    have upper := live.bound
      (s := ⟨.mul (c m.selector) (c high), .add (k 4) (.mul (c b) (k (-1))), lo+4, lo+5⟩)
      (splits _ (by simp [bundleSplits])) (by simp [total, live.live, active])
    have ge := le28 (left := 3) (right := v b) (by decide) lower (by simp only [total]; grind)
    have le := le28 (right := 4) small upper (by simp only [total]; grind)
    change 3 ≤ (v b).val at ge
    exact ⟨by simp [psCode, show ¬ (v b).val ≤ 2 by omega, on], le⟩

theorem early_at (live : Active params events m r) {b ps lvl lo : Nat}
    (stageEq : total params r (stage b ps) = stageCode (v b))
    (small : natural m.selector lvl ∈ m.splits)
    (split : early m.selector b ps lvl lo ∈ m.splits ∨
      earlyAlias m.selector b ps lvl lo ∈ m.splits) :
    (v lvl).val ≤ (stageCode (v b)).val := by
  rw [← stageEq]
  rcases split with split | split
  · exact le28 (live.natBound small) (live.bound split live.live) (by simp only [stage, early, total]; grind)
  · exact le28 (live.natBound small) (live.bound split live.live) (by simp only [stage, earlyAlias, total]; grind)

/-! ### Terms, as raw expressions -/

theorem binary_at (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start x y : Nat} {tag : F}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (zeros : ∀ z ∈ binary m.selector start tag x y, z ∈ m.zeros) :
    ∃ row, readExpr d traces (v start) = construct d (readExpr d traces) (v start) row ∧
      cell row 9 = tag ∧ cell row 10 = v x ∧ cell row 11 = v y := by
  obtain ⟨row, decoded, ht, hx, hy, _⟩ := Apps.expr_at set.store live record
  refine ⟨row, decoded, ht.trans ?_, hx.trans ?_, hy.trans ?_⟩
  · simpa only [total] using live.column (rhs := k tag) (zeros _ (by simp [binary]))
  · simpa only [total] using live.column (rhs := c x) (zeros _ (by simp [binary]))
  · simpa only [total] using live.column (rhs := c y) (zeros _ (by simp [binary]))

theorem app_at (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start x y : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (zeros : ∀ z ∈ binary m.selector start 4 x y, z ∈ m.zeros) :
    readExpr d traces (v start) = .app (readExpr d traces (v x)) (readExpr d traces (v y)) := by
  obtain ⟨row, decoded, ht, hx, hy⟩ := binary_at set live record zeros
  simp [decoded, construct, ht, hx, hy]

theorem lam_at (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start x y : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (zeros : ∀ z ∈ binary m.selector start 5 x y, z ∈ m.zeros) :
    readExpr d traces (v start) = .lam (readExpr d traces (v x)) (readExpr d traces (v y)) := by
  obtain ⟨row, decoded, ht, hx, hy⟩ := binary_at set live record zeros
  simp [decoded, construct, ht, hx, hy]

theorem pi_at (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start x y : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (zeros : ∀ z ∈ binary m.selector start 6 x y, z ∈ m.zeros) :
    readExpr d traces (v start) = .pi (readExpr d traces (v x)) (readExpr d traces (v y)) := by
  obtain ⟨row, decoded, ht, hx, hy⟩ := binary_at set live record zeros
  simp [decoded, construct, ht, hx, hy]

theorem const_at (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start x y : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (zeros : ∀ z ∈ binary m.selector start 3 x y, z ∈ m.zeros) :
    readExpr d traces (v start) = .const (d.slot (v x)) (Arrays.readLevels traces (v y)) := by
  obtain ⟨row, decoded, ht, hx, hy⟩ := binary_at set live record zeros
  simp [decoded, construct, ht, hx, hy, set.readLevels]

theorem sort_at (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start x : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (zeros : ∀ z ∈ unary m.selector start 2 (c x), z ∈ m.zeros) :
    readExpr d traces (v start) = .sort (Levels.read traces (v x)) := by
  obtain ⟨row, decoded, ht, hx, _⟩ := Apps.expr_at set.store live record
  have tag := live.column (col := start+1) (rhs := k 2) (zeros _ (by simp [unary]))
  have child := live.column (col := start+2) (rhs := c x) (zeros _ (by simp [unary]))
  simp only [total] at tag child
  simp [decoded, construct, ht, hx, tag, child, set.readLevel]

theorem bvar_at (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : on m.selector (c (start+1)) ∈ m.zeros)
    (index : eq m.selector (start+2) (k 1) ∈ m.zeros) :
    readExpr d traces (v start) = .bvar 1 := by
  obtain ⟨row, decoded, ht, hx, _⟩ := Apps.expr_at set.store live record
  have zero := live.poly tag
  have one := live.column index
  simp only [total] at zero one
  simp [decoded, construct, ht, hx, zero, one]

/-! ### Level arrays -/

theorem levels_nil (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat} (record : array m.selector start ∈ m.reads)
    (tag : on m.selector (c (start+1)) ∈ m.zeros) : Arrays.readLevels traces (v start) = [] := by
  have view : Arrays.View .level traces (v start) (v (start+1)) (v (start+2)) (v (start+3))
      (v (start+4)) :=
    Arrays.view set.store.batch set.store.arrays (tail := [v (start+5)]) (live.request record)
  have zero := live.poly tag
  simp only [total] at zero
  rcases view.cases with ⟨_, nil⟩ | ⟨one, _⟩
  · simp [Arrays.readLevels, nil]
  · rw [zero] at one
    exact absurd one (by decide)

theorem levels_single (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start nil head : Nat}
    (record : array m.selector start ∈ m.reads) (nilRecord : array m.selector nil ∈ m.reads)
    (nilTag : on m.selector (c (nil+1)) ∈ m.zeros)
    (zeros : ∀ z ∈ binary m.selector start 1 nil head, z ∈ m.zeros) :
    Arrays.readLevels traces (v start) = [Levels.read traces (v head)] := by
  have view : Arrays.View .level traces (v start) (v (start+1)) (v (start+2)) (v (start+3))
      (v (start+4)) :=
    Arrays.view set.store.batch set.store.arrays (tail := [v (start+5)]) (live.request record)
  have tag := live.column (col := start+1) (rhs := k 1) (zeros _ (by simp [binary]))
  have prior := live.column (col := start+2) (rhs := c nil) (zeros _ (by simp [binary]))
  have entry := live.column (col := start+3) (rhs := c head) (zeros _ (by simp [binary]))
  simp only [total] at tag prior entry
  have empty := levels_nil set live nilRecord nilTag
  rw [Arrays.readLevels, List.map_eq_nil_iff] at empty
  rcases view.cases with ⟨zero, _⟩ | ⟨_, _, step⟩
  · rw [tag] at zero
    exact absurd zero (by decide)
  · simp [Arrays.readLevels, step, prior, entry, empty]

/-- The level record of parameter 0. -/
theorem param_at (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (record : LevelNorm.level m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 1) ∈ m.zeros)
    (index : on m.selector (c (start+2)) ∈ m.zeros) :
    Levels.read traces (v start) = .param 0 := by
  have sent := live.request record
  simp only [List.map_map, Function.comp_def, total] at sent
  have shape := LevelNorm.shape_of_record set.store.batch set.checks.levels.air (a := r.cur)
    (start := start) sent
  have one := live.column tag
  have zero := live.poly index
  simp only [total] at one zero
  rw [shape.param_of_tag one, zero]
  rfl

/-! ### The opened domain -/

/-- `.fvar depth (t.instantiateList fvs) :: fvs`: the field `fvs_prime` of the
four telescope rules (`open_cons` in the Rust). -/
theorem opened_at (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {nil single fv depth opened fvs out : Nat}
    (nilRead : Apps.arrayRecord m.selector nil ∈ m.reads)
    (singleRead : Apps.arrayRecord m.selector single ∈ m.reads)
    (fvRead : Apps.exprRecord m.selector fv ∈ m.reads)
    (listed : ∀ z ∈ singleton m.selector nil single fv, z ∈ m.zeros)
    (variable' : ∀ z ∈ binary m.selector fv 1 depth opened, z ∈ m.zeros)
    (join : need m.selector 60 [c single, c fvs, c out] ∈ m.reads) :
    readTerms names d traces (v out) =
      .fvar (v depth).val (readTerm names d traces (v opened)) :: readTerms names d traces (v fvs) := by
  have cons := Tele.cons_terms_at names set.store
    (Judgment.Stuck.readsConcat set.store set.checks.concat) live
    (nil := nil) (single := single) (head := fv) nilRead
    (listed _ (by simp [singleton])) singleRead (listed _ (by simp [singleton, binary]))
    (listed _ (by simp [singleton, binary])) (listed _ (by simp [singleton, binary])) join
  obtain ⟨row, decoded, ht, hx, hy⟩ := binary_at set live fvRead variable'
  rw [cons]
  simp [readTerm, decoded, construct, ht, hx, hy, term]

/-! ### Terminal guards -/

theorem notBoth_at (live : Active params events m r) {tag : F} {x y lo : Nat}
    (zeros : ∀ z ∈ notBoth m.selector tag x y lo, z ∈ m.zeros) : v x ≠ tag ∨ v y ≠ tag := by
  have tx := live.tag (col := x) (bit := lo) (inverse := lo+1) (tag := tag)
    fun e mem => zeros e (by simp only [notBoth, List.mem_append]; exact .inl (.inl mem))
  have ty := live.tag (col := y) (bit := lo+2) (inverse := lo+3) (tag := tag)
    fun e mem => zeros e (by simp only [notBoth, List.mem_append]; exact .inl (.inr mem))
  have product := live.poly (e := .sub (.mul (c lo) (c (lo+2))) (c (lo+4)))
    (zeros _ (by simp [notBoth]))
  have clear := live.poly (e := c (lo+4)) (zeros _ (by simp [notBoth]))
  simp only [total] at product clear
  by_contra both
  simp only [not_or, not_not] at both
  rw [tx.1 both.1, ty.1 both.2, clear] at product
  exact (by decide : (1 : F) * 1 - 0 ≠ 0) product

/-- A record whose kind is not `∀` does not denote a `∀`. -/
theorem not_forall (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads) (kind : v (start+1) ≠ 6)
    (a b : ConLeche.Expr) : readTerm names d traces (v start) ≠ .forallE a b := by
  obtain ⟨row, decoded, ht, _⟩ := Apps.expr_at set.store live record
  rw [readTerm, decoded, construct]
  split <;> simp [term, Core.Primitive.Literal.expr]
  next tag => exact absurd (ht.symm.trans (Fin.ext tag)) kind

theorem not_lam (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads) (kind : v (start+1) ≠ 5)
    (a b : ConLeche.Expr) : readTerm names d traces (v start) ≠ .lam a b := by
  obtain ⟨row, decoded, ht, _⟩ := Apps.expr_at set.store live record
  rw [readTerm, decoded, construct]
  split <;> simp [term, Core.Primitive.Literal.expr]
  next tag => exact absurd (ht.symm.trans (Fin.ext tag)) kind

/-! ### Syntax without universe parameters -/

private theorem level_closed {n n' : Names} {u : Level} (closed : Core.lpb u = 0) :
    level n u = level n' u := by
  induction u <;> simp_all [Core.lpb, level]

private theorem levels_closed {n n' : Names} {us : List Level}
    (closed : us.foldr (fun u b => max (Core.lpb u) b) 0 = 0) :
    us.map (level n) = us.map (level n') := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldr_cons, Nat.max_eq_zero_iff] at closed
    simp [level_closed (n' := n') closed.1, ih closed.2]

/-- A term without universe parameters reads the same under every naming of
them. -/
theorem term_closed {n n' : Names} (constant : n.constant = n'.constant) {e : VLean.Expr}
    (closed : Core.exprLpb e = 0) : term n id e = term n' id e := by
  induction e <;>
    simp_all [Core.exprLpb, term, level_closed (n' := n'), levels_closed (n' := n')]

end VLean.K.Nested.Compare
