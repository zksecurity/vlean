import Proof.K.Family.Constructor.Context
import Proof.K.Family.Recursive
import Proof.K.Family.Fields
import Proof.K.Family.Tele
import Proof.K.Family.Direct.Rules
import Proof.K.Judgment.Projection.LInst

/-! What one `family-ctor` row says, part by part: the formation of the
constructor's type, its opened telescope and result, the binder counts, the
minor premise and the right-hand side. The ranks of the premises [0] to [4]
are at most `ready`, so the judgments of the telescope and field checks are
used only up to that rank. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructor
open Swirl Core Core.Families Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active const_read tagTests)
open Judgment.Stuck (array_nil array_snoc)
open LevelNorm (on)
open Nested.Occur (splitAt)
open Family.Recursive (Keyed Describes ReadsTelescope fvar_read app_read gated_request)
open CoreSoundness.Locality (Kept)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {ΓF ΓR : Context} {b : Block} {m : Member}
  {annotations : Nat → Option Nat}

/-- The readings of the requests that a constructor row makes. -/
structure Support (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) : Prop where
  store : Store key params pvs heights traces events d
  routing : Judgment.Routing key params pvs traces events
  inst : Judgment.Projection.ReadsLInst d traces events
  helpers : Recursive.Helpers d traces events
  tele : Tele.Support key params pvs heights traces events d
  telescopes : Tele.checkTelescope key = true
  recursive : Recursive.checkInventory key = true
  fields : Fields.checkFields key = true

/-- The annotation map agrees with the committed addresses at the constants of
every domain, opened up to a rank, that is not a shared parameter's. -/
def Annotated (params : Array F) (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (annotations : Nat → Option Nat) (limit : Nat) : Prop :=
  ∀ {t block shared raw start xs ds z rank : F},
    ((76, [t, block, shared, raw, start, xs, ds, z, rank]), (1 : F)) ∈ events → rank.val ≤ limit →
    ∀ A ∈ (Arrays.readArray d traces ds).drop (Arrays.readArray d traces shared).length,
      Kept (Tele.Known params traces events d annotations) A

/-! ### Ranks -/

/-- A premise rank that the row compares with `ready`. -/
theorem le_ready (live : Active params events ctorRow r) {child low : Nat}
    (diff : splitAt 1 (c 317 +ₑ c child *ₑ k (-1)) low ∈ ctorRow.splits)
    (small : (cell r.cur child).val < 2 ^ 28) : (cell r.cur child).val ≤ (cell r.cur 317).val :=
  le28 small (live.bound diff live.live) (by simp only [splitAt, total]; grind)

/-- The constructor's type is a type: the premises [0] and [1]. -/
theorem formed_of_row (sup : Support key params pvs heights traces events d)
    (live : Active params events ctorRow r)
    (below : Point.Below key params pvs traces events (d.reading traces) ΓF
      ((cell r.cur 317).val + 1)) :
    HasSort ΓF (readExpr d traces (cell r.cur 169)) (d.readLevel (cell r.cur 417)) := by
  obtain ⟨small, checked⟩ := sup.routing.ranked (bus := 18) (pre := [cell r.cur 169, cell r.cur 2])
    (by decide) (live.request (message := [c 169, c 2, c 444]) (by decide))
  have sort := Fields.sort_read sup.store (live.expr (start := 415) (by decide))
    (live.column (rhs := k 2) (by decide))
  refine ⟨_, below.check
    (Nat.lt_succ_of_le (le_ready live (low := 468) (by decide) small)) checked, ?_⟩
  change Reduces ΓF (readExpr d traces (cell r.cur 2)) _
  rw [← sort]
  have test := live.test (value := c 2 +ₑ c 415 *ₑ k (-1)) (bit := 447) (inverse := 448) (by decide)
  have copy := live.poly (e := k 1 +ₑ c 447 *ₑ k (-1) -ₑ c 449) (by decide)
  simp only [total] at test copy
  by_cases same : cell r.cur 2 = cell r.cur 415
  · exact .inl (congrArg _ same)
  · have ne : cell r.cur 2 + cell r.cur 415 * -1 ≠ 0 := fun eq => same (by grind)
    have off : cell r.cur 447 = 0 := test.trans (ite_eq_right ne)
    have request := gated_request live (bus := 20) (message := [c 2, c 415, c 450]) (gate := c 449)
      (by decide)
      (by simp only [total]; rw [off] at copy; grind)
    obtain ⟨small, reduced⟩ := sup.routing.ranked (bus := 20)
      (pre := [cell r.cur 2, cell r.cur 415]) (by decide) request
    exact .inr (below.red
      (Nat.lt_succ_of_le (le_ready live (low := 470) (by decide) small)) reduced)

/-- Telescopes of rank at most `ready` open in the context of the formers. -/
theorem readsTelescope (sup : Support key params pvs heights traces events d) {ready : Nat}
    (below : Point.Below key params pvs traces events (d.reading traces) ΓF (ready + 1))
    (known : Annotated params traces events d annotations ready) :
    ReadsTelescope annotations ΓF d traces events (ready + 1) := by
  intro t block none xs ds out rank sent lt nil
  have opened := (Tele.telescope_of_request sup.tele sup.telescopes sent (below.mono lt.le)
    (known sent (Nat.lt_succ_iff.mp lt))).opens (by rw [nil]; exact Nat.zero_le _)
  rw [nil] at opened
  exact opened

/-! ### The telescope and its result -/

/-- The arguments of an applied constant are determined by the term. -/
theorem spine_args {s : Nat} {us : List Level} (xs : List VLean.Expr) {head : VLean.Expr}
    {args : List VLean.Expr} (spine : Spine (apps (.const s us) xs) head args) : args = xs := by
  induction xs using List.reverseRecOn generalizing head args with
  | nil => cases spine; rfl
  | append_singleton xs x ih =>
    rw [apps, List.foldl_append] at spine
    cases spine with
    | spine_head _ head => exact absurd rfl (head _ _)
    | spine_app _ _ _ _ function => rw [ih function]

theorem args_split {args ps block : List VLean.Expr} (h : IndArgs args ps block) :
    ∃ rest, args = ps ++ rest ∧ ∀ a ∈ rest, Occurs a block false := by
  induction h with
  | ind_args_base => exact ⟨[], (List.append_nil _).symm, by simp⟩
  | ind_args_snoc _ _ _ x _ absent ih =>
    obtain ⟨rest, rfl, clear⟩ := ih
    refine ⟨rest ++ [x], List.append_assoc .., fun a mem => ?_⟩
    rcases List.mem_append.mp mem with old | new
    · exact clear a old
    · exact List.mem_singleton.mp new ▸ absent

/-- The indices of a valid application: their number, and that the block does
not occur in them. -/
theorem indices_of_application {s i n : Nat} {us vs : List Level}
    {ps indices block : List VLean.Expr}
    (h : IndApp (apps (.const s us) (ps ++ indices)) block i vs ps n) :
    indices.length = n ∧ ∀ a ∈ indices, Occurs a block false := by
  cases h with
  | ind_app =>
    rename_i member spine arguments length
    rw [spine_args _ spine] at arguments length
    obtain ⟨rest, same, clear⟩ := args_split arguments
    rw [List.append_cancel_left same]
    refine ⟨?_, clear⟩
    rw [same, List.length_append] at length
    omega

/-- The declaration that the row publishes. -/
structure Declares (d : Decoders) (traces : List (Option Trace)) (r : Frame) (ctor : Constructor) :
    Prop where
  index : ctor.index = d.slot (cell r.cur 166)
  type : ctor.type = readExpr d traces (cell r.cur 169)
  numFields : ctor.numFields = (cell r.cur 117).val
  rhs : ctor.rhs = readExpr d traces (cell r.cur 368)

/-- The syntax that the row stores for its constructor. The field sorts and
the walked field types are not columns of the row. -/
noncomputable def layout (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (sorts : List Level) (walked : List VLean.Expr) : MutualConstructorLayout where
  shifted := readExpr d traces (cell r.cur 190)
  fields := Arrays.readArray d traces (cell r.cur 113)
  paramDomains := Arrays.readArray d traces (cell r.cur 272)
  domains := Arrays.readArray d traces (cell r.cur 103)
  resultIndices := Arrays.readArray d traces (cell r.cur 361)
  sorts
  erasable := decide (cell r.cur 110 = 1)
  hyps := Arrays.readArray d traces (cell r.cur 141)
  calls := Arrays.readArray d traces (cell r.cur 62)
  walked
  recursiveFields := Arrays.readArray d traces (cell r.cur 345)
  recursive := decide (cell r.cur 160 = 1)
  minorDepth := (cell r.cur 211).val
  minorType := readExpr d traces (cell r.cur 234)

/-- The row's array of the prefix ends below the bound that it stores. -/
theorem bound_read (store : Store key params pvs heights traces events d)
    (live : Active params events ctorRow r) {start : Nat}
    (mem : Judgment.Normal.record 1 5 start 7 ∈ ctorRow.reads) :
    arrayFvb (Arrays.readArray d traces (cell r.cur start)) = (cell r.cur (start+6)).val ∧
      (cell r.cur (start+6)).val < 2 ^ 28 := by
  have sent : ((5, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2),
      cell r.cur (start+3),
      cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6)]), (1 : F)) ∈ events :=
    live.record mem
  have attributes := (Arrays.expression_array store.batch store.expressions store.arrays
    store.agrees sent).2.2.1
  exact ⟨attributes.fvb_eq, attributes.fvb_lt⟩

/-- `family-ctor`, the telescope: the row opens the constructor's type at the
shared parameters and ends in the member at block-free indices. -/
theorem opening_of_row (sup : Support key params pvs heights traces events d)
    (live : Active params events ctorRow r)
    (keyed : Keyed d traces b (cell r.cur 31) (cell r.cur 338) (cell r.cur 409))
    (described : Describes d traces b m (cell r.cur 259) (cell r.cur 148) (cell r.cur 151)
      (cell r.cur 250) (cell r.cur 329) (cell r.cur 206) (cell r.cur 266))
    (below : Point.Below key params pvs traces events (d.reading traces) ΓF
      ((cell r.cur 317).val + 1))
    (known : Annotated params traces events d annotations (cell r.cur 317).val)
    {ctor : Constructor} (declares : Declares d traces r ctor) (sorts : List Level)
    (walked : List VLean.Expr) :
    MutualConstructorOpening annotations ΓF b m ctor (Arrays.readArray d traces (cell r.cur 279))
      (Arrays.readArray d traces (cell r.cur 286)) (layout d traces r sorts walked) := by
  have store := sup.store
  -- the opened telescope
  have request := live.request (bus := 76)
    (message := [c 190, c 31, c 279, k 1, k 0, c 127, c 120, c 352, c 453]) (by decide)
  have le := le_ready live (child := 453) (low := 474) (by decide)
    (Recursive.telescope_rank store.batch sup.recursive request)
  have opened := Tele.telescope_of_request sup.tele sup.telescopes request
    (below.mono (le.trans (Nat.le_succ _))) (known request le)
  have full := sup.helpers.concat (live.request (message := [c 279, c 113, c 127]) (by decide))
  have domains := sup.helpers.concat (live.request (message := [c 272, c 103, c 120]) (by decide))
  simp only [total] at opened full domains
  rw [full, domains] at opened
  have same : (Arrays.readArray d traces (cell r.cur 272)).length =
      (Arrays.readArray d traces (cell r.cur 279)).length := by
    rw [(live.arrayLength store (start := 272) (by decide)).1,
      (live.arrayLength store (start := 279) (by decide)).1]
    exact congrArg Fin.val (live.column (col := 276) (rhs := c 283) (by decide))
  -- its result
  have args := sup.helpers.concat (live.request (message := [c 279, c 361, c 134]) (by decide))
  have result := sup.helpers.apps (live.request (message := [c 151, c 134, c 352]) (by decide))
  have application := keyed.formers.application (sup.helpers.application
    (live.request (message := [c 352, c 31, c 148, c 409, c 279, c 266]) (by decide)))
  simp only [total] at args result application
  rw [args, described.former] at result
  change _ = apps _ _ at result
  rw [result, described.indices] at application
  obtain ⟨indexCount, clear⟩ := indices_of_application application
  -- the order of the locals
  have order := sup.helpers.order (live.request (message := [c 127, k 0]) (by decide))
  have fieldOrder := sup.helpers.order (live.request (message := [c 113, c 292]) (by decide))
  have shift := sup.inst (live.request (message := [c 169, c 409, c 190]) (by decide))
  simp only [total] at order fieldOrder shift
  rw [full] at order
  rw [keyed.levels] at shift
  have opens := opened.opens (by simp)
  rw [result] at opens
  exact {
    shift := declares.type ▸ shift
    telescope := opens
    paramCount := same
    fieldCount :=
      (live.arrayLength store (start := 113) (by decide)).1.trans declares.numFields.symm
    indexCount
    order
    fieldOrder := by
      rw [(bound_read store live (start := 286) (by decide)).1]
      exact fieldOrder
    independentParams := by
      intro a mem
      obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
      have inside := (List.getElem?_eq_some_iff.mp found).1
      exact keyed.formers.occurs (opened.independent i a (same ▸ inside)
        ((List.getElem?_append_left inside).trans found))
    independentIndices := clear }

/-! ### The minor premise and the right-hand side -/

/-- The row's bound for hypotheses is the larger of the two array bounds. -/
theorem minDepth_of_row (store : Store key params pvs heights traces events d)
    (live : Active params events ctorRow r) :
    (cell r.cur 292 + cell r.cur 462).val =
      max (arrayFvb (Arrays.readArray d traces (cell r.cur 113)))
        (arrayFvb (Arrays.readArray d traces (cell r.cur 286))) := by
  obtain ⟨fields, fieldBound⟩ := bound_read store live (start := 113) (by decide)
  obtain ⟨pre, preBound⟩ := bound_read store live (start := 286) (by decide)
  simp only [Nat.reduceAdd] at fields fieldBound pre preBound
  have bit := live.poly (e := c 461 *ₑ (k (-1) +ₑ c 461)) (by decide)
  have mul := live.poly (e := c 461 *ₑ (c 119 +ₑ c 292 *ₑ k (-1)) -ₑ c 462) (by decide)
  have diff := live.bound (s := splitAt 1 (c 119 *ₑ k (-1) +ₑ c 292 +ₑ c 462 *ₑ k 2) 463)
    (by decide) live.live
  simp only [splitAt, total] at bit mul diff
  rw [fields, pre]
  rcases (babyBear_mul_eq_zero _ _).mp bit with off | on
  · have zero : cell r.cur 462 = 0 := by rw [off] at mul; grind
    have le : (cell r.cur 119).val ≤ (cell r.cur 292).val :=
      le28 fieldBound diff (by rw [zero]; grind)
    rw [zero, Fin.add_zero, Nat.max_eq_right le]
  · have one : cell r.cur 461 = 1 := by grind
    have value : cell r.cur 462 = cell r.cur 119 - cell r.cur 292 := by rw [one] at mul; grind
    have le : (cell r.cur 292).val ≤ (cell r.cur 119).val :=
      le28 preBound diff (by rw [value]; grind)
    rw [show cell r.cur 292 + cell r.cur 462 = cell r.cur 119 by rw [value]; grind,
      Nat.max_eq_left le]

/-- The row's constructor applied to the parameters and the fields. -/
theorem applied_of_row (sup : Support key params pvs heights traces events d)
    (live : Active params events ctorRow r)
    (levels : d.readLevels (cell r.cur 409) = universes b.numUniverses b.large.toNat)
    {ctor : Constructor} (declares : Declares d traces r ctor) :
    readExpr d traces (cell r.cur 69) =
      apps (.const ctor.index (universes b.numUniverses b.large.toNat))
        (Arrays.readArray d traces (cell r.cur 279) ++
          Arrays.readArray d traces (cell r.cur 113)) := by
  have head := const_read sup.store (live.expr (start := 78) (by decide))
    (live.column (rhs := k 3) (by decide))
  have slot : cell r.cur 80 = cell r.cur 166 := live.column (rhs := c 166) (by decide)
  have us : cell r.cur 81 = cell r.cur 409 := live.column (rhs := c 409) (by decide)
  have full := sup.helpers.concat (live.request (message := [c 279, c 113, c 127]) (by decide))
  have applied := sup.helpers.apps (live.request (message := [c 78, c 127, c 69]) (by decide))
  simp only [Nat.reduceAdd, slot, us, levels] at head
  simp only [total] at full applied
  rw [applied, full, head, declares.index]
  rfl

theorem minor_read (store : Store key params pvs heights traces events d)
    (live : Active params events ctorRow r) (sorts : List Level) (walked : List VLean.Expr) :
    readExpr d traces (cell r.cur 209) = (layout d traces r sorts walked).minor := by
  have minor := fvar_read store (live.expr (start := 209) (by decide))
    (live.column (rhs := k 1) (by decide))
  have type : cell r.cur 212 = cell r.cur 234 := live.column (rhs := c 234) (by decide)
  simp only [Nat.reduceAdd, type] at minor
  exact minor

/-- The minor premise: its type closes the motive at the result over fields
and hypotheses, and the right-hand side closes the minor at fields and calls. -/
theorem minor_of_row (sup : Support key params pvs heights traces events d)
    (live : Active params events ctorRow r)
    (levels : d.readLevels (cell r.cur 409) = universes b.numUniverses b.large.toNat)
    {ctor : Constructor} (declares : Declares d traces r ctor) (sorts : List Level)
    (walked : List VLean.Expr) :
    let cl := layout d traces r sorts walked
    RecursiveMinor cl.fields (Arrays.readArray d traces (cell r.cur 286)) cl.resultIndices cl.hyps
      cl.calls (readExpr d traces (cell r.cur 250)) cl.minor
      (apps (.const ctor.index (universes b.numUniverses b.large.toNat))
        (Arrays.readArray d traces (cell r.cur 279) ++ cl.fields))
      cl.minorDepth cl.minorType ctor.rhs := by
  intro cl
  have store := sup.store
  -- the type of the minor
  have hyps := sup.helpers.order (live.request (message := [c 141, c 292 +ₑ c 462]) (by decide))
  have motive := sup.helpers.apps (live.request (message := [c 250, c 361, c 11]) (by decide))
  have body := app_read store (live.expr (start := 225) (by decide))
    (live.column (rhs := k 4) (by decide))
  have fn : cell r.cur 227 = cell r.cur 11 := live.column (rhs := c 11) (by decide)
  have arg : cell r.cur 228 = cell r.cur 69 := live.column (rhs := c 69) (by decide)
  have binders := sup.helpers.concat (live.request (message := [c 113, c 141, c 218]) (by decide))
  have closed := sup.helpers.closePi (live.request (message := [c 225, c 218, c 234]) (by decide))
  simp only [total] at hyps motive binders closed
  simp only [Nat.reduceAdd, fn, arg] at body
  rw [minDepth_of_row store live] at hyps
  rw [body, motive, applied_of_row sup live levels declares, binders] at closed
  -- the right-hand side
  have rhsBinders := sup.helpers.concat
    (live.request (message := [c 286, c 113, c 377]) (by decide))
  have atFields := sup.helpers.apps (live.request (message := [c 209, c 113, c 384]) (by decide))
  have atCalls := sup.helpers.apps (live.request (message := [c 384, c 62, c 393]) (by decide))
  have rhs := sup.helpers.closeLam (live.request (message := [c 393, c 377, c 368]) (by decide))
  simp only [total] at rhsBinders atFields atCalls rhs
  rw [atCalls, atFields, rhsBinders, minor_read store live sorts walked, ← declares.rhs] at rhs
  exact ⟨rfl, hyps, closed, rhs⟩

/-- The equation check of the row's rule, below the row's own rank. -/
theorem equation_of_row (sup : Support key params pvs heights traces events d)
    (ops : Direct.Operations d traces events) (equations : Direct.checkEquations key = true)
    (live : Active params events ctorRow r)
    (levels : d.readLevels (cell r.cur 409) = universes b.numUniverses b.large.toNat)
    (recursor : readExpr d traces (cell r.cur 329) = recursorHead b m)
    (staged : Point.Below key params pvs traces events (d.reading traces) ΓR (cell r.cur 424).val)
    {ctor : Constructor} (declares : Declares d traces r ctor) :
    IndexedEquation ΓR (b.numUniverses+b.large.toNat) (Arrays.readArray d traces (cell r.cur 286))
      (Arrays.readArray d traces (cell r.cur 113)) (Arrays.readArray d traces (cell r.cur 361))
      (recursorHead b m)
      (apps (.const ctor.index (universes b.numUniverses b.large.toNat))
        (Arrays.readArray d traces (cell r.cur 279) ++ Arrays.readArray d traces (cell r.cur 113)))
      ctor.rhs := by
  obtain ⟨slot, us, shifted, tail, reduct, actual, expected, head, shift, tailed, inst, left, right,
    converts⟩ := (Direct.checked_of_request sup.store equations ops sup.routing staged (le_refl _)
      (live.request (message := [c 329, c 286, c 361, c 69, c 377, c 368, c 424])
        (by decide))).check
  have binders := sup.helpers.concat (live.request (message := [c 286, c 113, c 377]) (by decide))
  simp only [total] at binders head shift tailed inst left
  rw [recursor] at head left
  obtain ⟨-, rfl⟩ := VLean.Expr.const.inj head
  rw [applied_of_row sup live levels declares] at left
  rw [binders] at tailed inst
  rw [← declares.rhs] at shift
  exact ⟨shifted, tail, reduct, actual, expected, shift, tailed, inst, left, right, converts⟩

end VLean.K.Family.Constructor
