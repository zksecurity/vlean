import Proof.K.Judgment.Projection.Receive
import Proof.K.Judgment.CheckLet
import Proof.K.Arrays.Levels

/-! Readings of a checked helper row: expression and array records, ranked
judgment premises, and the sort test of `Rule::projection_sort`. A helper
row has no conclusion on a judgment bus, so its own rank bound is the split
of its rank column and not a routed provider. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {reqs : List Requirement} {r : Frame}

/-- A bounded difference of two bounded values is their natural difference. -/
theorem sub28 {left right diff : F} (leftBound : left.val < 2 ^ 28)
    (diffBound : diff.val < 2 ^ 28) (eq : diff = right - left) :
    left.val ≤ right.val ∧ diff.val = right.val - left.val := by
  have sum : left + diff = right := by grind
  have val := congrArg Fin.val sum
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : left.val + diff.val < 2013265921)] at val
  omega

/-- The successor of a bounded value does not wrap around. -/
theorem succ28 {x : F} (bound : x.val < 2 ^ 28) : (1 + x).val = x.val + 1 := by
  have one : (1 : F).val = 1 := rfl
  rw [Fin.val_add, one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The sum of two bounded values does not wrap around. -/
theorem add28 {x y : F} (left : x.val < 2 ^ 28) (right : y.val < 2 ^ 28) :
    (x + y).val = x.val + y.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]

/-- The difference of the columns `high` and `low`, as the exporter writes it. -/
def fieldIndex (high low : Nat) : Swirl.Expr := c high +ₑ c low *ₑ litE (-1)

/-- The induction hypothesis at a smaller rank. -/
theorem weaken {rd : Point.Reading} {n m : Nat}
    (ih : Point.Below key params pvs traces events rd Γ n) (le : m ≤ n) :
    Point.Below key params pvs traces events rd Γ m :=
  ⟨fun lt => ih.check (lt.trans_le le), fun lt => ih.infer (lt.trans_le le),
    fun lt => ih.red (lt.trans_le le), fun lt => ih.defeq (lt.trans_le le)⟩

/-- The requirements of `Rule::projection_sort`: the inferred type of `e`,
its optional reduction to a sort and the zero flag of the sort's level. -/
def sortReqs (e ty sort l indicator gate parent inferRank redRank : Nat) (proof : Bool) :
    List Requirement :=
  [.request 19 [e, ty, inferRank] (c 0), Rule.smaller parent inferRank,
   .request 20 [ty, sort, redRank] (c gate),
   Rule.record sort, equalWhen 0 (sort+1) (litE 2), equalWhen 0 (sort+2) (c l),
   .request 4 (List.range' l 7) (c 0), equalWhen 0 (l+5) (litE (if proof then 1 else 0))] ++
  Rule.optional ty sort indicator gate parent redRank

/-- A snoc array record with its prefix and last entry. -/
def snocReqs (start prior entry : Nat) : List Requirement :=
  [.request 5 (List.range' start 7) (c 0), equalWhen 0 (start+1) (litE 1),
   equalWhen 0 (start+2) (c prior), equalWhen 0 (start+3) (c entry)]

/-- An array record of length one with its entry. -/
def singleReqs (start entry : Nat) : List Requirement :=
  [.request 5 (List.range' start 7) (c 0), equalWhen 0 (start+1) (litE 1),
   equalWhen 0 (start+3) (c entry), equalWhen 0 (start+4) (litE 1)]

/-- A Pi record with its domain and body. -/
def piReqs (start domain body : Nat) : List Requirement :=
  [Rule.record start, equalWhen 0 (start+1) (litE 6), equalWhen 0 (start+2) (c domain),
   equalWhen 0 (start+3) (c body)]

/-- A projection record with its structure, index expression and target. -/
def projReqs (start slot : Nat) (index : Swirl.Expr) (target : Nat) : List Requirement :=
  [Rule.record start, equalWhen 0 (start+1) (litE 8), equalWhen 0 (start+2) (c slot),
   equalWhen 0 (start+3) index, equalWhen 0 (start+4) (c target)]

section Row
variable (h : Checked events reqs r)
include h

theorem exprAt {i : Nat} (mem : Rule.record i ∈ reqs) : Application.ExprRequest events r i :=
  h.requestAt (gate := c 0) (bus := 3) (cols := List.range' i 9) mem h.live

theorem colAt {i : Nat} {v : Swirl.Expr} (mem : equalWhen 0 i v ∈ reqs) :
    cell r.cur i = total #[] r v :=
  h.equalAt mem h.live

theorem arrayAt {start : Nat}
    (mem : Requirement.request 5 (List.range' start 7) (c 0) ∈ reqs) :
    ((5, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2), cell r.cur (start+3),
      cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6)]), (1 : F)) ∈ events :=
  h.requestAt mem h.live

/-- Length and bound of the expression array whose record starts at `start`. -/
theorem lengthAt (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : Requirement.request 5 (List.range' start 7) (c 0) ∈ reqs) :
    (Arrays.readArray d traces (cell r.cur start)).length = (cell r.cur (start+4)).val ∧
    (cell r.cur (start+4)).val < 2 ^ 28 := by
  have array := Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    (arrayAt h mem)
  exact ⟨array.1, array.2.1⟩

theorem nilAt (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : Requirement.request 5 (List.range' start 7) (c 0) ∈ reqs)
    (tag : equalWhen 0 (start+1) (litE 0) ∈ reqs) :
    Arrays.readArray d traces (cell r.cur start) = [] := by
  have off : cell r.cur (start+1) = 0 := colAt h (v := litE 0) tag
  have view := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    (arrayAt h mem)).2.2.2
  rcases view with ⟨_, empty⟩ | ⟨on, _⟩
  · exact empty
  · exact False.elim ((by decide : (0 : F) ≠ 1) (off.symm.trans on))

theorem snocAt (store : Store key params pvs heights traces events d) {start prior entry : Nat}
    (mem : ∀ req ∈ snocReqs start prior entry, req ∈ reqs) :
    Arrays.readArray d traces (cell r.cur start) =
      Arrays.readArray d traces (cell r.cur prior) ++ [readExpr d traces (cell r.cur entry)] := by
  have on : cell r.cur (start+1) = 1 := colAt h (v := litE 1) (mem _ (by simp [snocReqs]))
  have before : cell r.cur (start+2) = cell r.cur prior :=
    colAt h (v := c prior) (mem _ (by simp [snocReqs]))
  have last : cell r.cur (start+3) = cell r.cur entry :=
    colAt h (v := c entry) (mem _ (by simp [snocReqs]))
  have view := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    (arrayAt h (start := start) (mem _ (by simp [snocReqs])))).2.2.2
  rcases view with ⟨off, _⟩ | ⟨_, _, step⟩
  · exact False.elim ((by decide : (1 : F) ≠ 0) (on.symm.trans off))
  · rw [step, before, last]

theorem singleAt (store : Store key params pvs heights traces events d) {start entry : Nat}
    (mem : ∀ req ∈ singleReqs start entry, req ∈ reqs) :
    Arrays.readArray d traces (cell r.cur start) = [readExpr d traces (cell r.cur entry)] := by
  have on : cell r.cur (start+1) = 1 := colAt h (v := litE 1) (mem _ (by simp [singleReqs]))
  have last : cell r.cur (start+3) = cell r.cur entry :=
    colAt h (v := c entry) (mem _ (by simp [singleReqs]))
  have one : cell r.cur (start+4) = 1 := colAt h (v := litE 1) (mem _ (by simp [singleReqs]))
  have array := Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    (arrayAt h (start := start) (mem _ (by simp [singleReqs])))
  have length := array.1
  rw [one] at length
  rcases array.2.2.2 with ⟨off, _⟩ | ⟨_, _, step⟩
  · exact False.elim ((by decide : (1 : F) ≠ 0) (on.symm.trans off))
  · rw [step, last] at length ⊢
    have empty : Arrays.readArray d traces (cell r.cur (start+2)) = [] := by
      apply List.length_eq_zero_iff.mp
      rw [List.length_append, List.length_singleton] at length
      change _ + 1 = 1 at length
      omega
    rw [empty, List.nil_append]

theorem piAt (store : Store key params pvs heights traces events d) {start domain body : Nat}
    (mem : ∀ req ∈ piReqs start domain body, req ∈ reqs) :
    readExpr d traces (cell r.cur start) =
      .pi (readExpr d traces (cell r.cur domain)) (readExpr d traces (cell r.cur body)) := by
  have shape := store.pi (exprAt h (i := start) (mem _ (by simp [piReqs]))).fields
    (colAt h (i := start+1) (v := litE 6) (mem _ (by simp [piReqs])))
  have left : cell r.cur (start+2) = cell r.cur domain :=
    colAt h (v := c domain) (mem _ (by simp [piReqs]))
  have right : cell r.cur (start+3) = cell r.cur body :=
    colAt h (v := c body) (mem _ (by simp [piReqs]))
  rw [left, right] at shape
  exact shape

/-- A Pi record whose domain is given and whose body is its own column. -/
theorem piDomainAt (store : Store key params pvs heights traces events d) {start domain : Nat}
    (record : Rule.record start ∈ reqs) (tag : equalWhen 0 (start+1) (litE 6) ∈ reqs)
    (first : equalWhen 0 (start+2) (c domain) ∈ reqs) :
    readExpr d traces (cell r.cur start) =
      .pi (readExpr d traces (cell r.cur domain)) (readExpr d traces (cell r.cur (start+3))) := by
  have shape := store.pi (exprAt h (i := start) record).fields
    (colAt h (i := start+1) (v := litE 6) tag)
  have left : cell r.cur (start+2) = cell r.cur domain := colAt h (v := c domain) first
  rw [left] at shape
  exact shape

theorem projAt (store : Store key params pvs heights traces events d)
    {start slot target : Nat} {index : Swirl.Expr}
    (mem : ∀ req ∈ projReqs start slot index target, req ∈ reqs) :
    readExpr d traces (cell r.cur start) = .proj (d.slot (cell r.cur slot))
      (total #[] r index).val (readExpr d traces (cell r.cur target)) := by
  have sent := (exprAt h (i := start) (mem _ (by simp [projReqs]))).fields
  obtain ⟨row, eq, ht, hx, hy, hz⟩ :=
    store.batch.unit_constructor store.expressions store.agrees sent
  have tag : cell r.cur (start+1) = 8 := colAt h (v := litE 8) (mem _ (by simp [projReqs]))
  have first : cell r.cur (start+2) = cell r.cur slot :=
    colAt h (v := c slot) (mem _ (by simp [projReqs]))
  have second : cell r.cur (start+3) = total #[] r index :=
    colAt h (v := index) (mem _ (by simp [projReqs]))
  have third : cell r.cur (start+4) = cell r.cur target :=
    colAt h (v := c target) (mem _ (by simp [projReqs]))
  simpa [construct, ht, hx, hy, hz, tag, first, second, third] using eq

/-- A requested rank lies strictly below the row's rank once it is bounded. -/
theorem childLt {parent child : Nat} (own : (cell r.cur parent).val < 2 ^ 28)
    (bound : (cell r.cur child).val < 2 ^ 28) (mem : Rule.smaller parent child ∈ reqs) :
    (cell r.cur child).val < (cell r.cur parent).val := by
  have diff := h.splitAt (gate := c 0) (value := Rule.gap parent child)
    (lo := child+1) (hi := child+2) mem h.live
  exact (Range.lt28 bound own diff (by simp only [Rule.gap, total]; grind)).1

/-- If the identifiers of an optional premise differ, its request is active
and its rank lies below the row's rank once it is bounded. -/
theorem optionalAt {x y indicator gate parent child : Nat}
    (mem : ∀ req ∈ Rule.optional x y indicator gate parent child, req ∈ reqs)
    (own : (cell r.cur parent).val < 2 ^ 28) (different : cell r.cur x ≠ cell r.cur y) :
    cell r.cur gate = 1 ∧ ((cell r.cur child).val < 2 ^ 28 →
      (cell r.cur child).val < (cell r.cur parent).val) := by
  have product := h.gatedZero (gate := c 0)
    (poly := .mul (.add (c x) (.mul (c y) (litE (-1)))) (c indicator))
    (mem _ (by simp [Rule.optional])) h.live
  simp only [total] at product
  have z := (babyBear_mul_eq_zero _ _ |>.mp product).resolve_left (by grind)
  have eq := h.zeroAt
    (poly := .sub (.mul (c 0) (.add (litE 1) (.mul (c indicator) (litE (-1))))) (c gate))
    (mem _ (by simp [Rule.optional]))
  simp only [total, h.live, z] at eq
  have on : cell r.cur gate = 1 := by grind
  refine ⟨on, fun bound => ?_⟩
  have diff := h.splitAt (gate := c gate) (value := Rule.gap parent child)
    (lo := child+1) (hi := child+2) (mem _ (by simp [Rule.optional])) on
  exact (Range.lt28 bound own diff (by simp only [Rule.gap, total]; grind)).1

theorem inferAt (routing : Routing key params pvs traces events) {parent : Nat}
    (own : (cell r.cur parent).val < 2 ^ 28)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur parent).val)
    {left right child : Nat} (req : .request 19 [left, right, child] (c 0) ∈ reqs)
    (diff : Rule.smaller parent child ∈ reqs) :
    Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur left)) (readExpr d traces (cell r.cur right)) := by
  have sent := h.requestAt req h.live
  obtain ⟨bound, p⟩ := routing.ranked (bus := 19) (pre := [cell r.cur left, cell r.cur right])
    (by decide) sent
  exact ih.infer (childLt h own bound diff) p

/-- A sort record with the level at column `l`. -/
theorem sortAt (store : Store key params pvs heights traces events d) {sort l : Nat}
    (record : Rule.record sort ∈ reqs) (tag : equalWhen 0 (sort+1) (litE 2) ∈ reqs)
    (level : equalWhen 0 (sort+2) (c l) ∈ reqs) :
    readExpr d traces (cell r.cur sort) = .sort (d.readLevel (cell r.cur l)) := by
  obtain ⟨row, eq, ht, hx, _⟩ := store.read_ctor (exprAt h (i := sort) record).fields
  have isSort : cell r.cur (sort+1) = 2 := colAt h (v := litE 2) tag
  have first : cell r.cur (sort+2) = cell r.cur l := colAt h (v := c l) level
  simpa [construct, ht, hx, isSort, first] using eq

/-- The zero flag in the level record at column `l` decides whether the
level read there is zero. -/
theorem zeroFlagAt (store : Store key params pvs heights traces events d)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    {l : Nat} {proof : Bool} (record : Requirement.request 4 (List.range' l 7) (c 0) ∈ reqs)
    (flag : equalWhen 0 (l+5) (litE (if proof then 1 else 0)) ∈ reqs) :
    (d.readLevel (cell r.cur l)).isZero = proof := by
  have sent : ((4, [cell r.cur l, cell r.cur (l+1), cell r.cur (l+2), cell r.cur (l+3),
      cell r.cur (l+4), cell r.cur (l+5), cell r.cur (l+6)]), (1 : F)) ∈ events :=
    h.requestAt (gate := c 0) (bus := 4) (cols := List.range' l 7) record h.live
  obtain ⟨_, balance, ext⟩ := store.batch.balance
  obtain ⟨row, _, fields, denotes⟩ := (Arrays.levels store.batch levels).lookup
    store.batch.decoded store.batch.stores store.batch.evaluation balance ext sent
  simp only [List.cons.injEq, and_true] at fields
  have stored : cell r.cur (l+5) = if proof then 1 else 0 :=
    colAt h (v := litE (if proof then 1 else 0)) flag
  have zero := denotes.isZero
  rw [← fields.2.2.2.2.1, stored] at zero
  rw [reader]
  cases proof <;> cases value : (Levels.read traces (cell r.cur l)).isZero <;>
    simp [value] at zero ⊢

/-- The sort test on the term at column `e`. Its type is inferred below the
row's rank. The type is a sort or reduces to one below that rank, and the
level record of that sort carries the tested zero flag. -/
theorem sortFlag (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    {e ty sort l indicator gate parent inferRank redRank : Nat} {proof : Bool}
    (mem : ∀ req ∈ sortReqs e ty sort l indicator gate parent inferRank redRank proof,
      req ∈ reqs)
    (own : (cell r.cur parent).val < 2 ^ 28)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur parent).val) :
    ProjectionRows.SortFlag (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur e))
      proof := by
  have typed := inferAt h routing own ih (left := e) (right := ty) (child := inferRank)
    (mem _ (by simp [sortReqs])) (mem _ (by simp [sortReqs]))
  have shape : readExpr d traces (cell r.cur sort) = .sort (d.readLevel (cell r.cur l)) :=
    sortAt h store (mem _ (by simp [sortReqs])) (mem _ (by simp [sortReqs]))
      (mem _ (by simp [sortReqs]))
  have toSort : readExpr d traces (cell r.cur ty) = .sort (d.readLevel (cell r.cur l)) ∨
      Red Γ.1 Γ.2 (readExpr d traces (cell r.cur ty)) (.sort (d.readLevel (cell r.cur l))) := by
    rw [← shape]
    by_cases same : cell r.cur ty = cell r.cur sort
    · exact .inl (congrArg (readExpr d traces) same)
    have opt := optionalAt h (x := ty) (y := sort) (indicator := indicator) (gate := gate)
      (child := redRank) (fun req m => mem req (by simp [sortReqs, m])) own same
    have sent := h.requestAt (gate := c gate) (cols := [ty, sort, redRank]) (bus := 20)
      (mem _ (by simp [sortReqs])) opt.1
    obtain ⟨bound, p⟩ := routing.ranked (bus := 20) (pre := [cell r.cur ty, cell r.cur sort])
      (by decide) sent
    exact .inr (ih.red (opt.2 bound) p)
  have flag : (d.readLevel (cell r.cur l)).isZero = proof :=
    zeroFlagAt h store levels reader (mem _ (by simp [sortReqs])) (mem _ (by simp [sortReqs]))
  exact ⟨_, _, typed, toSort, flag⟩

end Row

end VLean.K.Judgment.Projection
