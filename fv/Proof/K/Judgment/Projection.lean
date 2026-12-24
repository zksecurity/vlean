import Proof.K.Judgment.Projection.Result
import Proof.K.Judgment.Projection.Guard
import Proof.K.Judgment.Projection.Concat

/-! The projection cases of the simultaneous K judgment induction, AIR 153
on the Check bus and AIR 154 on the Infer bus. Both rows build the same
`ProjectionRows.TypeRow`, with the judgment on the projected term in the
grade of the conclusion. That judgment and the optional reduction of its
type come from the induction hypothesis at strictly smaller ranks.

The projection result with its cursor, the projection guard with its field
prefix and Pi tail, and array concatenation are derived from their provider
rows. The declaration tables and the plain universe substitution are read
through `Lookups`, at the ranks of the row's own requests. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store ReadsInst)
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit

/-- The inventory consumed by the two projection cases: the typing rows,
and the rows of the result, cursor, guard, field prefix, Pi tail and
concatenation helpers. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkTyping key && checkResult key && checkGuard key && checkConcat key

#guard Generated.candidateCircuit.any checkInventory

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {air bus : Nat}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

/-- The typing row of `Rule::projection_type`, given the judgment on the
projected term in the grade of the conclusion. -/
private theorem typeRow (h : Rule.Active (layout air bus) params events r)
    (inventory : checkTyping key = true) (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ)
    (lookups : Lookups key params pvs traces events d Γ)
    (concat : ReadsConcat d traces events)
    (results : ReadsProjResult key params pvs traces events d Γ)
    (guards : ReadsProjectionGuard key params pvs traces events d Γ)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 174).val)
    {typing : VLean.Expr → VLean.Expr → Prop}
    (major : typing (readExpr d traces (cell r.cur 165)) (readExpr d traces (cell r.cur 1))) :
    ProjectionRows.TypeRow Γ.1 Γ.2.toDeclarations typing (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2)
      (d.slot (cell r.cur 26)) (cell r.cur 93).val (readExpr d traces (cell r.cur 165))
      (readExpr d traces (cell r.cur 10)) := by
  -- The three arrays and the universe arguments.
  have paramCount : (Arrays.readArray d traces (cell r.cur 130)).length = (cell r.cur 134).val :=
    arrayLength h store (start := 130) (by simp [layout, Rule.Layout.reqs])
  have indexCount : (Arrays.readArray d traces (cell r.cur 96)).length = (cell r.cur 100).val :=
    arrayLength h store (start := 96) (by simp [layout, Rule.Layout.reqs])
  have fieldCount : (Arrays.readArray d traces (cell r.cur 77)).length = (cell r.cur 81).val :=
    arrayLength h store (start := 77) (by simp [layout, Rule.Layout.reqs])
  have noIndices : cell r.cur 100 = 0 :=
    h.col (v := litE 0) (by simp [layout, Rule.Layout.reqs])
  have previous : cell r.cur 81 = cell r.cur 93 :=
    h.col (v := c 93) (by simp [layout, Rule.Layout.reqs])
  have indicesNil : Arrays.readArray d traces (cell r.cur 96) = [] :=
    List.length_eq_zero_iff.mp (by rw [indexCount, noIndices]; rfl)
  have levelCount := levelCount h store arrays
  -- The family instance is the inductive applied to parameters and indices.
  have spine := Spine.readsSpine store (spines inventory)
    (request h (cols := [68, 84, 149]) (by simp [layout, Rule.Layout.reqs]))
  have typeArgs : Arrays.readArray d traces (cell r.cur 149) =
      Arrays.readArray d traces (cell r.cur 130) ++ Arrays.readArray d traces (cell r.cur 96) :=
    concat (request h (cols := [130, 96, 149]) (by simp [layout, Rule.Layout.reqs]))
  have args : Arrays.readArray d traces (cell r.cur 19) =
      Arrays.readArray d traces (cell r.cur 130) ++ Arrays.readArray d traces (cell r.cur 77) :=
    concat (request h (cols := [130, 77, 19]) (by simp [layout, Rule.Layout.reqs]))
  rw [head h store, typeArgs] at spine
  -- The type of the inductive at the universe arity of the instance.
  have familyReq : ((24, [cell r.cur 26, cell r.cur 156, cell r.cur 29, cell r.cur 181]),
      (1 : F)) ∈ events :=
    request h (cols := [26, 156, 29, 181]) (by simp [layout, Rule.Layout.reqs])
  obtain ⟨familyBound, familyProvider⟩ :=
    Constants.declaration_rank store.batch (declarationRanks inventory) familyReq
  have familySlot : ((7, cell r.cur 26 :: cell r.cur 27 :: cell r.cur 28 :: cell r.cur 29 ::
      L.cols r.cur 30 20), (1 : F)) ∈ events :=
    request h (cols := List.range' 26 24) (by simp [layout, Rule.Layout.reqs])
  obtain ⟨_, _, familyRow⟩ := slotRow store.batch familySlot
  have familyType := declarations familyReq familyRow familyProvider
    (below h familyBound (by simp [layout, Rule.Layout.reqs]) ih)
  have sameCount : cell r.cur 28 = cell r.cur 156 :=
    h.col (v := c 156) (by simp [layout, Rule.Layout.reqs])
  have universes : Γ.2.universeCount (d.slot (cell r.cur 26)) = (cell r.cur 156).val := by
    rw [← sameCount]
    exact lookups.universes familySlot
  -- The type of the constructor. Its provider reads the constructor's slot
  -- record, so the type column of the row's own slot read is the same.
  have ctorReq : ((24, [cell r.cur 103, cell r.cur 156, cell r.cur 50, cell r.cur 202]),
      (1 : F)) ∈ events :=
    request h (cols := [103, 156, 50, 202]) (by simp [layout, Rule.Layout.reqs])
  obtain ⟨ctorBound, ctorProvider⟩ :=
    Constants.declaration_rank store.batch (declarationRanks inventory) ctorReq
  have ctorSlot : ((7, cell r.cur 103 :: cell r.cur 104 :: cell r.cur 105 :: cell r.cur 106 ::
      L.cols r.cur 107 20), (1 : F)) ∈ events :=
    request h (cols := List.range' 103 24) (by simp [layout, Rule.Layout.reqs])
  obtain ⟨_, _, ctorRow⟩ := slotRow store.batch ctorSlot
  have ctorType := declarations ctorReq ctorRow ctorProvider
    (below h ctorBound (by simp [layout, Rule.Layout.reqs]) ih)
  have ctorTy : cell r.cur 50 = cell r.cur 106 := by
    obtain ⟨kind, value, hasValue, ax, finalRank, tail, record, _⟩ :=
      Slot.type_of_provider store.batch (slotTypes inventory) ctorProvider
    have shape := slot_unique store.batch record ctorSlot
    simp only [List.cons.injEq] at shape
    exact shape.2.2.1
  have sameRank : cell r.cur 199 = cell r.cur 202 :=
    h.col (v := c 202) (by simp [layout, Rule.Layout.reqs])
  -- The declaration tables.
  have dataReq : ((85, [cell r.cur 103, cell r.cur 134, cell r.cur 127, cell r.cur 199]),
      (1 : F)) ∈ events :=
    request h (cols := [103, 134, 127, 199]) (by simp [layout, Rule.Layout.reqs])
  obtain ⟨dataBound, dataProvider⟩ :=
    ranked_request store.batch (ranked inventory (by decide)) (by decide)
      (pre := [cell r.cur 103, cell r.cur 134, cell r.cur 127]) dataReq
  have ctorData := lookups.ctorData dataReq dataProvider
    (below h dataBound (by simp [layout, Rule.Layout.reqs]) ih)
  have indReq : ((84, [cell r.cur 26, cell r.cur 134, cell r.cur 100, 1, cell r.cur 137,
      cell r.cur 196]), (1 : F)) ∈ events := by
    simpa only [emit, total, List.map_cons, List.map_nil, h.checked.live] using
      h.extra ⟨84, [c 26, c 134, c 100, litE 1, c 137, c 196], c 0, 1⟩ (by simp [layout])
  obtain ⟨indBound, indProvider⟩ :=
    ranked_request store.batch (ranked inventory (by decide)) (by decide)
      (pre := [cell r.cur 26, cell r.cur 134, cell r.cur 100, 1, cell r.cur 137]) indReq
  have indData := lookups.indData indReq indProvider
    (below h indBound (by simp [layout, Rule.Layout.reqs]) ih)
  have parent : ((86, [cell r.cur 103, cell r.cur 26, 0]), (1 : F)) ∈ events := by
    simpa only [emit, total, List.map_cons, List.map_nil, h.checked.live] using
      h.extra ⟨86, [c 103, c 26, litE 0], c 0, 1⟩ (by simp [layout])
  have ctorOf := lookups.ctorOf parent
  have shifted := levelInst
    (request h (cols := [50, 159, 140]) (by simp [layout, Rule.Layout.reqs]))
  -- The optional reduction of the type of the projected term.
  have toFamily : readExpr d traces (cell r.cur 1) = readExpr d traces (cell r.cur 68) ∨
      Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 1)) (readExpr d traces (cell r.cur 68)) := by
    by_cases same : cell r.cur 1 = cell r.cur 68
    · exact .inl (congrArg (readExpr d traces) same)
    have opt := h.optional (x := 1) (y := 68) (indicator := 190) (gate := 192) (child := 193)
      (by intro req mem; simp only [layout] at mem; simp [Rule.Layout.reqs, layout, mem]) same
    have sent := h.checked.requestAt (gate := c 192) (cols := [1, 68, 193]) (bus := 20)
      (by simp [layout, Rule.Layout.reqs]) opt.1
    obtain ⟨bound, p⟩ := routing.ranked (bus := 20) (pre := [cell r.cur 1, cell r.cur 68])
      (by decide) sent
    exact .inr (ih.red (opt.2 _ rfl bound) p)
  -- The selected field type and the guard on the inductive's sort.
  have resultReq : ((88, [cell r.cur 26, cell r.cur 165, cell r.cur 68, cell r.cur 140,
      cell r.cur 19, cell r.cur 134, cell r.cur 10, cell r.cur 205]), (1 : F)) ∈ events :=
    request h (cols := [26, 165, 68, 140, 19, 134, 10, 205]) (by simp [layout, Rule.Layout.reqs])
  obtain ⟨resultBound, _⟩ :=
    ranked_request store.batch (ranked inventory (by decide)) (by decide)
      (pre := [cell r.cur 26, cell r.cur 165, cell r.cur 68, cell r.cur 140, cell r.cur 19,
        cell r.cur 134, cell r.cur 10]) resultReq
  have result := results resultReq
    (below h resultBound (by simp [layout, Rule.Layout.reqs]) ih)
  have guardReq : ((158, [cell r.cur 26, cell r.cur 103, cell r.cur 159, cell r.cur 134,
      cell r.cur 93, cell r.cur 184]), (1 : F)) ∈ events :=
    request h (cols := [26, 103, 159, 134, 93, 184]) (by simp [layout, Rule.Layout.reqs])
  obtain ⟨guardBound, _⟩ :=
    ranked_request store.batch (ranked inventory (by decide)) (by decide)
      (pre := [cell r.cur 26, cell r.cur 103, cell r.cur 159, cell r.cur 134, cell r.cur 93])
      guardReq
  have guard := guards guardReq familySlot ctorSlot
    (below h guardBound (by simp [layout, Rule.Layout.reqs]) ih)
  have condition : projectionTypeCondition Γ.1 (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2)
      (d.slot (cell r.cur 26)) (cell r.cur 93).val (readExpr d traces (cell r.cur 50))
      (d.readLevels (cell r.cur 159)) (Arrays.readArray d traces (cell r.cur 130))
      (Arrays.readArray d traces (cell r.cur 96)) := by
    have family : Γ.1.constType (d.slot (cell r.cur 26)) (d.readLevels (cell r.cur 159)).length
        (readExpr d traces (cell r.cur 29)) (cell r.cur 181).val := by
      rw [levelCount]
      exact familyType
    refine ⟨indicesNil, readExpr d traces (cell r.cur 29), (cell r.cur 181).val, ?_⟩
    rcases guard with ⟨count, u, tail, positive⟩ | fields
    · exact ⟨count, u, family, .inl ⟨tail, positive⟩⟩
    · refine ⟨0, .zero, family, .inr ?_⟩
      rw [paramCount, ctorTy]
      exact fields
  refine ⟨readExpr d traces (cell r.cur 1), readExpr d traces (cell r.cur 68),
    readExpr d traces (cell r.cur 50), readExpr d traces (cell r.cur 140),
    d.slot (cell r.cur 103), (cell r.cur 127).val, (cell r.cur 199).val, (cell r.cur 137).val,
    d.readLevels (cell r.cur 159), Arrays.readArray d traces (cell r.cur 130),
    Arrays.readArray d traces (cell r.cur 96), Arrays.readArray d traces (cell r.cur 77),
    levelCount.trans universes.symm, fieldBound h, ctorOf, spine,
    fieldCount.trans (congrArg Fin.val previous), shifted, major, toFamily, ?_, ?_, ?_, ?_,
    condition⟩
  · rw [paramCount, indexCount]
    exact indData
  · rw [paramCount]
    exact ctorData
  · rw [levelCount, sameRank]
    exact ctorType
  · rw [paramCount, ← args]
    exact result

/-- The helper relations of the typing row, derived from their providers. -/
private theorem helpers (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (lookups : Lookups key params pvs traces events d Γ) :
    checkTyping key = true ∧ ReadsConcat d traces events ∧
      ReadsProjResult key params pvs traces events d Γ ∧
      ReadsProjectionGuard key params pvs traces events d Γ := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨typing, result⟩, guard⟩, concat⟩ := inventory
  exact ⟨typing, readsConcat store concat,
    readsProjResult store result routing levels reader inst,
    readsProjectionGuard store guard routing levels reader inst lookups.plain⟩

/-- AIR 153 checks a projection against the selected field type. -/
theorem check_proj_row (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ)
    (inst : ReadsInst d traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (lookups : Lookups key params pvs traces events d Γ)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 153)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨typing, concat, results, guards⟩ :=
    helpers inventory routing store inst levels reader lookups
  obtain ⟨h, rfl, rfl, rfl⟩ := of_provider typing routing provider selected (.inl ⟨rfl, rfl⟩)
  let r := frameAt trace pv j
  have major : Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 165))
      (readExpr d traces (cell r.cur 1)) := by
    obtain ⟨lt, p⟩ := h.descent routing (bus := 18) (child := 187)
      (pre := [cell r.cur 165, cell r.cur 1]) (by decide)
      (request h (cols := [165, 1, 187]) (by simp [layout, Rule.Layout.reqs]))
      (by simp [layout, Rule.Layout.reqs])
    exact ih.check lt p
  have row := typeRow h typing routing store arrays levelInst declarations lookups concat
    results guards ih major
  have closed : closedPair (readExpr d traces (cell r.cur 59))
      (readExpr d traces (cell r.cur 10)) := h.closed store
  change Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 59)) (readExpr d traces (cell r.cur 10))
  rw [subject h store] at closed ⊢
  exact Recursive.deriveFull (.core (.check_proj _ _ _ _ row closed))

/-- AIR 154 infers the selected field type of a projection. -/
theorem infer_proj_row (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ)
    (inst : ReadsInst d traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (lookups : Lookups key params pvs traces events d Γ)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 154)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Infer Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨typing, concat, results, guards⟩ :=
    helpers inventory routing store inst levels reader lookups
  obtain ⟨h, rfl, rfl, rfl⟩ := of_provider typing routing provider selected (.inr ⟨rfl, rfl⟩)
  let r := frameAt trace pv j
  have major : Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 165))
      (readExpr d traces (cell r.cur 1)) := by
    obtain ⟨lt, p⟩ := h.descent routing (bus := 19) (child := 187)
      (pre := [cell r.cur 165, cell r.cur 1]) (by decide)
      (request h (cols := [165, 1, 187]) (by simp [layout, Rule.Layout.reqs]))
      (by simp [layout, Rule.Layout.reqs])
    exact ih.infer lt p
  have row := typeRow h typing routing store arrays levelInst declarations lookups concat
    results guards ih major
  have closed : closedPair (readExpr d traces (cell r.cur 59))
      (readExpr d traces (cell r.cur 10)) := h.closed store
  change Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 59)) (readExpr d traces (cell r.cur 10))
  rw [subject h store] at closed ⊢
  exact Recursive.deriveFull (.core (.infer_proj _ _ _ _ row closed))

/-- Without traces every identifier reads as the default expression. -/
private theorem readExpr_nil (d : Decoders) (id : F) : readExpr d [] id = .bvar 0 := by
  have absent : ¬∃ a, HasRow [] id a := by
    rintro ⟨_, _, _, _, _, found, _⟩
    simpa using found.traceAt
  rw [readExpr, rowAt, dite_eq_right absent]

/-- The lookup interface admits a unit request on each of its five buses:
a structure at slot identifier 1 with two universe parameters, and its
constructor at slot identifier 5 with three parameters and two fields. -/
example (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (d : Decoders) :
    ∃ (Γ : Context) (events : List Event), Lookups key params pvs [] events d Γ ∧
      ((7, [1, 4, 2, 9]), (1 : F)) ∈ events ∧ ((86, [5, 1, 0]), (1 : F)) ∈ events ∧
      ((84, [1, 3, 0, 1, 0, 6]), (1 : F)) ∈ events ∧ ((85, [5, 3, 2, 4]), (1 : F)) ∈ events ∧
      ((12, [8, 6, 8]), (1 : F)) ∈ events := by
  refine ⟨(Admission.empty.1, { RecursorRows.emptyDeclarations with
      universeCount := fun _ => 2
      ctorOf := fun ctor ind ordinal => ctor = d.slot 5 ∧ ind = d.slot 1 ∧ ordinal = 0
      indData := fun ind np ni nc recursive =>
        ind = d.slot 1 ∧ np = 3 ∧ ni = 0 ∧ nc = 1 ∧ recursive = 0
      ctorData := fun ctor np nf rank => ctor = d.slot 5 ∧ np = 3 ∧ nf = 2 ∧ rank = 4 }),
    [((7, [1, 4, 2, 9]), 1), ((86, [5, 1, 0]), 1), ((84, [1, 3, 0, 1, 0, 6]), 1),
      ((85, [5, 3, 2, 4]), 1), ((12, [8, 6, 8]), 1)],
    ⟨?_, ?_, ?_, ?_, ?_⟩, by decide, by decide, by decide, by decide, by decide⟩
  · intro slot kind u tail sent
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq] at sent
    rcases sent with ⟨⟨-, rfl, rfl, rfl, rfl⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
      ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
    all_goals first | rfl | exact absurd bad (by decide)
  · intro ctor ind ordinal sent
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq] at sent
    rcases sent with ⟨⟨bad, -⟩, -⟩ | ⟨⟨-, rfl, rfl, rfl, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
      ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
    all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact absurd bad (by decide)
  · intro ind np ni nc recursive rank sent _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq] at sent
    rcases sent with ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
      ⟨⟨-, rfl, rfl, rfl, rfl, rfl, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
    all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact absurd bad (by decide)
  · intro ctor np nf rank sent _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq] at sent
    rcases sent with ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
      ⟨⟨-, rfl, rfl, rfl, rfl, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
    all_goals first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact absurd bad (by decide)
  · intro ty us result sent
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq] at sent
    rcases sent with ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
      ⟨⟨-, rfl, rfl, rfl, -⟩, -⟩
    all_goals first
      | exact absurd bad (by decide)
      | (rw [readExpr_nil]; exact LInst.linst_skip (.bvar 0) _ rfl rfl)

end VLean.K.Judgment.Projection
