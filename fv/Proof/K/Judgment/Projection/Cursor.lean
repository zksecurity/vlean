import Proof.K.Judgment.Projection.Checked
import Proof.K.Judgment.Projection.Ranks

/-! The four providers of `Bus::ProjCursor` (87), `Rule::projection_cursor`.
A cursor walks the constructor type along the parameters and the earlier
fields. Each step requests the cursor of the prefix at a strictly smaller
rank, so unit requests are interpreted by induction on the rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store ReadsInst)
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- AIR 155, `cursor-nil`. The columns are `args` 1, slot `c` 8, `cursor`
32, `np` 41, `prop` 44, `t` 47, `x` 56 and the rank 65. -/
def cursorNil : Member where
  air := 155
  mult := 70
  message := [c 8, c 56, c 41, c 44, c 47, c 1, c 32, c 65]
  reqs := [.request 5 (List.range' 1 7) (c 0), equalWhen 0 2 (litE 0), equalWhen 0 47 (c 32)]

/-- The index of a field among the constructor arguments read so far. -/
def fieldIndex (len np : Nat) : Swirl.Expr := c len +ₑ c np *ₑ litE (-1)

/-- Shared by AIRs 156 and 157. The columns are `A` 1, `arg` 10, `args`
19, `body` 26, slot `c` 35, `cursor` 59, `init` 68, `np` 77, `one` 80, `p`
87, `prop` 94, `t` 97, `x` 106, the rank 115 and the premise rank 120. -/
def stepReqs : List Requirement :=
  snocReqs 19 87 10 ++ singleReqs 80 10 ++ piReqs 68 1 26 ++
  [.request 5 (List.range' 87 7) (c 0),
   .split (c 0) (c 115) 116 117, Rule.smaller 115 120,
   .request 87 [35, 106, 77, 94, 97, 87, 68, 120] (c 0),
   .split (c 0) (c 77) 78 79]

/-- AIR 156, `cursor-param`: the prefix is shorter than the parameters. -/
def cursorParam : Member where
  air := 156
  mult := 125
  message := [c 35, c 106, c 77, c 94, c 97, c 19, c 59, c 115]
  reqs := stepReqs ++ [.split (c 0) (Rule.gap 77 91) 123 124]
  sends := [⟨10, [c 26, c 80, litE 0, c 59], c 0, 1⟩]

/-- AIR 157, `cursor-field`: the argument is the projection of the earlier
field, and a proposition's later type does not depend on it. -/
def cursorField : Member where
  air := 157
  mult := 126
  message := [c 35, c 106, c 77, c 94, c 97, c 19, c 59, c 115]
  reqs := stepReqs ++ projReqs 10 35 (fieldIndex 91 77) 106 ++
    [.split (c 0) (fieldIndex 91 77) 123 124,
     Rule.record 26, .zero ((c 0 *ₑ c 94) -ₑ c 125), .zero (c 125 *ₑ c 31)]
  sends := [⟨10, [c 26, c 80, litE 0, c 59], c 0, 1⟩]

/-- AIR 158, `cursor-proof`: the earlier field of a proposition is itself a
proof. The columns are `A` 1, `S` 10, `arg` 19, `args` 28, `body` 35, slot
`c` 44, `cursor` 68, `init` 77, `l` 86, `np` 93, `one` 96, `p` 103, `prop`
110, `sort` 113, `t` 122, `x` 131, the rank 140 and the premise ranks 145,
150 and 156. -/
def cursorProof : Member where
  air := 158
  mult := 159
  message := [c 44, c 131, c 93, c 110, c 122, c 28, c 68, c 140]
  reqs := snocReqs 28 103 19 ++ singleReqs 96 19 ++ piReqs 77 1 35 ++
    projReqs 19 44 (fieldIndex 107 93) 131 ++
    sortReqs 1 10 113 86 153 155 140 150 156 true ++
    [.request 5 (List.range' 103 7) (c 0),
     .split (c 0) (c 140) 141 142, Rule.smaller 140 145,
     .request 87 [44, 131, 93, 110, 122, 103, 77, 145] (c 0),
     .split (c 0) (c 93) 94 95,
     .split (c 0) (fieldIndex 107 93) 148 149,
     equalWhen 0 110 (litE 1)]
  sends := [⟨10, [c 35, c 96, litE 0, c 68], c 0, 1⟩]

def cursors : List Member := [cursorNil, cursorParam, cursorField, cursorProof]

/-- The four cursor rows are the only providers of the bus, and every
provider carries a rank split enabled by its multiplicity. -/
def checkCursor (key : OracleCircuit) : Bool :=
  checkMembers key 87 cursors && checkRanked key 87

#guard Generated.candidateCircuit.any checkCursor

/-- Interpretation of the unit requests on bus 87: the inductive, the
projected term, the parameter count, the proposition flag, the constructor
type, the arguments read so far and the remaining type. -/
def ReadsCursor (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {ind x np prop t args cursor rank : F},
    ((87, [ind, x, np, prop, t, args, cursor, rank]), (1 : F)) ∈ events →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    ProjectionRows.Cursor (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot ind) (readExpr d traces x)
      np.val (decide (prop = 1)) (readExpr d traces t) (Arrays.readArray d traces args)
      (readExpr d traces cursor)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {message : List F}

private theorem readNil (store : Store key params pvs heights traces events d)
    (h : Checked events cursorNil.reqs r) :
    ProjectionRows.Cursor (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot (cell r.cur 8))
      (readExpr d traces (cell r.cur 56)) (cell r.cur 41).val (decide (cell r.cur 44 = 1))
      (readExpr d traces (cell r.cur 47)) (Arrays.readArray d traces (cell r.cur 1))
      (readExpr d traces (cell r.cur 32)) := by
  have empty := nilAt h store (start := 1) (by decide) (by decide)
  have same : cell r.cur 47 = cell r.cur 32 := colAt h (v := c 32) (by decide)
  rw [empty, ← same]
  exact .proj_cursor_nil

private theorem readParam (store : Store key params pvs heights traces events d)
    (inst : ReadsInst d traces events) (h : Received params events cursorParam message r)
    (previous : ProjectionRows.Cursor (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot (cell r.cur 35))
      (readExpr d traces (cell r.cur 106)) (cell r.cur 77).val (decide (cell r.cur 94 = 1))
      (readExpr d traces (cell r.cur 97)) (Arrays.readArray d traces (cell r.cur 87))
      (readExpr d traces (cell r.cur 68))) :
    ProjectionRows.Cursor (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot (cell r.cur 35))
      (readExpr d traces (cell r.cur 106)) (cell r.cur 77).val (decide (cell r.cur 94 = 1))
      (readExpr d traces (cell r.cur 97)) (Arrays.readArray d traces (cell r.cur 19))
      (readExpr d traces (cell r.cur 59)) := by
  have checked := h.checked
  have args := snocAt checked store (start := 19) (prior := 87) (entry := 10)
    (fun req m => by simp [cursorParam, stepReqs, m])
  have one := singleAt checked store (start := 80) (entry := 10)
    (fun req m => by simp [cursorParam, stepReqs, m])
  have init := piAt checked store (start := 68) (domain := 1) (body := 26)
    (fun req m => by simp [cursorParam, stepReqs, m])
  have sent : ((10, [cell r.cur 26, cell r.cur 80, 0, cell r.cur 59]), (1 : F)) ∈ events := by
    simpa only [emit, total, List.map_cons, List.map_nil, checked.live] using
      h.sends ⟨10, [c 26, c 80, litE 0, c 59], c 0, 1⟩ (by decide)
  have opened := inst sent
  rw [one] at opened
  have length : (Arrays.readArray d traces (cell r.cur 87)).length = (cell r.cur 91).val ∧
      (cell r.cur 91).val < 2 ^ 28 := lengthAt checked store (start := 87) (by decide)
  have np := checked.splitAt (gate := c 0) (value := c 77) (lo := 78) (hi := 79)
    (by decide) checked.live
  have gap := checked.splitAt (gate := c 0) (value := Rule.gap 77 91) (lo := 123) (hi := 124)
    (by decide) checked.live
  have param : (Arrays.readArray d traces (cell r.cur 87)).length < (cell r.cur 77).val := by
    rw [length.1]
    exact (Range.lt28 length.2 np gap (by simp only [Rule.gap, total]; grind)).1
  rw [init] at previous
  rw [args]
  exact .proj_cursor_param _ _ _ _ _ previous param opened

private theorem readField (store : Store key params pvs heights traces events d)
    (inst : ReadsInst d traces events) (h : Received params events cursorField message r)
    (previous : ProjectionRows.Cursor (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot (cell r.cur 35))
      (readExpr d traces (cell r.cur 106)) (cell r.cur 77).val (decide (cell r.cur 94 = 1))
      (readExpr d traces (cell r.cur 97)) (Arrays.readArray d traces (cell r.cur 87))
      (readExpr d traces (cell r.cur 68))) :
    ProjectionRows.Cursor (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot (cell r.cur 35))
      (readExpr d traces (cell r.cur 106)) (cell r.cur 77).val (decide (cell r.cur 94 = 1))
      (readExpr d traces (cell r.cur 97)) (Arrays.readArray d traces (cell r.cur 19))
      (readExpr d traces (cell r.cur 59)) := by
  have checked := h.checked
  have args := snocAt checked store (start := 19) (prior := 87) (entry := 10)
    (fun req m => by simp [cursorField, stepReqs, m])
  have one := singleAt checked store (start := 80) (entry := 10)
    (fun req m => by simp [cursorField, stepReqs, m])
  have init := piAt checked store (start := 68) (domain := 1) (body := 26)
    (fun req m => by simp [cursorField, stepReqs, m])
  have arg := projAt checked store (start := 10) (slot := 35) (index := fieldIndex 91 77)
    (target := 106) (fun req m => by simp [cursorField, m])
  have sent : ((10, [cell r.cur 26, cell r.cur 80, 0, cell r.cur 59]), (1 : F)) ∈ events := by
    simpa only [emit, total, List.map_cons, List.map_nil, checked.live] using
      h.sends ⟨10, [c 26, c 80, litE 0, c 59], c 0, 1⟩ (by decide)
  have opened := inst sent
  have length : (Arrays.readArray d traces (cell r.cur 87)).length = (cell r.cur 91).val ∧
      (cell r.cur 91).val < 2 ^ 28 := lengthAt checked store (start := 87) (by decide)
  have np := checked.splitAt (gate := c 0) (value := c 77) (lo := 78) (hi := 79)
    (by decide) checked.live
  have diff := checked.splitAt (gate := c 0) (value := fieldIndex 91 77) (lo := 123) (hi := 124)
    (by decide) checked.live
  have index := sub28 np diff (right := cell r.cur 91) (by simp only [fieldIndex, total]; grind)
  have independent : decide (cell r.cur 94 = 1) = true →
      (readExpr d traces (cell r.cur 26)).lbr = 0 := by
    intro isProp
    have prop : cell r.cur 94 = 1 := of_decide_eq_true isProp
    have gate := checked.zeroAt (poly := (c 0 *ₑ c 94) -ₑ c 125) (by decide)
    simp only [total, checked.live, prop] at gate
    have on : cell r.cur 125 = 1 := by grind
    have zero : cell r.cur 31 = 0 :=
      checked.gatedZero (gate := c 125) (poly := c 31) (by decide) on
    rw [store.lbr (exprAt checked (i := 26) (by decide)), zero]
    rfl
  rw [init] at previous
  rw [one, arg, index.2, ← length.1] at opened
  rw [args, arg, index.2, ← length.1]
  exact .proj_cursor_field _ _ _ _ previous (by rw [length.1]; exact index.1) independent opened

private theorem readProof (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (inst : ReadsInst d traces events) (h : Received params events cursorProof message r)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 140).val)
    (previous : ProjectionRows.Cursor (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot (cell r.cur 44))
      (readExpr d traces (cell r.cur 131)) (cell r.cur 93).val (decide (cell r.cur 110 = 1))
      (readExpr d traces (cell r.cur 122)) (Arrays.readArray d traces (cell r.cur 103))
      (readExpr d traces (cell r.cur 77))) :
    ProjectionRows.Cursor (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot (cell r.cur 44))
      (readExpr d traces (cell r.cur 131)) (cell r.cur 93).val (decide (cell r.cur 110 = 1))
      (readExpr d traces (cell r.cur 122)) (Arrays.readArray d traces (cell r.cur 28))
      (readExpr d traces (cell r.cur 68)) := by
  have checked := h.checked
  have args := snocAt checked store (start := 28) (prior := 103) (entry := 19)
    (fun req m => by simp [cursorProof, m])
  have one := singleAt checked store (start := 96) (entry := 19)
    (fun req m => by simp [cursorProof, m])
  have init := piAt checked store (start := 77) (domain := 1) (body := 35)
    (fun req m => by simp [cursorProof, m])
  have arg := projAt checked store (start := 19) (slot := 44) (index := fieldIndex 107 93)
    (target := 131) (fun req m => by simp [cursorProof, m])
  have sent : ((10, [cell r.cur 35, cell r.cur 96, 0, cell r.cur 68]), (1 : F)) ∈ events := by
    simpa only [emit, total, List.map_cons, List.map_nil, checked.live] using
      h.sends ⟨10, [c 35, c 96, litE 0, c 68], c 0, 1⟩ (by decide)
  have opened := inst sent
  have length : (Arrays.readArray d traces (cell r.cur 103)).length = (cell r.cur 107).val ∧
      (cell r.cur 107).val < 2 ^ 28 := lengthAt checked store (start := 103) (by decide)
  have np := checked.splitAt (gate := c 0) (value := c 93) (lo := 94) (hi := 95)
    (by decide) checked.live
  have diff := checked.splitAt (gate := c 0) (value := fieldIndex 107 93) (lo := 148)
    (hi := 149) (by decide) checked.live
  have index := sub28 np diff (right := cell r.cur 107) (by simp only [fieldIndex, total]; grind)
  have own := checked.splitAt (gate := c 0) (value := c 140) (lo := 141) (hi := 142)
    (by decide) checked.live
  have domain := sortFlag checked store routing levels reader (e := 1) (ty := 10) (sort := 113)
    (l := 86) (indicator := 153) (gate := 155) (parent := 140) (inferRank := 150)
    (redRank := 156) (proof := true) (fun req m => by simp [cursorProof, m]) own ih
  have isProp : decide (cell r.cur 110 = 1) = true :=
    decide_eq_true (colAt checked (v := litE 1) (by decide))
  rw [init] at previous
  rw [one, arg, index.2, ← length.1] at opened
  rw [args, arg, index.2, ← length.1]
  exact .proj_cursor_proof _ _ _ _ previous (by rw [length.1]; exact index.1) isProp domain opened

/-- The request for the cursor of the prefix, at a strictly smaller rank. -/
private theorem previousRequest {reqs : List Requirement} (h : Checked events reqs r)
    (batch : Batch key params pvs heights traces events) (ranks : checkRanked key 87 = true)
    {cols : List Nat} {parent child : Nat} (own : (cell r.cur parent).val < 2 ^ 28)
    (req : Requirement.request 87 (cols ++ [child]) (c 0) ∈ reqs)
    (diff : Rule.smaller parent child ∈ reqs) :
    ((87, cols.map (cell r.cur) ++ [cell r.cur child]), (1 : F)) ∈ events ∧
    (cell r.cur child).val < (cell r.cur parent).val := by
  have sent : ((87, cols.map (cell r.cur) ++ [cell r.cur child]), (1 : F)) ∈ events := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using h.requestAt req h.live
  exact ⟨sent, childLt h own (ranked_request batch ranks (by decide) sent).1 diff⟩

/-- Every unit cursor request is a derivation of the specification's
cursor relation, with its judgments taken below the requested rank. -/
theorem readsCursor (store : Store key params pvs heights traces events d)
    (inventory : checkCursor key = true) (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (inst : ReadsInst d traces events) : ReadsCursor key params pvs traces events d Γ := by
  obtain ⟨members, ranks⟩ := Bool.and_eq_true_iff.mp inventory
  intro ind x np prop t args cursor rank sent
  induction size : rank.val using Nat.strong_induction_on
    generalizing ind x np prop t args cursor rank with
  | ind _ ih =>
    subst size
    intro below
    obtain ⟨m, mem, r, received⟩ := receive store.batch (by decide) members sent
    have message := received.message
    simp only [cursors, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · simp only [cursorNil, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      exact readNil store received.checked
    · simp only [cursorParam, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      have own := received.checked.splitAt (gate := c 0) (value := c 115) (lo := 116)
        (hi := 117) (by decide) received.checked.live
      obtain ⟨prior, lt⟩ := previousRequest received.checked store.batch ranks
        (cols := [35, 106, 77, 94, 97, 87, 68]) (parent := 115) (child := 120) own
        (by decide) (by decide)
      exact readParam store inst received (ih _ lt prior rfl (weaken below lt.le))
    · simp only [cursorField, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      have own := received.checked.splitAt (gate := c 0) (value := c 115) (lo := 116)
        (hi := 117) (by decide) received.checked.live
      obtain ⟨prior, lt⟩ := previousRequest received.checked store.batch ranks
        (cols := [35, 106, 77, 94, 97, 87, 68]) (parent := 115) (child := 120) own
        (by decide) (by decide)
      exact readField store inst received (ih _ lt prior rfl (weaken below lt.le))
    · simp only [cursorProof, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      have own := received.checked.splitAt (gate := c 0) (value := c 140) (lo := 141)
        (hi := 142) (by decide) received.checked.live
      obtain ⟨prior, lt⟩ := previousRequest received.checked store.batch ranks
        (cols := [44, 131, 93, 110, 122, 103, 77]) (parent := 140) (child := 145) own
        (by decide) (by decide)
      exact readProof store routing levels reader inst received below
        (ih _ lt prior rfl (weaken below lt.le))

end VLean.K.Judgment.Projection
