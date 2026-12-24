import Proof.K.Judgment.Projection.Checked
import Proof.K.Judgment.Projection.Ranks

/-! The four providers of `Bus::FieldPrefix` (159), `Rule::field_prefix`.
A prefix opens the leading binders of an instantiated constructor type at
fresh local variables numbered by their depth. Each step requests the
prefix of one binder less at a strictly smaller rank, so unit requests are
interpreted by induction on the rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store ReadsInst)
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- Opening one more binder at the end of an opened telescope. -/
theorem open_snoc {count depth : Nat} {raw out : VLean.Expr}
    (h : OpenProjectionBinders count depth raw out) :
    ∀ {a b opened : VLean.Expr}, out = .pi a b → Inst b [.fvar (depth + count) a] 0 opened →
      OpenProjectionBinders (count + 1) depth raw opened := by
  induction h with
  | done depth t =>
    intro a b opened shape step
    subst shape
    exact .bind 0 depth a b opened opened step (.done (depth + 1) opened)
  | bind count depth a' b' opened' out step' rest ih =>
    intro a b opened shape step
    exact .bind (count + 1) depth a' b' opened' opened step'
      (ih shape (by rwa [show depth + 1 + count = depth + (count + 1) by omega]))

/-- The meaning of a field prefix. The cursor is the raw type with its
first `depth` binders opened. Every opened field binder on which the rest
of the telescope depends has a proposition as its domain. -/
def Opened (infer red : VLean.Expr → VLean.Expr → Prop) (raw : VLean.Expr) (np depth : Nat)
    (cursor : VLean.Expr) : Prop :=
  OpenProjectionBinders depth 0 raw cursor ∧
  ∀ j, np + j < depth → ∃ a b, OpenProjectionBinders (np + j) 0 raw (.pi a b) ∧
    (b.lbr ≠ 0 → ProjectionRows.SortFlag infer red a true)

theorem Opened.start (infer red : VLean.Expr → VLean.Expr → Prop) (raw : VLean.Expr)
    (np : Nat) : Opened infer red raw np 0 raw :=
  ⟨.done 0 raw, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩

/-- One more binder is opened at the local variable of the current depth.
A field binder needs the proposition test only if its body depends on it. -/
theorem Opened.step {infer red : VLean.Expr → VLean.Expr → Prop} {raw a b opened : VLean.Expr}
    {np depth : Nat} (h : Opened infer red raw np depth (.pi a b))
    (inst : Inst b [.fvar depth a] 0 opened)
    (field : np ≤ depth → b.lbr ≠ 0 → ProjectionRows.SortFlag infer red a true) :
    Opened infer red raw np (depth + 1) opened := by
  refine ⟨open_snoc h.1 rfl (by rwa [Nat.zero_add]), fun j lt => ?_⟩
  by_cases last : np + j = depth
  · exact ⟨a, b, by rw [last]; exact h.1, field (by omega)⟩
  · exact h.2 j (by omega)

/-- AIR 186, `field-prefix-start`: nothing is opened. The columns are `np`
1, `raw` 4 and the rank 13. -/
def prefixStart : Member where
  air := 186
  mult := 18
  message := [c 4, c 1, litE 0, c 4, c 13]
  reqs := []

/-- The columns shared by the three step rows. -/
structure Step where
  domain : Nat
  one : Nat
  body : Nat
  cursor : Nat
  depth : Nat
  empty : Nat
  np : Nat
  opened : Nat
  raw : Nat
  z : Nat
  rank : Nat
  child : Nat

/-- The cursor is a Pi, `z` is the local variable of the current depth
typed by the domain, `one` is the array holding `z` alone, and the prefix
before this binder is requested at a smaller rank. -/
def Step.reqs (s : Step) : List Requirement :=
  piReqs s.cursor s.domain s.body ++ snocReqs s.one s.empty s.z ++
  [.request 5 (List.range' s.empty 7) (c 0), equalWhen 0 (s.empty+1) (litE 0),
   Rule.record s.z, equalWhen 0 (s.z+1) (litE 1), equalWhen 0 (s.z+2) (c s.depth),
   equalWhen 0 (s.z+3) (c s.domain),
   .split (c 0) (c s.depth) (s.depth+1) (s.depth+2), .split (c 0) (c s.np) (s.np+1) (s.np+2),
   .split (c 0) (c s.rank) (s.rank+1) (s.rank+2), Rule.smaller s.rank s.child,
   .request 159 [s.raw, s.np, s.depth, s.cursor, s.child] (c 0)]

def Step.message (s : Step) : List Swirl.Expr :=
  [c s.raw, c s.np, litE 1 +ₑ c s.depth, c s.opened, c s.rank]

/-- The body is instantiated with the array holding `z`. -/
def Step.inst (s : Step) : Interaction := ⟨10, [c s.body, c s.one, litE 0, c s.opened], c 0, 1⟩

/-- AIRs 187 and 188: `A` 1, `one` 10, `body` 17, `cursor` 26, `d` 35, the
empty array 38, `np` 45, `opened` 48, `raw` 57, `z` 66, the rank 75 and the
premise rank 80. -/
def fieldCols : Step := ⟨1, 10, 17, 26, 35, 38, 45, 48, 57, 66, 75, 80⟩

/-- AIR 189: `A` 1, `one` 19, `body` 26, `cursor` 35, `d` 44, the empty
array 54, `np` 61, `opened` 64, `raw` 73, `z` 91, the rank 100 and the
premise rank 105. The sort test uses `S` 10, `l` 47 and `sort` 82. -/
def proofCols : Step := ⟨1, 19, 26, 35, 44, 54, 61, 64, 73, 91, 100, 105⟩

/-- AIR 187, `field-prefix-param`: the opened binder is a parameter. -/
def prefixParam : Member where
  air := 187
  mult := 85
  message := fieldCols.message
  reqs := fieldCols.reqs ++ [.split (c 0) (Rule.gap 45 35) 83 84]
  sends := [fieldCols.inst]

/-- AIR 188, `field-prefix-independent`: the opened binder is a field on
which the rest of the telescope does not depend. -/
def prefixIndependent : Member where
  air := 188
  mult := 85
  message := fieldCols.message
  reqs := fieldCols.reqs ++
    [.split (c 0) (fieldIndex 35 45) 83 84, Rule.record 17, equalWhen 0 22 (litE 0)]
  sends := [fieldCols.inst]

/-- AIR 189, `field-prefix-proof`: the opened binder is a field whose
domain is a proposition. -/
def prefixProof : Member where
  air := 189
  mult := 119
  message := proofCols.message
  reqs := proofCols.reqs ++ sortReqs 1 10 82 47 113 115 100 110 116 true
  sends := [proofCols.inst]

def prefixes : List Member := [prefixStart, prefixParam, prefixIndependent, prefixProof]

/-- The four prefix rows are the only providers of the bus, and every
provider carries a rank split enabled by its multiplicity. -/
def checkPrefix (key : OracleCircuit) : Bool :=
  checkMembers key 159 prefixes && checkRanked key 159

#guard Generated.candidateCircuit.any checkPrefix

/-- Interpretation of the unit requests on bus 159: the raw type, the
parameter count, the number of opened binders and the remaining type. -/
def ReadsFieldPrefix (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {raw np depth cursor rank : F},
    ((159, [raw, np, depth, cursor, rank]), (1 : F)) ∈ events →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    Opened (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces raw) np.val depth.val
      (readExpr d traces cursor)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {message : List F}

/-- The step common to the three rows that open a binder. -/
private theorem openStep (s : Step) {reqs : List Requirement}
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (h : Checked events reqs r) (mem : ∀ req ∈ s.reqs, req ∈ reqs)
    (sent : emit params r s.inst ∈ events)
    (previous : Opened (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur s.raw))
      (cell r.cur s.np).val (cell r.cur s.depth).val (readExpr d traces (cell r.cur s.cursor)))
    (field : (cell r.cur s.np).val ≤ (cell r.cur s.depth).val →
      (readExpr d traces (cell r.cur s.body)).lbr ≠ 0 →
      ProjectionRows.SortFlag (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2)
        (readExpr d traces (cell r.cur s.domain)) true) :
    Opened (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur s.raw))
      (cell r.cur s.np).val (1 + cell r.cur s.depth).val
      (readExpr d traces (cell r.cur s.opened)) := by
  have init := piAt h store (start := s.cursor) (domain := s.domain) (body := s.body)
    (fun req m => mem req (by simp [Step.reqs, m]))
  have one := snocAt h store (start := s.one) (prior := s.empty) (entry := s.z)
    (fun req m => mem req (by simp [Step.reqs, m]))
  have empty := nilAt h store (start := s.empty) (mem _ (by simp [Step.reqs]))
    (mem _ (by simp [Step.reqs]))
  have local_ : readExpr d traces (cell r.cur s.z) =
      .fvar (cell r.cur s.depth).val (readExpr d traces (cell r.cur s.domain)) := by
    obtain ⟨row, eq, ht, hx, hy⟩ :=
      store.read_ctor (exprAt h (i := s.z) (mem _ (by simp [Step.reqs]))).fields
    have tag : cell r.cur (s.z+1) = 1 := colAt h (v := litE 1) (mem _ (by simp [Step.reqs]))
    have index : cell r.cur (s.z+2) = cell r.cur s.depth :=
      colAt h (v := c s.depth) (mem _ (by simp [Step.reqs]))
    have ty : cell r.cur (s.z+3) = cell r.cur s.domain :=
      colAt h (v := c s.domain) (mem _ (by simp [Step.reqs]))
    simpa [construct, ht, hx, hy, tag, index, ty] using eq
  have requested : ((10, [cell r.cur s.body, cell r.cur s.one, 0, cell r.cur s.opened]),
      (1 : F)) ∈ events := by
    simpa only [Step.inst, emit, total, List.map_cons, List.map_nil, h.live] using sent
  have opened := inst requested
  rw [one, empty, List.nil_append, local_] at opened
  have bound : (cell r.cur s.depth).val < 2 ^ 28 :=
    h.splitAt (gate := c 0) (value := c s.depth) (lo := s.depth+1) (hi := s.depth+2)
      (mem _ (by simp [Step.reqs])) h.live
  rw [init] at previous
  rw [succ28 bound]
  exact previous.step opened field

private theorem readParam (store : Store key params pvs heights traces events d)
    (inst : ReadsInst d traces events) (h : Received params events prefixParam message r)
    (previous : Opened (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur 57))
      (cell r.cur 45).val (cell r.cur 35).val (readExpr d traces (cell r.cur 26))) :
    Opened (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur 57))
      (cell r.cur 45).val (1 + cell r.cur 35).val (readExpr d traces (cell r.cur 48)) := by
  have checked := h.checked
  have depth := checked.splitAt (gate := c 0) (value := c 35) (lo := 36) (hi := 37)
    (by decide) checked.live
  have np := checked.splitAt (gate := c 0) (value := c 45) (lo := 46) (hi := 47)
    (by decide) checked.live
  have gap := checked.splitAt (gate := c 0) (value := Rule.gap 45 35) (lo := 83) (hi := 84)
    (by decide) checked.live
  have lt : (cell r.cur 35).val < (cell r.cur 45).val :=
    (Range.lt28 depth np gap (by simp only [Rule.gap, total]; grind)).1
  exact openStep fieldCols store inst checked (fun req m => by simp [prefixParam, m])
    (h.sends _ (by simp [prefixParam])) previous (fun le => absurd le (Nat.not_le.mpr lt))

private theorem readIndependent (store : Store key params pvs heights traces events d)
    (inst : ReadsInst d traces events) (h : Received params events prefixIndependent message r)
    (previous : Opened (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur 57))
      (cell r.cur 45).val (cell r.cur 35).val (readExpr d traces (cell r.cur 26))) :
    Opened (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur 57))
      (cell r.cur 45).val (1 + cell r.cur 35).val (readExpr d traces (cell r.cur 48)) := by
  have checked := h.checked
  have zero : cell r.cur 22 = 0 := colAt checked (v := litE 0) (by decide)
  have closedBody : (readExpr d traces (cell r.cur 17)).lbr = 0 := by
    rw [store.lbr (exprAt checked (i := 17) (by decide)), zero]
    rfl
  exact openStep fieldCols store inst checked (fun req m => by simp [prefixIndependent, m])
    (h.sends _ (by simp [prefixIndependent])) previous (fun _ loose => absurd closedBody loose)

private theorem readProof (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (inst : ReadsInst d traces events) (h : Received params events prefixProof message r)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 100).val)
    (previous : Opened (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur 73))
      (cell r.cur 61).val (cell r.cur 44).val (readExpr d traces (cell r.cur 35))) :
    Opened (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces (cell r.cur 73))
      (cell r.cur 61).val (1 + cell r.cur 44).val (readExpr d traces (cell r.cur 64)) := by
  have checked := h.checked
  have own := checked.splitAt (gate := c 0) (value := c 100) (lo := 101) (hi := 102)
    (by decide) checked.live
  have domain := sortFlag checked store routing levels reader (e := 1) (ty := 10) (sort := 82)
    (l := 47) (indicator := 113) (gate := 115) (parent := 100) (inferRank := 110)
    (redRank := 116) (proof := true) (fun req m => by simp [prefixProof, m]) own ih
  exact openStep proofCols store inst checked (fun req m => by simp [prefixProof, m])
    (h.sends _ (by simp [prefixProof])) previous (fun _ _ => domain)

/-- Every unit prefix request opens the requested number of binders, with
the proposition tests taken below the requested rank. -/
theorem readsFieldPrefix (store : Store key params pvs heights traces events d)
    (inventory : checkPrefix key = true) (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (inst : ReadsInst d traces events) : ReadsFieldPrefix key params pvs traces events d Γ := by
  obtain ⟨members, ranks⟩ := Bool.and_eq_true_iff.mp inventory
  intro raw np depth cursor rank sent
  induction size : rank.val using Nat.strong_induction_on
    generalizing raw np depth cursor rank with
  | ind _ ih =>
    subst size
    intro below
    obtain ⟨m, mem, r, received⟩ := receive store.batch (by decide) members sent
    have message := received.message
    have checked := received.checked
    simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · simp only [prefixStart, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      exact Opened.start _ _ _ _
    · simp only [prefixParam, Step.message, fieldCols, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have own := checked.splitAt (gate := c 0) (value := c 75) (lo := 76) (hi := 77)
        (by decide) checked.live
      have prior : ((159, [cell r.cur 57, cell r.cur 45, cell r.cur 35, cell r.cur 26,
          cell r.cur 80]), (1 : F)) ∈ events :=
        checked.requestAt (gate := c 0) (cols := [57, 45, 35, 26, 80]) (by decide) checked.live
      have lt := childLt checked own (ranked_request store.batch ranks (by decide)
        (pre := [cell r.cur 57, cell r.cur 45, cell r.cur 35, cell r.cur 26]) prior).1
        (by decide)
      exact readParam store inst received (ih _ lt prior rfl (weaken below lt.le))
    · simp only [prefixIndependent, Step.message, fieldCols, List.map_cons, List.map_nil,
        total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have own := checked.splitAt (gate := c 0) (value := c 75) (lo := 76) (hi := 77)
        (by decide) checked.live
      have prior : ((159, [cell r.cur 57, cell r.cur 45, cell r.cur 35, cell r.cur 26,
          cell r.cur 80]), (1 : F)) ∈ events :=
        checked.requestAt (gate := c 0) (cols := [57, 45, 35, 26, 80]) (by decide) checked.live
      have lt := childLt checked own (ranked_request store.batch ranks (by decide)
        (pre := [cell r.cur 57, cell r.cur 45, cell r.cur 35, cell r.cur 26]) prior).1
        (by decide)
      exact readIndependent store inst received (ih _ lt prior rfl (weaken below lt.le))
    · simp only [prefixProof, Step.message, proofCols, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have own := checked.splitAt (gate := c 0) (value := c 100) (lo := 101) (hi := 102)
        (by decide) checked.live
      have prior : ((159, [cell r.cur 73, cell r.cur 61, cell r.cur 44, cell r.cur 35,
          cell r.cur 105]), (1 : F)) ∈ events :=
        checked.requestAt (gate := c 0) (cols := [73, 61, 44, 35, 105]) (by decide) checked.live
      have lt := childLt checked own (ranked_request store.batch ranks (by decide)
        (pre := [cell r.cur 73, cell r.cur 61, cell r.cur 44, cell r.cur 35]) prior).1
        (by decide)
      exact readProof store routing levels reader inst received below
        (ih _ lt prior rfl (weaken below lt.le))

end VLean.K.Judgment.Projection
