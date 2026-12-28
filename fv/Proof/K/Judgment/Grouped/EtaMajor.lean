import Proof.K.Judgment.Projection.Checked
import Proof.K.Judgment.Projection.Ranks
import Proof.K.Judgment.Projection.Stores
import Proof.K.Judgment.Stuck.Ranked

/-! Eta expansion of a structure value: `Rule::eta_major` and
`Rule::eta_data` in `crates/vlean-circuit/src/rule/structure.rs`.

AIR 198 is the only provider of bus 90 and the `red-iota-eta` member of
AIR 234 is its only reader. AIR 199 is the only provider of bus 91 and
AIR 198 is its only reader. Both rows conclude from judgments at strictly
smaller ranks, so a unit request is interpreted below its own rank. AIR 198
also reads the data of the inductive and of its constructor at strictly
smaller ranks, so its requests are interpreted below the limit of the
declaration reads.

The fields of the expansion are read on bus 89. `ReadsEtaFields` states
that read. It is a premise of `readsEtaMajor` and is derived from AIRs 195
and 196 in `Proof.K.Judgment.Grouped.EtaFields`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- `eta-data`. Fields ty 1, family 10, level 19, sort 26, rank 35. The
sort test is `Rule::projection_sort` with the zero flag off. -/
def etaData : Projection.Member where
  air := 199
  mult := 49
  message := [c 10, c 35]
  reqs := [.split (c 0) (c 35) 36 37] ++ Projection.sortReqs 10 1 26 19 43 45 35 40 46 false

/-- `eta-major`. Fields ty 1, a 10, args 19, b 26, ind 35, family 59,
family head 68, fields 77, constructor head 84, ctor 93, params 117,
levels 124, rank 130. Columns 135 and 138 are the ranks of the IndData and
CtorData premises. -/
def etaMajor : Projection.Member where
  air := 198
  mult := 156
  message := [c 10, c 26, c 130]
  reqs := [.split (c 0) (c 130) 131 132,
    Rule.record 68, Rule.record 84,
    .request 5 (List.range' 77 7) (c 0), .request 5 (List.range' 117 7) (c 0),
    .request 6 (List.range' 124 6) (c 0), .request 7 (List.range' 35 24) (c 0),
    .request 15 [26, 84, 19] (c 0), .request 60 [117, 77, 19] (c 0),
    .request 85 [93, 121, 81, 138] (c 0), .request 15 [59, 68, 117] (c 0),
    .request 19 [10, 1, 141] (c 0), Rule.smaller 130 141,
    Rule.smaller 130 135, Rule.smaller 130 138,
    .request 20 [1, 59, 147] (c 146),
    Rule.smaller 130 150, .request 91 [59, 153] (c 0), Rule.smaller 130 153,
    equalWhen 0 85 (k 3), equalWhen 0 86 (c 93), equalWhen 0 124 (c 87),
    equalWhen 0 128 (c 37), equalWhen 0 69 (k 3), equalWhen 0 70 (c 35),
    equalWhen 0 71 (c 124)] ++
    Rule.optional 1 59 144 146 130 147
  sends := [⟨86, [c 93, c 35, k 0], c 0, 1⟩, ⟨84, [c 35, c 121, k 0, k 1, k 0, c 135], c 0, 1⟩,
    ⟨89, [c 35, c 10, c 77, k 1, c 150], c 0, 1⟩]

/-- AIR 199 is the only provider of bus 91. -/
def checkEtaData (key : OracleCircuit) : Bool := Projection.checkMembers key 91 [etaData]

/-- AIR 198 is the only provider of bus 90. -/
def checkEtaMajor (key : OracleCircuit) : Bool := Projection.checkMembers key 90 [etaMajor]

/-- Every provider of the three eta buses bounds the rank it publishes. -/
def checkEtaRanks (key : OracleCircuit) : Bool := [89, 90, 91].all (Projection.checkRanked key)

/-- Bus 89, `Rule::eta_fields`: the inductive, the projected term, the
fields and the exact flag. Each field is the projection of the term at its
index, by identity or by an eager comparison below the rank of the
request, and by identity when the flag is one. -/
def ReadsEtaFields (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {ind a fields exact rank : F}, ((89, [ind, a, fields, exact, rank]), (1 : F)) ∈ events →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    StructureRows.EtaFields (DefEq Γ.1 Γ.2) (d.slot ind) (readExpr d traces a)
      (decide (exact = 1)) (Arrays.readArray d traces fields)

/-- Bus 91: the family is typed by a sort that is not a proposition. -/
def ReadsEtaData (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {family rank : F}, ((91, [family, rank]), (1 : F)) ∈ events →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    StructureRows.EtaData (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces family)

/-- Bus 90: the second term is the eta expansion of the first, for a request
ranked below the limit of the declaration reads. -/
def ReadsEtaMajor (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context)
    (limit : Nat) : Prop :=
  ∀ {a b rank : F}, ((90, [a, b, rank]), (1 : F)) ∈ events → rank.val < limit →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    StructureRows.EtaExpansion Γ.2.toDeclarations (DefEq Γ.1 Γ.2) (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2)
      (readExpr d traces a) (readExpr d traces b)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

theorem readsEtaData (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (inventory : checkEtaData key = true) : ReadsEtaData key params pvs traces events d Γ := by
  intro family rank sent below
  obtain ⟨m, mem, r, received⟩ := Projection.receive store.batch (by decide) inventory sent
  obtain rfl := List.mem_singleton.mp mem
  have message := received.message
  simp only [etaData, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl⟩ := message
  have h := received.checked
  have own : (cell r.cur 35).val < 2 ^ 28 :=
    h.splitAt (gate := c 0) (value := c 35) (lo := 36) (hi := 37) (by decide) h.live
  exact .eta_data _ (Projection.sortFlag h store routing levels reader
    (fun _ listed => List.mem_append_right _ listed) own below)

theorem readsEtaMajor {limit : Nat} (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events)
    (decls : Stuck.RankedDeclarations Γ d events limit)
    (universes : Projection.ReadsSlotUniverses d Γ events)
    (arrayReader : d.readLevels = Arrays.readLevels traces)
    (fields : ReadsEtaFields key params pvs traces events d Γ)
    (data : ReadsEtaData key params pvs traces events d Γ)
    (ranks : checkEtaRanks key = true) (inventory : checkEtaMajor key = true) :
    ReadsEtaMajor key params pvs traces events d Γ limit := by
  intro a b rank sent within below
  obtain ⟨m, mem, r, received⟩ := Projection.receive store.batch (by decide) inventory sent
  obtain rfl := List.mem_singleton.mp mem
  have message := received.message
  simp only [etaMajor, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl⟩ := message
  have h := received.checked
  have own : (cell r.cur 130).val < 2 ^ 28 :=
    h.splitAt (gate := c 0) (value := c 130) (lo := 131) (hi := 132) (by decide) h.live
  have fieldRanks : Projection.checkRanked key 89 = true :=
    List.all_eq_true.mp ranks 89 (by decide)
  have dataRanks : Projection.checkRanked key 91 = true :=
    List.all_eq_true.mp ranks 91 (by decide)
  -- The constructor application and its declaration data.
  have ctorHead : readExpr d traces (cell r.cur 84) =
      .const (d.slot (cell r.cur 93)) (d.readLevels (cell r.cur 124)) := by
    have read : readExpr d traces (cell r.cur 84) =
        .const (d.slot (cell r.cur 86)) (d.readLevels (cell r.cur 87)) :=
      Normal.const_read store (Projection.exprAt h (i := 84) (by decide))
        (Projection.colAt h (i := 85) (v := k 3) (by decide))
    have slot : cell r.cur 86 = cell r.cur 93 := Projection.colAt h (v := c 93) (by decide)
    have us : cell r.cur 124 = cell r.cur 87 := Projection.colAt h (v := c 87) (by decide)
    rw [slot, ← us] at read
    exact read
  have args : Arrays.readArray d traces (cell r.cur 19) =
      Arrays.readArray d traces (cell r.cur 117) ++ Arrays.readArray d traces (cell r.cur 77) :=
    concat (h.requestAt (bus := 60) (cols := [117, 77, 19]) (gate := c 0) (by decide) h.live)
  have ctorSpine : Core.Spine (readExpr d traces (cell r.cur 26))
      (readExpr d traces (cell r.cur 84)) (Arrays.readArray d traces (cell r.cur 19)) :=
    spines (h.requestAt (bus := 15) (cols := [26, 84, 19]) (gate := c 0) (by decide) h.live)
  rw [ctorHead, args] at ctorSpine
  have ctorSent : ((86, [cell r.cur 93, cell r.cur 35, 0]), (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
      received.sends ⟨86, [c 93, c 35, k 0], c 0, 1⟩ (by decide)
  have indSent : ((84, [cell r.cur 35, cell r.cur 121, 0, 1, 0, cell r.cur 135]), (1 : F)) ∈
      events := by
    simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
      received.sends ⟨84, [c 35, c 121, k 0, k 1, k 0, c 135], c 0, 1⟩ (by decide)
  have paramsLen : (Arrays.readArray d traces (cell r.cur 117)).length = (cell r.cur 121).val :=
    (Projection.lengthAt h store (start := 117) (by decide)).1
  have fieldsLen : (Arrays.readArray d traces (cell r.cur 77)).length = (cell r.cur 81).val :=
    (Projection.lengthAt h store (start := 77) (by decide)).1
  have dataSent : ((85, [cell r.cur 93, cell r.cur 121, cell r.cur 81, cell r.cur 138]),
      (1 : F)) ∈ events :=
    h.requestAt (bus := 85) (cols := [93, 121, 81, 138]) (gate := c 0) (by decide) h.live
  have indLt : (cell r.cur 135).val < (cell r.cur 130).val :=
    Projection.childLt h own (decls.indData indSent).1 (by decide)
  have dataLt : (cell r.cur 138).val < (cell r.cur 130).val :=
    Projection.childLt h own (decls.ctorData dataSent).1 (by decide)
  have ctorOf := decls.ctorOf ctorSent ⟨_, _, _, dataSent, dataLt.trans within⟩
  have indData : Γ.2.indData (d.slot (cell r.cur 35)) (cell r.cur 121).val 0 1 0 :=
    (decls.indData indSent).2 (indLt.trans within)
  have ctorData : Γ.2.ctorData (d.slot (cell r.cur 93)) (cell r.cur 121).val
      (cell r.cur 81).val (cell r.cur 138).val :=
    (decls.ctorData dataSent).2 (dataLt.trans within)
  rw [← paramsLen] at indData ctorData
  rw [← fieldsLen] at ctorData
  -- The family of the major premise.
  have familyHead : readExpr d traces (cell r.cur 68) =
      .const (d.slot (cell r.cur 35)) (d.readLevels (cell r.cur 124)) := by
    have read : readExpr d traces (cell r.cur 68) =
        .const (d.slot (cell r.cur 70)) (d.readLevels (cell r.cur 71)) :=
      Normal.const_read store (Projection.exprAt h (i := 68) (by decide))
        (Projection.colAt h (i := 69) (v := k 3) (by decide))
    have slot : cell r.cur 70 = cell r.cur 35 := Projection.colAt h (v := c 35) (by decide)
    have us : cell r.cur 71 = cell r.cur 124 := Projection.colAt h (v := c 124) (by decide)
    rw [slot, us] at read
    exact read
  have familySpine : Core.Spine (readExpr d traces (cell r.cur 59))
      (readExpr d traces (cell r.cur 68)) (Arrays.readArray d traces (cell r.cur 117)) :=
    spines (h.requestAt (bus := 15) (cols := [59, 68, 117]) (gate := c 0) (by decide) h.live)
  rw [familyHead] at familySpine
  have typed : Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 10))
      (readExpr d traces (cell r.cur 1)) :=
    Projection.inferAt h routing own below (left := 10) (right := 1) (child := 141)
      (by decide) (by decide)
  have step : readExpr d traces (cell r.cur 1) = readExpr d traces (cell r.cur 59) ∨
      Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 1)) (readExpr d traces (cell r.cur 59)) := by
    by_cases same : cell r.cur 1 = cell r.cur 59
    · exact .inl (congrArg (readExpr d traces) same)
    · have opt := Projection.optionalAt h (x := 1) (y := 59) (indicator := 144) (gate := 146)
        (parent := 130) (child := 147) (fun _ listed => List.mem_append_right _ listed) own same
      have premise : ((20, [cell r.cur 1, cell r.cur 59, cell r.cur 147]), (1 : F)) ∈ events :=
        h.requestAt (bus := 20) (cols := [1, 59, 147]) (gate := c 146) (by decide) opt.1
      obtain ⟨bound, provider⟩ := routing.ranked (bus := 20)
        (pre := [cell r.cur 1, cell r.cur 59]) (by decide) premise
      exact .inr (below.red (opt.2 bound) provider)
  -- The fields are the projections of the major premise.
  have fieldsSent : ((89, [cell r.cur 35, cell r.cur 10, cell r.cur 77, 1, cell r.cur 150]),
      (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
      received.sends ⟨89, [c 35, c 10, c 77, k 1, c 150], c 0, 1⟩ (by decide)
  have fieldsLt : (cell r.cur 150).val < (cell r.cur 130).val :=
    Projection.childLt h own
      (Projection.ranked_request store.batch fieldRanks (by decide)
        (pre := [cell r.cur 35, cell r.cur 10, cell r.cur 77, 1]) fieldsSent).1 (by decide)
  have projections : StructureRows.EtaFields (DefEq Γ.1 Γ.2) (d.slot (cell r.cur 35))
      (readExpr d traces (cell r.cur 10)) true (Arrays.readArray d traces (cell r.cur 77)) :=
    fields fieldsSent (Projection.weaken below fieldsLt.le)
  have sortSent : ((91, [cell r.cur 59, cell r.cur 153]), (1 : F)) ∈ events :=
    h.requestAt (bus := 91) (cols := [59, 153]) (gate := c 0) (by decide) h.live
  have sortLt : (cell r.cur 153).val < (cell r.cur 130).val :=
    Projection.childLt h own
      (Projection.ranked_request store.batch dataRanks (by decide)
        (pre := [cell r.cur 59]) sortSent).1 (by decide)
  have nonProp := data sortSent (Projection.weaken below sortLt.le)
  -- The universe arguments have the declared count of the inductive.
  have slotSent : ((7, cell r.cur 35 :: cell r.cur 36 :: cell r.cur 37 :: L.cols r.cur 38 21),
      (1 : F)) ∈ events :=
    h.requestAt (bus := 7) (cols := List.range' 35 24) (gate := c 0) (by decide) h.live
  have count : Γ.2.universeCount (d.slot (cell r.cur 35)) = (cell r.cur 37).val :=
    universes slotSent indSent
  have levelSent : ((6, [cell r.cur 124, cell r.cur 125, cell r.cur 126, cell r.cur 127,
      cell r.cur 128, cell r.cur 129]), (1 : F)) ∈ events :=
    h.requestAt (bus := 6) (cols := List.range' 124 6) (gate := c 0) (by decide) h.live
  have view := Arrays.view (b := .level) store.batch store.arrays levelSent
  have levelLen : (d.readLevels (cell r.cur 124)).length = (cell r.cur 128).val := by
    rw [arrayReader]
    simpa [Arrays.readLevels] using view.length
  have declared : cell r.cur 128 = cell r.cur 37 := Projection.colAt h (v := c 37) (by decide)
  have arity : (d.readLevels (cell r.cur 124)).length =
      Γ.2.universeCount (d.slot (cell r.cur 35)) := by
    rw [levelLen, declared, count]
  exact .eta_major _ _ (readExpr d traces (cell r.cur 1)) (readExpr d traces (cell r.cur 59))
    (d.slot (cell r.cur 35)) (d.slot (cell r.cur 93)) (d.readLevels (cell r.cur 124))
    (Arrays.readArray d traces (cell r.cur 117)) (Arrays.readArray d traces (cell r.cur 77))
    ⟨ctorSpine, ctorOf, indData, _, ctorData⟩ familySpine typed step projections nonProp arity

end VLean.K.Judgment.Grouped
