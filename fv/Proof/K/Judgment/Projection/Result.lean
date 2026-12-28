import Proof.K.Judgment.Projection.Cursor
import Proof.K.Judgment.Projection.Stores

/-! The two providers of `Bus::ProjResult` (88), `Rule::projection_result`.
A result row tests the sort of the family instance, requests the cursor
of the parameters and earlier fields in the matching grade, and reads the
selected field type as the domain of the remaining Pi. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store ReadsInst)
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit

/-- AIR 159, `result-data`. The columns are `S` 1, `T` 10, `args` 19, slot
`c` 26, `cursor` 50, `family` 59, `l` 68, `np` 75, `sort` 78, `t` 87, `x` 96,
the rank 105 and the premise ranks 110, 116 and 119. -/
def resultData : Member where
  air := 159
  mult := 122
  message := [c 26, c 96, c 59, c 87, c 19, c 75, c 10, c 105]
  reqs := sortReqs 59 1 78 68 113 115 105 110 116 false ++
    [.split (c 0) (c 105) 106 107, Rule.smaller 105 119,
     Rule.record 50, equalWhen 0 51 (litE 6), equalWhen 0 52 (c 10)]
  sends := [⟨87, [c 26, c 96, c 75, litE 0, c 87, c 19, c 50, c 119], c 0, 1⟩]

/-- AIR 160, `result-proof`. The columns are `S` 1, `S_field` 10, `T` 19,
`args` 28, slot `c` 35, `cursor` 59, `family` 68, `l` 77, `l_field` 84, `np`
91, `sort` 94, `sort_field` 103, `t` 112, `x` 121, the rank 130 and the
premise ranks 135, 141, 144, 147 and 153. -/
def resultProof : Member where
  air := 160
  mult := 156
  message := [c 35, c 121, c 68, c 112, c 28, c 91, c 19, c 130]
  reqs := sortReqs 68 1 94 77 138 140 130 135 141 true ++
    sortReqs 19 10 103 84 150 152 130 147 153 true ++
    [.split (c 0) (c 130) 131 132, Rule.smaller 130 144,
     Rule.record 59, equalWhen 0 60 (litE 6), equalWhen 0 61 (c 19)]
  sends := [⟨87, [c 35, c 121, c 91, litE 1, c 112, c 28, c 59, c 144], c 0, 1⟩]

def results : List Member := [resultData, resultProof]

/-- The two result rows are the only providers of bus 88, together with
the inventory of the cursor bus that they request. -/
def checkResult (key : OracleCircuit) : Bool :=
  checkMembers key 88 results && checkCursor key

#guard Generated.candidateCircuit.any checkResult

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {message : List F}

private theorem readData (store : Store key params pvs heights traces events d)
    (inventory : checkCursor key = true) (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (cursors : ReadsCursor key params pvs traces events d Γ)
    (h : Received params events resultData message r)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur 105).val) :
    ProjectionRows.Result (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot (cell r.cur 26))
      (readExpr d traces (cell r.cur 96)) (readExpr d traces (cell r.cur 59))
      (readExpr d traces (cell r.cur 87)) (Arrays.readArray d traces (cell r.cur 19))
      (cell r.cur 75).val (readExpr d traces (cell r.cur 10)) := by
  have checked := h.checked
  have own := checked.splitAt (gate := c 0) (value := c 105) (lo := 106) (hi := 107)
    (by decide) checked.live
  have sort := sortFlag checked store routing levels reader (e := 59) (ty := 1) (sort := 78)
    (l := 68) (indicator := 113) (gate := 115) (parent := 105) (inferRank := 110)
    (redRank := 116) (proof := false) (fun req m => by simp [resultData, m]) own ih
  have sent : ((87, [cell r.cur 26, cell r.cur 96, cell r.cur 75, 0, cell r.cur 87,
      cell r.cur 19, cell r.cur 50, cell r.cur 119]), (1 : F)) ∈ events := by
    simpa only [emit, total, List.map_cons, List.map_nil, checked.live] using
      h.sends ⟨87, [c 26, c 96, c 75, litE 0, c 87, c 19, c 50, c 119], c 0, 1⟩ (by decide)
  have bound := (ranked_request store.batch (Bool.and_eq_true_iff.mp inventory).2 (by decide)
    (pre := [cell r.cur 26, cell r.cur 96, cell r.cur 75, 0, cell r.cur 87, cell r.cur 19,
      cell r.cur 50]) sent).1
  have lt := childLt checked own bound (by decide)
  have cursor := cursors sent (weaken ih lt.le)
  rw [piDomainAt checked store (start := 50) (domain := 10) (by decide) (by decide)
    (by decide)] at cursor
  exact .proj_result_data _ _ sort cursor

private theorem readProof (store : Store key params pvs heights traces events d)
    (inventory : checkCursor key = true) (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (cursors : ReadsCursor key params pvs traces events d Γ)
    (h : Received params events resultProof message r)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur 130).val) :
    ProjectionRows.Result (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot (cell r.cur 35))
      (readExpr d traces (cell r.cur 121)) (readExpr d traces (cell r.cur 68))
      (readExpr d traces (cell r.cur 112)) (Arrays.readArray d traces (cell r.cur 28))
      (cell r.cur 91).val (readExpr d traces (cell r.cur 19)) := by
  have checked := h.checked
  have own := checked.splitAt (gate := c 0) (value := c 130) (lo := 131) (hi := 132)
    (by decide) checked.live
  have sort := sortFlag checked store routing levels reader (e := 68) (ty := 1) (sort := 94)
    (l := 77) (indicator := 138) (gate := 140) (parent := 130) (inferRank := 135)
    (redRank := 141) (proof := true) (fun req m => by simp [resultProof, m]) own ih
  have field := sortFlag checked store routing levels reader (e := 19) (ty := 10) (sort := 103)
    (l := 84) (indicator := 150) (gate := 152) (parent := 130) (inferRank := 147)
    (redRank := 153) (proof := true) (fun req m => by simp [resultProof, m]) own ih
  have sent : ((87, [cell r.cur 35, cell r.cur 121, cell r.cur 91, 1, cell r.cur 112,
      cell r.cur 28, cell r.cur 59, cell r.cur 144]), (1 : F)) ∈ events := by
    simpa only [emit, total, List.map_cons, List.map_nil, checked.live] using
      h.sends ⟨87, [c 35, c 121, c 91, litE 1, c 112, c 28, c 59, c 144], c 0, 1⟩ (by decide)
  have bound := (ranked_request store.batch (Bool.and_eq_true_iff.mp inventory).2 (by decide)
    (pre := [cell r.cur 35, cell r.cur 121, cell r.cur 91, 1, cell r.cur 112, cell r.cur 28,
      cell r.cur 59]) sent).1
  have lt := childLt checked own bound (by decide)
  have cursor := cursors sent (weaken ih lt.le)
  rw [piDomainAt checked store (start := 59) (domain := 19) (by decide) (by decide)
    (by decide)] at cursor
  exact .proj_result_proof _ _ sort cursor field

/-- Every unit result request is a derivation of the specification's
result relation, with its judgments taken below the requested rank. -/
theorem readsProjResult (store : Store key params pvs heights traces events d)
    (inventory : checkResult key = true) (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (inst : ReadsInst d traces events) : ReadsProjResult key params pvs traces events d Γ := by
  obtain ⟨members, cursorInventory⟩ := Bool.and_eq_true_iff.mp inventory
  have cursors : ReadsCursor key params pvs traces events d Γ :=
    readsCursor store cursorInventory routing levels reader inst
  intro ind x family t args np out rank sent below
  obtain ⟨m, mem, r, received⟩ := receive store.batch (by decide) members sent
  have message := received.message
  simp only [results, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [resultData, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    exact readData store cursorInventory routing levels reader cursors received below
  · simp only [resultProof, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    exact readProof store cursorInventory routing levels reader cursors received below

end VLean.K.Judgment.Projection
