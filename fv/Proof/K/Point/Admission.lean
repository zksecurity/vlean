import Proof.K.Point.Opening

set_option autoImplicit false
namespace VLean.K.Point

open Swirl

/-- The theorem row's unit requests for its slot, type formation and proof
checking. Red and DefEq have count one exactly when the two term indices
differ. The prop-level field is the zero flag from the requested Level row. -/
structure TheoremAdmissionRequests (r : Frame) (events : List Event) : Prop where
  slot : ((7, L.cols r.cur 30 24), (1 : F)) ∈ events
  address : digest r 137 = digest r 46
  slotKind : cell r.cur 31 = 2
  hasValue : cell r.cur 35 = 1
  slotRank : cell r.cur 37 = cell r.cur 91
  typeCheck : ((18, [cell r.cur 33, cell r.cur 1, cell r.cur 96]), (1 : F)) ∈ events
  typeHash : ((29, cell r.cur 33 :: digest r 113), (1 : F)) ∈ events
  proofExpr : ((3, L.cols r.cur 82 9), (1 : F)) ∈ events
  proofExprIndex : cell r.cur 34 = cell r.cur 82
  proofCheck : ((18, [cell r.cur 34, cell r.cur 10, cell r.cur 161]), (1 : F)) ∈ events
  typeReduction : (cell r.cur 101 = 0 ∧ cell r.cur 1 = cell r.cur 61) ∨
    (cell r.cur 101 = 1 ∧ cell r.cur 1 ≠ cell r.cur 61 ∧
      ((20, [cell r.cur 1, cell r.cur 61, cell r.cur 102]), (1 : F)) ∈ events)
  proofConversion : (cell r.cur 166 = 0 ∧ cell r.cur 10 = cell r.cur 33) ∨
    (cell r.cur 166 = 1 ∧ cell r.cur 10 ≠ cell r.cur 33 ∧
      ((21, [cell r.cur 10, cell r.cur 33, 0, cell r.cur 167]), (1 : F)) ∈ events)
  sort : ((3, L.cols r.cur 61 9), (1 : F)) ∈ events
  sortKind : cell r.cur 62 = 2
  sortLevel : cell r.cur 63 = cell r.cur 54
  level : ((4, L.cols r.cur 54 7), (1 : F)) ∈ events
  propLevel : cell r.cur 59 = 1

private theorem optional_count {params : Array F} {r : Frame} {left right indicator inverse gate : Nat}
    (live : cell r.cur 0 = 1)
    (satisfied : ∀ e ∈ optionalZeros left right indicator inverse gate, total params r e = 0) :
    cell r.cur gate = if cell r.cur left = cell r.cur right then 0 else 1 := by
  have product := satisfied _ List.mem_cons_self
  have inverseEq := satisfied _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have count := satisfied _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [guardedZero, total, live, Fin.one_mul] at product inverseEq count
  by_cases eq : cell r.cur left = cell r.cur right
  · rw [ite_eq_left eq]
    grind
  · rw [ite_eq_right eq]
    have nonzero : cell r.cur left + cell r.cur right * (-1) ≠ 0 := by
      intro h
      apply eq
      grind
    have indicatorZero := ((babyBear_mul_eq_zero _ _).mp product).resolve_left nonzero
    grind

end VLean.K.Point

namespace VLean.K.ExportCore

open Swirl Point

/-- Recover the admission requests from the same accepted provider row.
The two Check requests carry the child ranks in columns 96 and 161. -/
theorem ProviderRow.theorem_admission_requests {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} {bus : Nat} {occurrence : F}
    {core : J0.Digest}
    (checked : Point.checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (theoremAir : route.air = 203) : TheoremAdmissionRequests r events := by
  have routeLive : cell r.cur 0 = 1 := by
    have gateCol : route.gateCol = 0 := by
      have allGates : routes.all (fun r => (r.air == 203) == false || r.gateCol == 0) = true := by decide
      have gate := List.all_eq_true.mp allGates route provider.listed
      simpa [theoremAir] using gate
    simpa [gateCol] using provider.live
  have sent (i : Nat) (request : Interaction) (required : (i, request) ∈ Point.interactions 203) :
      emit params r request ∈ events :=
    emit_checked checked airMem provider i request (theoremAir.symm ▸ required)
  have zero (e : Swirl.Expr) (required : e ∈ Point.zeros 203) : total params r e = 0 :=
    L.row_zero provider.accepted (zero_mem checked airMem ((provider.airId.trans theoremAir).symm ▸ required))
  have equalCol (col : Nat) (rhs : Swirl.Expr)
      (required : guardedZero 0 (.sub (.cur col) rhs) ∈ Point.zeros 203) :
      cell r.cur col = total params r rhs := by
    have eq := zero _ required
    simp only [guardedZero, total, routeLive, Fin.one_mul] at eq
    grind
  have red := optional_count (left := 1) (right := 61) (indicator := 99) (inverse := 100)
    (gate := 101) (params := params) routeLive fun e he =>
      zero e (List.mem_append_left _ he)
  have conv := optional_count (left := 10) (right := 33) (indicator := 164) (inverse := 165)
    (gate := 166) (params := params) routeLive fun e he =>
      zero e (List.mem_append_right _ (List.mem_append_left _ he))
  have recordSent (i bus start width : Nat)
      (required : (i, record bus start width) ∈ Point.interactions 203) :
      ((bus, L.cols r.cur start width), (1 : F)) ∈ events := by
    simpa only [emit, record, List.map_map, Function.comp_def, total, routeLive, L.cols] using
      sent i (record bus start width) required
  refine {
    slot := recordSent 3 7 30 24 (by decide)
    address := by
      apply List.map_congr_left
      intro i hi
      exact equalCol (137 + i) (.cur (46 + i))
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨i, hi, rfl⟩))))
    slotKind := equalCol 31 (.lit 2) (by decide)
    hasValue := equalCol 35 (.lit 1) (by decide)
    slotRank := equalCol 37 (.cur 91) (by decide)
    typeCheck := ?_
    typeHash := ?_
    proofExpr := recordSent 9 3 82 9 (by decide)
    proofExprIndex := equalCol 34 (.cur 82) (by decide)
    proofCheck := ?_
    typeReduction := ?_
    proofConversion := ?_
    sort := recordSent 5 3 61 9 (by decide)
    sortKind := equalCol 62 (.lit 2) (by decide)
    sortLevel := equalCol 63 (.cur 54) (by decide)
    level := recordSent 4 4 54 7 (by decide)
    propLevel := equalCol 59 (.lit 1) (by decide) }
  · simpa only [emit, total, routeLive, List.map_cons, List.map_nil] using
      sent 17 ⟨18, [.cur 33, .cur 1, .cur 96], .cur 0, 1⟩ (by decide)
  · simpa only [emit, total, routeLive, List.map_cons, Limbs.exprs, List.map_map,
      Function.comp_def, digest] using
      sent 22 ⟨29, .cur 33 :: (Limbs.row 113).exprs, .cur 0, 1⟩ (by decide)
  · simpa only [emit, total, routeLive, List.map_cons, List.map_nil] using
      sent 30 ⟨18, [.cur 34, .cur 10, .cur 161], .cur 0, 1⟩ (by decide)
  · by_cases eq : cell r.cur 1 = cell r.cur 61
    · exact .inl ⟨red.trans (ite_eq_left eq), eq⟩
    · have active := red.trans (ite_eq_right eq)
      refine .inr ⟨active, eq, ?_⟩
      simpa only [emit, total, active, List.map_cons, List.map_nil] using
        sent 20 ⟨20, [.cur 1, .cur 61, .cur 102], .cur 101, 1⟩ (by decide)
  · by_cases eq : cell r.cur 10 = cell r.cur 33
    · exact .inl ⟨conv.trans (ite_eq_left eq), eq⟩
    · have active := conv.trans (ite_eq_right eq)
      refine .inr ⟨active, eq, ?_⟩
      simpa only [emit, total, active, List.map_cons, List.map_nil] using
        sent 33 ⟨21, [.cur 10, .cur 33, .lit 0, .cur 167], .cur 166, 1⟩ (by decide)

end VLean.K.ExportCore
