import Proof.K.Nested.Apart.Leaves

/-! NpApartPair, NpApartHeads and NpHeadData (buses 329, 330 and 331). -/

set_option autoImplicit false
namespace VLean.K.Nested.Apart
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {H : Header} {digest : ConLeche.Literal → List F}
  {block first : F}

/-- An inference request of a selected row at bundle 2. -/
private theorem infer_at (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (reads : Reads events d traces block first B H) {h depth e ty : F}
    (sent : Unit events 253 [block, first, 2, h, depth, e, ty]) :
    InferAt B.source B.stage B.params B.view depth.val (readE B d traces e) (readE B d traces ty) :=
  Infer.npInfer_of_request store checks.infer checks.inferRows reads.infer sent

theorem npHeadData_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkHeadData key = true)
    (reads : Reads events d traces block first B H) {depth x : F}
    (sent : Unit events 331 [block, first, depth, x]) :
    ApartHeadData B.source B.stage B.params B.view depth.val (readE B d traces x) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 331 ≠ 2) sent
  simp only [headDataMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  obtain rfl := among
  change [_, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
  have typed : Infer.InferMeaning B d traces (cell r.cur 125) (cell r.cur 162) (cell r.cur 146) := infer_at store checks reads
    (live.request (bus := 253) (message := [c 118, c 128, k 2, c 131, c 125, c 162, c 146]) (by decide))
  have sorted : Infer.InferMeaning B d traces (cell r.cur 125) (cell r.cur 146) (cell r.cur 137) := infer_at store checks reads
    (live.request (bus := 253) (message := [c 118, c 128, k 2, c 134, c 125, c 146, c 137]) (by decide))
  have sort := Infer.sort_at B.names store live (start := 137) (by decide) (by decide)
  have field : cell r.cur 139 = cell r.cur 155 := live.column (col := 139) (rhs := c 155) (by decide)
  have zero : Levels.read traces (cell r.cur 171) = .zero := (LevelMax.record store.batch checks.infer.levels
    (live.request (bus := 4) (message := (List.range' 171 7).map c) (by decide))).shape.isZero
    (live.poly (e := c 172) (by decide))
  have comparison : Substitution.levelResultCode
      ((level B.names (Levels.read traces (cell r.cur 155))).isEquiv
        (level B.names (Levels.read traces (cell r.cur 171)))) = 1 := equiv_of_request store checks
    (live.request (bus := 214) (message := [c 155, c 171, k 1]) (by decide))
  rw [zero] at comparison
  change readE B d traces (cell r.cur 137) = _ at sort
  unfold Infer.InferMeaning at sorted
  rw [sort, field] at sorted
  exact ⟨_, _, typed, reads.endsSort (live.request (bus := 262) (message := [c 146, k 1]) (by decide)),
    sorted, code_eq_one comparison⟩

theorem npApartPair_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkPair key = true) (inert : checkInert key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest)
    {depth x y : F} (sent : Unit events 329 [block, first, depth, x, y]) :
    ApartPairAt B.source B.stage B.params B.view depth.val (readE B d traces x) (readE B d traces y) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 329 ≠ 2) sent
  simp only [pairMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
    have left := npApartInert_of_request store inert reads
      (live.request (bus := 333) (message := [c 118, c 128, c 155]) (by decide))
    have right := npApartInert_of_request store inert reads
      (live.request (bus := 333) (message := [c 118, c 128, c 164]) (by decide))
    have different := neq_of_request store checks ident
      (live.request (bus := 193) (message := [c 155, c 164]) (by decide))
    have leftTyped : Infer.InferMeaning B d traces (cell r.cur 125) (cell r.cur 155) (cell r.cur 137) := infer_at store checks reads
      (live.request (bus := 253) (message := [c 118, c 128, k 2, c 131, c 125, c 155, c 137]) (by decide))
    have rightTyped : Infer.InferMeaning B d traces (cell r.cur 125) (cell r.cur 164) (cell r.cur 146) := infer_at store checks reads
      (live.request (bus := 253) (message := [c 118, c 128, k 2, c 134, c 125, c 164, c 146]) (by decide))
    have leftSort := Infer.sort_at B.names store live (start := 137) (by decide) (by decide)
    have rightSort := Infer.sort_at B.names store live (start := 146) (by decide) (by decide)
    unfold Infer.InferMeaning at leftTyped rightTyped
    change readE B d traces (cell r.cur 137) = _ at leftSort
    change readE B d traces (cell r.cur 146) = _ at rightSort
    rw [leftSort] at leftTyped
    rw [rightSort] at rightTyped
    refine ⟨left, right, different, ⟨_, leftTyped⟩, ⟨_, rightTyped⟩, Bool.or_eq_true_iff.mpr ?_⟩
  · exact .inl (reads.nonProof
      (live.request (bus := 261) (message := [c 118, c 128, k 2, c 155, k 1]) (by decide)))
  · exact .inr (reads.nonProof
      (live.request (bus := 261) (message := [c 118, c 128, k 2, c 164, k 1]) (by decide)))

theorem npApartHeads_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkHeads key = true) (inert : checkInert key = true)
    (direct : checkDirect key = true) (data : checkHeadData key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest)
    {depth x y : F} (sent : Unit events 330 [block, first, depth, x, y]) :
    ApartHeadsAt B.source B.stage B.params B.view depth.val (readE B d traces x) (readE B d traces y) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 330 ≠ 2) sent
  simp only [headsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
    refine ⟨npApartInert_of_request store inert reads
        (live.request (bus := 333) (message := [c 118, c 128, c 131]) (by decide)),
      npApartInert_of_request store inert reads
        (live.request (bus := 333) (message := [c 118, c 128, c 140]) (by decide)),
      neq_of_request store checks ident
        (live.request (bus := 193) (message := [c 131, c 140]) (by decide)),
      npDirect_of_request store checks direct ident.slots
        (live.request (bus := 332) (message := [c 131, c 140]) (by decide)),
      Bool.or_eq_true_iff.mpr ?_,
      npHeadData_of_request store checks data reads
        (live.request (bus := 331) (message := [c 118, c 128, c 125, c 131]) (by decide)),
      npHeadData_of_request store checks data reads
        (live.request (bus := 331) (message := [c 118, c 128, c 125, c 140]) (by decide))⟩
  · exact .inl (reads.nonProof
      (live.request (bus := 261) (message := [c 118, c 128, k 2, c 131, k 1]) (by decide)))
  · exact .inr (reads.nonProof
      (live.request (bus := 261) (message := [c 118, c 128, k 2, c 140, k 1]) (by decide)))

end VLean.K.Nested.Apart
