import Proof.K.Point.Admission
import Proof.K.Ranks.Provider

/-! Strict natural rank descent at the theorem admission row (AIR 203). -/

set_option autoImplicit false
namespace VLean.K.Ranks

open Swirl

/-- The rank in the admission's Admitted conclusion and AdmissionSpan request. -/
def parentRank (r : Frame) : F := cell r.cur 91

private def parentCol : Swirl.Expr := .cur 91

private def positiveDiff : Swirl.Expr := .add (.lit (-1)) parentCol

private def childDiff (rankCol : Nat) : Swirl.Expr :=
  .add positiveDiff (.mul (.cur rankCol) (.lit (-1)))

private def slotRankEq : Swirl.Expr := .mul (.cur 0) (.sub (.cur 37) parentCol)

private def admissionMatches (a : Air) : Bool :=
  a.zeros.contains slotRankEq &&
  decide (a.interactions[42]? = some ⟨26, [.cur 30, parentCol], .neg (.cur 214), 0⟩) &&
  Range.splitMatches a (.cur 0) parentCol (.cur 92) (.cur 93) &&
  Range.splitMatches a (.cur 0) positiveDiff (.cur 94) (.cur 95) &&
  Range.splitMatches a (.cur 0) (childDiff 96) (.cur 97) (.cur 98) &&
  Range.splitMatches a (.cur 0) (childDiff 161) (.cur 162) (.cur 163) &&
  Range.splitMatches a (.cur 101) (childDiff 102) (.cur 103) (.cur 104) &&
  Range.splitMatches a (.cur 166) (childDiff 167) (.cur 168) (.cur 169)

/-- Check the parent rank, its slot binding, and each guarded difference split. -/
def checkAdmissionInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.any (fun a => a.id == 203) &&
    key.circuit.airs.all (fun a => a.id != 203 || admissionMatches a)

/-- The four matched providers needed by a theorem admission. Reduction and
conversion require a provider only when their request count is one. -/
structure TheoremAdmissionProviders (key : OracleCircuit) (params : Array F)
    (r : Frame) (events : List Event) : Prop where
  typeCheck : MatchedProvider key params events 18 [cell r.cur 33, cell r.cur 1, cell r.cur 96]
  proofCheck : MatchedProvider key params events 18 [cell r.cur 34, cell r.cur 10, cell r.cur 161]
  typeReduction : cell r.cur 101 = 1 →
    MatchedProvider key params events 20 [cell r.cur 1, cell r.cur 61, cell r.cur 102]
  proofConversion : cell r.cur 166 = 1 →
    MatchedProvider key params events 21 [cell r.cur 10, cell r.cur 33, 0, cell r.cur 167]

/-- Every active child rank descends in Nat from the same admission rank. -/
structure TheoremAdmissionRankDescent (r : Frame) : Prop where
  slotRank : cell r.cur 37 = parentRank r
  parentPositive : 0 < (parentRank r).val
  parentBound : (parentRank r).val < 2 ^ 28
  typeCheck : (cell r.cur 96).val < (parentRank r).val
  proofCheck : (cell r.cur 161).val < (parentRank r).val
  typeReduction : cell r.cur 101 = 1 → (cell r.cur 102).val < (parentRank r).val
  proofConversion : cell r.cur 166 = 1 → (cell r.cur 167).val < (parentRank r).val

private theorem child_lt {a : Air} {params : Array F} {r : Frame} {out events : List Event}
    {gate low high : Swirl.Expr} {rankCol : Nat}
    (bounds : Range.LookupBounds events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events)
    (splitOK : Range.splitMatches a gate (childDiff rankCol) low high = true)
    (active : total params r gate = 1)
    (rankBound : (cell r.cur rankCol).val < 2 ^ 28)
    (parentBound : (parentRank r).val < 2 ^ 28) :
    (cell r.cur rankCol).val < (parentRank r).val :=
  (Range.lt28 rankBound parentBound (Range.split_of_row bounds accepted included splitOK active).2
    (Range.strictDifferenceMatches_sound
      (diff := childDiff rankCol) (left := .cur rankCol) (right := parentCol)
      (by simp [Range.strictDifferenceMatches, childDiff, positiveDiff]))).1

/-- The arithmetic interface. The child bounds may come from any checked
provider row of the corresponding messages in the same execution. -/
theorem descent_of_row {key : OracleCircuit} {a : Air} {params : Array F} {r : Frame}
    {out events : List Event}
    (inventory : checkAdmissionInventory key = true) (airMem : a ∈ key.circuit.airs)
    (theoremAir : a.id = 203) (bounds : Range.LookupBounds events)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1)
    (typeBound : (cell r.cur 96).val < 2 ^ 28)
    (proofBound : (cell r.cur 161).val < 2 ^ 28)
    (redBound : cell r.cur 101 = 1 → (cell r.cur 102).val < 2 ^ 28)
    (defEqBound : cell r.cur 166 = 1 → (cell r.cur 167).val < 2 ^ 28) :
    TheoremAdmissionRankDescent r := by
  have shape := List.all_eq_true.mp (Bool.and_eq_true_iff.mp inventory).2 a airMem
  simp only [theoremAir, bne_self_eq_false, Bool.false_or, admissionMatches, Bool.and_eq_true,
    List.contains_iff_mem] at shape
  obtain ⟨⟨⟨⟨⟨⟨⟨slotEq, _⟩, rankSplit⟩, posSplit⟩, typeSplit⟩, proofSplit⟩, redSplit⟩,
    defEqSplit⟩ := shape
  have parentBound : (parentRank r).val < 2 ^ 28 :=
    (Range.split_of_row bounds accepted included rankSplit live).2
  have posEquation : total params r positiveDiff = parentRank r - (0 : F) - 1 := by
    simp only [positiveDiff, parentCol, parentRank, total]
    grind
  have positive := Range.lt28 (show (0 : F).val < 2 ^ 28 by decide) parentBound
    (Range.split_of_row bounds accepted included posSplit live).2 posEquation
  have slot := (row_total accepted).1 _ slotEq
  simp only [slotRankEq, parentCol, total, live, Fin.one_mul] at slot
  have slotRank : cell r.cur 37 = parentRank r := by
    unfold parentRank
    grind
  exact {
    slotRank, parentPositive := positive.1, parentBound
    typeCheck := child_lt bounds accepted included typeSplit live typeBound parentBound
    proofCheck := child_lt bounds accepted included proofSplit live proofBound parentBound
    typeReduction := fun on => child_lt bounds accepted included redSplit on (redBound on) parentBound
    proofConversion := fun on => child_lt bounds accepted included defEqSplit on (defEqBound on) parentBound }

#guard Generated.candidateCircuit.any checkAdmissionInventory

#print axioms descent_of_row

end VLean.K.Ranks

namespace VLean.K.ExportCore

open Swirl Point Ranks

/-- Compose the admission requests, their actual provider rows and the range
bounds for the execution. The optional premises use the gates certified by
`theorem_admission_requests`. -/
theorem ProviderRow.theorem_admission_rank_descent {key : OracleCircuit} {route : Route}
    {a : Air} {params : Array F} {r : Frame} {out events : List Event} {bus : Nat}
    {occurrence : F} {core : J0.Digest}
    (requestsInventory : Point.checkInventory key = true)
    (admissionInventory : checkAdmissionInventory key = true)
    (providerInventory : checkProviderInventory key = true)
    (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (theoremAir : route.air = 203) (bounds : Range.LookupBounds events)
    (children : TheoremAdmissionProviders key params r events) :
    TheoremAdmissionRequests r events ∧ TheoremAdmissionRankDescent r := by
  have gateCol : route.gateCol = 0 := by
    have gates : routes.all (fun entry => (entry.air != 203) || entry.gateCol == 0) = true := by decide
    simpa [theoremAir] using List.all_eq_true.mp gates route provider.listed
  have live : cell r.cur 0 = 1 := by simpa [gateCol] using provider.live
  exact ⟨provider.theorem_admission_requests requestsInventory airMem theoremAir,
    descent_of_row admissionInventory airMem (provider.airId.trans theoremAir) bounds
      provider.accepted provider.included live
      (MatchedProvider.rank_lt (pre := [cell r.cur 33, cell r.cur 1])
        providerInventory (by decide) bounds children.typeCheck)
      (MatchedProvider.rank_lt (pre := [cell r.cur 34, cell r.cur 10])
        providerInventory (by decide) bounds children.proofCheck)
      (fun on => MatchedProvider.rank_lt (pre := [cell r.cur 1, cell r.cur 61])
        providerInventory (by decide) bounds (children.typeReduction on))
      (fun on => MatchedProvider.rank_lt (pre := [cell r.cur 10, cell r.cur 33, 0])
        providerInventory (by decide) bounds (children.proofConversion on))⟩

#print axioms ProviderRow.theorem_admission_rank_descent

end VLean.K.ExportCore
