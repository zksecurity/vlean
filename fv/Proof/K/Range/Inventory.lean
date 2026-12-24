import Proof.K.Range.Comparison
import Proof.K.Exports.Inventory

/-! The structural split inventory for range12 requesters, and the strict
left-count comparison on the export-node AIR. -/

set_option autoImplicit false
namespace VLean.K.Range

open Swirl EndToEnd

private structure SplitSite where
  gate : Expr
  value : Expr
  low : Expr
  high : Expr

private def splitRoot : Expr → Option SplitSite
  | .mul gate (.sub value (.add low (.mul high (.lit 65536)))) =>
    some ⟨gate, value, low, high⟩
  | .sub value (.add low (.mul high (.lit 65536))) =>
    some ⟨.lit 1, value, low, high⟩
  | _ => none

private def matchingSplits (a : Air) : List SplitSite :=
  (a.zeros.filterMap splitRoot).filter fun s => splitMatches a s.gate s.value s.low s.high

/-- Each range12 requester is the high limb of a split using the same gate.
The sole range12 provider is covered by `providersMatch`. -/
def highSplitsMatch (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    a.id == 1 ||
      let sites := matchingSplits a
      a.interactions.all fun i => i.bus != 124 ||
        sites.any fun s => i.message == [s.high] && i.count == s.gate

theorem high_split_of_inventory {key : OracleCircuit} {a : Air} {i : Interaction}
    (inventory : highSplitsMatch key = true)
    (airMem : a ∈ key.circuit.airs) (requester : a.id ≠ 1)
    (interactionMem : i ∈ a.interactions) (bus : i.bus = 124) :
    ∃ value low high, i.message = [high] ∧ splitMatches a i.count value low high = true := by
  have ha := List.all_eq_true.mp inventory a airMem
  simp only [beq_eq_false_iff_ne.mpr requester, Bool.false_or] at ha
  have hi := List.all_eq_true.mp ha i interactionMem
  simp only [bus] at hi
  obtain ⟨site, hs, hshape⟩ := List.any_eq_true.mp hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hshape
  have split := (List.mem_filter.mp hs).2
  exact ⟨site.value, site.low, site.high, hshape.1, hshape.2.symm ▸ split⟩

private def exportNodeDifference : Expr :=
  .add (.add (.lit (-1)) (.cur 2)) (.mul (.cur 3) (.lit (-1)))

/-- The active export-node row has `left_count < count`, with both counts
authenticated by their splits and the strict difference authenticated separately. -/
theorem exportNode_left_lt_count {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness} {events : List Event}
    {j : Nat} {trace : Trace} {pv : Array F}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (providers : providersMatch key = true) (routing : routingMatches key = true)
    (exports : Exports.checkInventory key = true)
    (checked : RowsChecked p seen key params w []) (noRequests : w.requests = [])
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events)
    (traceAt : w.traces[5]? = some (some trace)) (pvAt : w.publicValues[5]? = some pv)
    (hj : j < trace.size) (active : cell (frameAt trace pv j).cur 0 = 1) :
    (cell (frameAt trace pv j).cur 3).val < (cell (frameAt trace pv j).cur 2).val :=
  (strict_of_checked (left := .cur 3) (right := .cur 2) (gate := .cur 0)
    (ll := .cur 8) (lh := .cur 9) (rl := .cur 6) (rh := .cur 7)
    (diff := exportNodeDifference) (dl := .cur 12) (dh := .cur 13)
    decoded providers routing checked noRequests evaluated (Exports.inventory exports).2.2.1
    traceAt pvAt hj (by decide) (by decide) (by decide) (by decide) active).1

end VLean.K.Range
