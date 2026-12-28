import Proof.K.OpenExpr.Routing

set_option autoImplicit false
namespace VLean.K.OpenExpr
open Swirl J0
local notation "c" => Swirl.Expr.cur

theorem emit_request {a : Air} {params : Array F} {r : Frame} {out events : List Event}
    {bus idCol start width : Nat}
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) (registered : request bus idCol start width ∈ a.interactions) :
    ((bus, cell r.cur idCol :: L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [request, emit, List.map_cons, List.map_map, Function.comp_def, total, live, L.cols]
    using included _ (L.row_emit accepted registered)

theorem split_difference {a : Air} {params : Array F} {r : Frame} {out events : List Event}
    {col lo hi : Nat}
    (bounds : Range.LookupBounds events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur 0 = 1)
    (splitOK : Range.splitMatches a (c 0) (difference col) (c lo) (c hi) = true) :
    (cell r.cur 10 - cell r.cur col).val < 2 ^ 28 := by
  have b := (Range.split_of_row bounds accepted included splitOK live).2
  have eq : total params r (difference col) = cell r.cur 10 - cell r.cur col := by
    simp only [difference, total]
    grind
  rwa [eq] at b

def ChildSite.id (s : ChildSite) (r : Frame) : F := cell r.cur s.idCol
def ChildSite.bound (s : ChildSite) (r : Frame) : F := cell r.cur s.boundCol
def ChildSite.digest (s : ChildSite) (r : Frame) : Digest := L.cols r.cur (s.boundCol + 1) 8

/-- All obligations exposed by a live provider before following its
recursive or external requests. The Expr fields are read in store order. -/
structure RowFacts (events : List Event) (k : Kind) (r : Frame) : Prop where
  expr : ((3, cell r.cur 1 :: L.cols r.cur 2 8), (1 : F)) ∈ events
  kind : cell r.cur 2 = ofNat k.val
  bound : (cell r.cur 10).val < 2 ^ 28
  children : ∀ s ∈ k.children, UnitRequest events (s.id r) (s.bound r) (s.digest r) ∧
    (cell r.cur 10 - s.bound r).val < 2 ^ 28
  closed : k.closed = true → cell r.cur 7 = 0 ∧
    ((29, cell r.cur 1 :: L.cols r.cur 13 8), (1 : F)) ∈ events
  owner : k.hasOwner = true →
    ((7, cell r.cur 3 :: L.cols r.cur 13 23), (1 : F)) ∈ events ∧
    ((28, cell r.cur 3 :: L.cols r.cur 38 8), (1 : F)) ∈ events ∧
    (cell r.cur 10 - cell r.cur 19).val < 2 ^ 28
  levels : k.val = 3 → ((31, cell r.cur 4 :: L.cols r.cur 46 8), (1 : F)) ∈ events

theorem ProviderRow.facts {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id bound : F} {digest : Digest}
    (provider : ProviderRow key params pvs traces events k a trace pv j out id bound digest)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events) :
    RowFacts events k (frameAt trace pv j) := by
  let r := frameAt trace pv j
  have shape := row_inventory checked provider.airAt
  simp only [Kind.checkRow, Bool.and_eq_true, List.contains_iff_mem] at shape
  have send {bus col start width : Nat} (mem : request bus col start width ∈ a.interactions) :=
    emit_request provider.accepted provider.included provider.live mem
  have equation := (row_total provider.accepted).1 (kindCheck k) (by tauto)
  simp only [kindCheck, total, provider.live, Fin.one_mul] at equation
  have kind : cell r.cur 2 = ofNat k.val := by
    by_cases zero : k.val = 0
    · simpa only [zero, ite_true, total, show ofNat 0 = 0 from rfl] using equation
    · simp only [zero, ite_false, total] at equation
      grind
  have splitOK : Range.splitMatches a (c 0) (c 10) (c 11) (c 12) = true := by tauto
  refine ⟨send (by tauto), kind, (Range.split_of_row bounds provider.accepted
    provider.included splitOK provider.live).2, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have matching := List.all_eq_true.mp (show k.children.all (ChildSite.check a) = true by tauto) s hs
    simp only [ChildSite.check, Bool.and_eq_true, List.contains_iff_mem] at matching
    refine ⟨?_, split_difference bounds provider.accepted provider.included provider.live matching.2⟩
    change ((118, cell r.cur s.idCol :: cell r.cur s.boundCol :: L.cols r.cur (s.boundCol + 1) 8),
      (1 : F)) ∈ events
    exact send matching.1
  · intro closed
    have h : (!k.closed || (a.zeros.contains (.mul (c 0) (c 7)) &&
        a.interactions.contains (request 29 1 13 8))) = true := by tauto
    simp only [closed, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨by simpa only [total, provider.live, Fin.one_mul] using
      (row_total provider.accepted).1 _ h.1, send h.2⟩
  · intro owner
    have h : (!k.hasOwner || (a.interactions.contains (request 7 3 13 23) &&
        a.interactions.contains (request 28 3 38 8) &&
        Range.splitMatches a (c 0) (difference 19) (c 36) (c 37))) = true := by tauto
    simp only [owner, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨send h.1.1, send h.1.2,
      split_difference bounds provider.accepted provider.included provider.live h.2⟩
  · intro levels
    have h : (k.val != 3 || a.interactions.contains (request 31 4 46 8)) = true := by tauto
    simp only [levels, bne_self_eq_false, Bool.false_or, List.contains_iff_mem] at h
    exact send h

end VLean.K.OpenExpr
