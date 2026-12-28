import Proof.K.OpenExpr.Reading

/-! The slots mentioned by an imported judgment. AIR 36 reads the open
hash of its subject under the rank bound zero, and each open-expression row
bounds the final rank of the slot it reads. Hence every constant and every
projection owner in the subject has a slot record of rank zero, even if the
history contains other declarations used by the judgment's derivation. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Prior
open Swirl Expressions
local notation "c" => Swirl.Expr.cur

/-- The range check on the negated bound of the imported subject.
`Judgment.checkBoundary` covers the two operand requests but not this check. -/
def checkImportScope (key : OracleCircuit) : Bool :=
  (key.circuit.airs[36]?).any fun a =>
    Range.splitMatches a (c 0) (.mul (c 20) (.lit (-1))) (c 29) (c 30)

#guard Generated.candidateCircuit.any checkImportScope

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {P : Nat → Prop} {n : Nat}

/-- Every slot reached by an open-expression request has a final rank
within the bound of the request. -/
theorem references_of_open (batch : Batch key params pvs heights traces events)
    (rows : OpenExpr.checkInventory key = true) (owners : OpenExpr.checkOwnerInventory key = true)
    (exprs : Expressions.checkInventory key = true) (agrees : d.Agrees traces events)
    (known : ∀ {id kind arity ty value hasValue ax last : F} {tail : List F},
      ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ events →
      last.val ≤ n → P (d.slot id))
    {id bound : F} {digest : J0.Digest} (sent : OpenExpr.UnitRequest events id bound digest)
    (le : bound.val ≤ n) : TermAdmission.References P (readExpr d traces id) := by
  refine OpenExpr.request_induction batch rows exprs
    (fun id bound _ => bound.val ≤ n → TermAdmission.References P (readExpr d traces id))
    ?_ sent le
  intro k a trace pv j out id bound digest provider facts children le
  rw [provider.boundEq] at le
  have message := facts.expr
  change ((3, [cell (frameAt trace pv j).cur 1, cell (frameAt trace pv j).cur 2,
    cell (frameAt trace pv j).cur 3, cell (frameAt trace pv j).cur 4,
    cell (frameAt trace pv j).cur 5, cell (frameAt trace pv j).cur 6,
    cell (frameAt trace pv j).cur 7, cell (frameAt trace pv j).cur 8,
    cell (frameAt trace pv j).cur 9]), (1 : F)) ∈ events at message
  obtain ⟨row, read, tag, x, y, z⟩ := batch.unit_constructor exprs agrees message
  have kind : (cell row 9).val = k.val := by
    rw [tag, facts.kind]
    exact Nat.mod_eq_of_lt (by omega)
  have child {s : OpenExpr.ChildSite} (mem : s ∈ k.children) :
      TermAdmission.References P (readExpr d traces (s.id (frameAt trace pv j))) := by
    obtain ⟨_, below, ih⟩ := children s mem
    rw [provider.boundEq] at below
    exact ih (below.trans le)
  have owner (has : k.hasOwner = true) : P (d.slot (cell (frameAt trace pv j).cur 3)) :=
    known (facts.owner has).1 ((facts.owner_obligation has batch owners).trans le)
  rw [provider.idEq, read]
  simp only [construct, kind, x, y, z]
  fin_cases k
  · trivial
  · exact child (s := ⟨4, 13⟩) (by decide)
  · trivial
  · exact owner rfl
  · exact ⟨child (s := ⟨3, 13⟩) (by decide), child (s := ⟨4, 24⟩) (by decide)⟩
  · exact ⟨child (s := ⟨3, 13⟩) (by decide), child (s := ⟨4, 24⟩) (by decide)⟩
  · exact ⟨child (s := ⟨3, 13⟩) (by decide), child (s := ⟨4, 24⟩) (by decide)⟩
  · exact ⟨child (s := ⟨3, 13⟩) (by decide), child (s := ⟨4, 24⟩) (by decide),
      child (s := ⟨5, 35⟩) (by decide)⟩
  · exact ⟨owner rfl, child (s := ⟨5, 46⟩) (by decide)⟩
  · trivial
  · trivial

private theorem operand_request {a : Air} {r : Frame} {out : List Event} {id start : Nat}
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) (registered : Judgment.Layout.operand id start ∈ a.interactions) :
    OpenExpr.UnitRequest events (cell r.cur id) (cell r.cur start)
      (ExportCore.rowDigest r (start + 1)) := by
  have digest (x : ExportCore.Limbs) : x.read params r = x.exprs.map (total params r) := rfl
  have h := included _ (L.row_emit accepted registered)
  change ((118, cell r.cur id :: cell r.cur start :: ExportCore.rowDigest r (start + 1)),
    (1 : F)) ∈ events
  simpa only [emit, Judgment.Layout.operand, List.map_cons, total, live, ← digest,
    ExportCore.read_row] using h

/-- The subject of an imported Check has only slots of rank zero. -/
theorem references_of_import (batch : Batch key params pvs heights traces events)
    (scope : checkImportScope key = true) (boundary : Judgment.checkBoundary key = true)
    (rows : OpenExpr.checkInventory key = true) (owners : OpenExpr.checkOwnerInventory key = true)
    (exprs : Expressions.checkInventory key = true) (agrees : d.Agrees traces events)
    (known : ∀ {id kind arity ty value hasValue ax last : F} {tail : List F},
      ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ events →
      last.val ≤ 0 → P (d.slot id))
    {route : JudgmentRouting.Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (provider : JudgmentRouting.ProviderRow key route a params pvs traces trace pv j out events 18
      [x, y, rank])
    (selected : route.air = 36) : TermAdmission.References P (readExpr d traces x) := by
  have found : route ∈ JudgmentRouting.routes.filter (fun t => t.air == 36) :=
    List.mem_filter.mpr ⟨provider.listed, beq_iff_eq.mpr selected⟩
  change route ∈ [_] at found
  obtain rfl := List.mem_singleton.mp found
  let r := frameAt trace pv j
  have airAt : key.circuit.airs[36]? = some a := provider.airAt
  have live : cell r.cur 0 = 1 := provider.live
  obtain ⟨_, _, _, eq⟩ := provider.received
  have payload := congrArg (fun e : Event => e.1.2) eq
  change [cell r.cur 2, cell r.cur 3, 0] = [x, y, rank] at payload
  simp only [List.cons.injEq] at payload
  obtain ⟨rfl, -⟩ := payload
  have site := List.all_eq_true.mp boundary ⟨36, 1, 2, 42⟩ (by decide)
  simp only [airAt, Bool.and_eq_true] at site
  have registered : Judgment.Layout.operand 2 20 ∈ a.interactions :=
    of_decide_eq_true (List.all_eq_true.mp site.2 _ (by decide))
  have sent := operand_request provider.accepted provider.included live registered
  have small := OpenExpr.bound_of_request batch rows sent
  have split : Range.splitMatches a (c 0) (.mul (c 20) (.lit (-1))) (c 29) (c 30) = true := by
    simpa only [checkImportScope, airAt, Option.any_some] using scope
  have negated : (cell r.cur 20 * (-1)).val < 2 ^ 28 :=
    (Range.split_of_row batch.bounds provider.accepted provider.included split live).2
  have zero : (cell r.cur 20).val ≤ (0 : F).val :=
    Expressions.le28 small negated (by grind)
  exact references_of_open batch rows owners exprs agrees known sent zero

end VLean.K.AxiomSets.Prior
