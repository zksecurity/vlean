import Proof.K.OpenExpr.Descent
import Proof.K.OpenExpr.Hash
import Proof.K.OpenExpr.Owner
import Proof.K.Judgment.Import

/-! Interpretation of the OpenExprHash part of a candidate K batch.
The tree follows the ordered Expr children. Leaf hashes and the records
for declaration owners, addresses and level lists are exposed as requests. -/

set_option autoImplicit false
namespace VLean.K.OpenExpr
open Swirl J0

/-- Prove a property of all unit bus 118 requests from the live provider
step and the property of its children. The induction measure is the
natural value of the Expr id, independent of declaration bounds. -/
theorem request_induction {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (P : F → F → Digest → Prop)
    (step : ∀ {k a trace pv j out id bound digest},
      ProviderRow key params pvs traces events k a trace pv j out id bound digest →
      RowFacts events k (frameAt trace pv j) →
      (∀ s ∈ k.children, let r := frameAt trace pv j
        (s.id r).val < id.val ∧ (s.bound r).val ≤ bound.val ∧ P (s.id r) (s.bound r) (s.digest r)) →
      P id bound digest)
    {id bound : F} {digest : Digest} (sent : UnitRequest events id bound digest) :
    P id bound digest := by
  induction rank : id.val using Nat.strong_induction_on generalizing id bound digest with
  | ind n ih =>
    obtain ⟨_, _, trace, pv, j, _, provider⟩ := provider_of_request batch checked sent
    have facts := provider.facts checked batch.bounds
    apply step provider facts
    intro s mem
    obtain ⟨child, smaller, le⟩ := facts.child_obligation mem batch checked exprChecked
    rw [← provider.idEq] at smaller
    rw [← provider.boundEq] at le
    exact ⟨smaller, le, ih _ (rank ▸ smaller) child rfl⟩

/-- A closed bridge uses its exact ExprHash request. The remaining
constructors use their logged tagged compression chain. -/
def HashEquation (log : Log) (k : Kind) (r : Frame) (digest : Digest) : Prop :=
  match k.hashPlan with
  | none => digest = L.cols r.cur 13 8
  | some p => Absorb log zero (p.header r :: p.payload r) digest

/-- A finite derivation of the open digest, with external requests in
`RowFacts` and strict descent and bound monotonicity on every recursive edge. -/
inductive Meaning (log : Log) (events : List Event) : F → F → Digest → Prop where
  | node {k : Kind} {r : Frame} {digest : Digest} :
      RowFacts events k r → HashEquation log k r digest →
      (k.hasOwner = true → (cell r.cur 19).val ≤ (cell r.cur 10).val) →
      (∀ s ∈ k.children, (s.id r).val < (cell r.cur 1).val) →
      (∀ s ∈ k.children, (s.bound r).val ≤ (cell r.cur 10).val) →
      (∀ s ∈ k.children, Meaning log events (s.id r) (s.bound r) (s.digest r)) →
      Meaning log events (cell r.cur 1) (cell r.cur 10) digest

theorem meaning_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {log : Log} {id bound : F} {digest : Digest}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (hashChecked : checkHashInventory key = true) (ownersChecked : checkOwnerInventory key = true)
    (seeds : Seeds params log) (compress : UnitCompressLogged log events)
    (sent : UnitRequest events id bound digest) : Meaning log events id bound digest := by
  apply request_induction batch checked exprChecked (Meaning log events) _ sent
  intro k a trace pv j out id bound digest provider facts children
  have equation : HashEquation log k (frameAt trace pv j) digest := by
    unfold HashEquation
    split
    · rename_i plan
      have output : k.output = 13 := by
        fin_cases k <;> first | rfl | contradiction
      rw [provider.digestEq, output]
    · rename_i p plan
      exact provider.hash hashChecked plan seeds compress
  rw [provider.idEq, provider.boundEq] at children ⊢
  exact .node facts equation (fun h => facts.owner_obligation h batch ownersChecked)
    (fun s hs => (children s hs).1)
    (fun s hs => (children s hs).2.1) (fun s hs => (children s hs).2.2)

/-- Both sides of an opening carry the same inductive obligations, for
either an import or an export layout. -/
theorem meanings_of_operands {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {log : Log} {b : Judgment.Layout} {r : Frame}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (hashChecked : checkHashInventory key = true) (ownersChecked : checkOwnerInventory key = true)
    (seeds : Seeds params log) (compress : UnitCompressLogged log events)
    (operands : b.Operands r events) :
    Meaning log events (cell r.cur b.left) (cell r.cur (b.left + 18))
      (ExportCore.rowDigest r (b.left + 19)) ∧
    Meaning log events (cell r.cur (b.left + 1)) (cell r.cur (b.left + 29))
      (ExportCore.rowDigest r (b.left + 30)) :=
  ⟨meaning_of_request batch checked exprChecked hashChecked ownersChecked seeds compress operands.1,
    meaning_of_request batch checked exprChecked hashChecked ownersChecked seeds compress operands.2⟩

/-- Preserve the prior valid entry and its opening while replacing the
import's two unit requests with their finite derivations. -/
theorem meanings_of_imported {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {log : Log} {valid : Entry → Prop} {kind : Nat} {x y : F}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (hashChecked : checkHashInventory key = true) (ownersChecked : checkOwnerInventory key = true)
    (seeds : Seeds params log) (compress : UnitCompressLogged log events)
    (imported : Judgment.Imported log valid events kind x y) :
    ∃ (e : Entry) (left right : Digest) (lx ly : F),
      valid e ∧ Hash log 73 [] e.info ∧ Judgment.Opens log kind left right e.address ∧
      Meaning log events x lx left ∧ Meaning log events y ly right := by
  obtain ⟨e, left, right, lx, ly, backed, info, opens, leftReq, rightReq⟩ := imported
  exact ⟨e, left, right, lx, ly, backed, info, opens,
    meaning_of_request batch checked exprChecked hashChecked ownersChecked seeds compress leftReq,
    meaning_of_request batch checked exprChecked hashChecked ownersChecked seeds compress rightReq⟩

end VLean.K.OpenExpr
