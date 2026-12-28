import Proof.K.Nested.Typing.Scope
import Proof.K.Nested.Typing.Source

/-! The declaration and literal leaves of the typing rules: the unit
`NpViewAny`, `NpViewDefn` and `NpLit` requests of one certificate, answered
from the View providers at the view of any bundle.

A request may be answered at an earlier level than the one that reads it.
Views only grow, so its entry is the entry of the reading view. -/

set_option autoImplicit false
namespace VLean.K.Nested.Typing
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)

/-- The finite source list covers the requests of this certificate. Its
selection is a choice of the certificate, not a circuit fact. An alias and
the definition with the same value have the same record. -/
structure SourceRequests (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) {before : Context} {groups : List SourceGroup} (src : Sources before groups) :
    Prop where
  types : View.SourceSelection events d block first src
  definitions : ∀ {lvl i u ty value : F},
    ((243, [block, first, lvl, i, u, ty, value]), (1 : F)) ∈ events →
    View.SourceDefinition before groups (d.slot i) u.val (readExpr d traces ty) (readExpr d traces value) →
    (SourceEntry.definition (d.slot i) u.val (readExpr d traces ty) (readExpr d traces value)).record ∈
      src.environment.consts

/-- What the View providers of one certificate `(block, first)` read outside
their own family: the declaration history before the block, the reserved
literal slots, the header and entry tables, and the chosen source list. None
of these mentions a nested judgment, and none constrains a slot that `before`
does not hold. -/
structure ViewFacts (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (block first : F)
    {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) (w : RelaxedWitness) : Prop where
  history : View.Prefix key params pvs traces events d before first.val
  values : Judgment.Delta.ReadsConstValue key params pvs traces events d before first.val
  slots : DefinitionSlots events d before
  literals : Judgment.LiteralTyping.Reads params d before.1 traces events
  tables : View.BlockTables events d traces block first p w
  requests : SourceRequests events d traces block first src

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {p : PublicBlock} {w : RelaxedWitness} {block first : F}

private theorem introView_cap (s : Nat) :
    View.introView src p w (min s 3) = View.introView src p w s := by
  match s with
  | 0 | 1 | 2 => rfl
  | s+3 => rw [Nat.min_eq_right (by omega)]; rfl

/-- An entry of a level below 4 is the entry of every view that may read it. -/
theorem lookup_at {lvl s : Nat} {name : ConLeche.Name} {ci : ConLeche.ConstantInfo}
    (small : lvl < 4) (le : lvl ≤ s) (found : (View.introView src p w lvl).find? name = some ci) :
    (View.introView src p w s).find? name = some ci := by
  rw [← introView_cap]
  exact View.view_lookup_later src p w (by omega) (by omega) found

/-- A unit `NpViewAny` request, at any view that may read its level. -/
theorem viewAny_at (store : Store key params pvs heights traces events d)
    (checked : View.checkInventory key = true)
    (facts : ViewFacts key params pvs traces events d block first src p w) (scope : BlockScope before p)
    {s : Nat} (generated : 3 ≤ s → GeneratedScope p w) {lvl slot arity ty : F}
    (sent : ((240, [block, first, lvl, slot, arity, ty]), (1 : F)) ∈ events) (le : lvl.val ≤ s) :
    ∃ ci, (View.introView src p w s).find? (indexNames.constant (d.slot slot)) = some ci ∧
      ci.toConstantVal.levelParams.length = arity.val ∧ ci.toConstantVal.levelParams.Nodup ∧
      ci.toConstantVal.type = encode ci.toConstantVal.levelParams (readExpr d traces ty) ∧
      Core.exprLpb (readExpr d traces ty) ≤ arity.val := by
  obtain ⟨small, ci, found, len, type⟩ := viewAny_of_history store checked facts.history
    facts.requests.types facts.tables (view_names_nodup scope) sent
  have here := lookup_at small le found
  have declared := view_declared scope generated (List.mem_of_find?_eq_some here)
  exact ⟨ci, here, len, declared.distinct, type,
    len ▸ bounded_of_defined declared.named (type ▸ declared.covered)⟩

/-- A unit `NpViewDefn` request. Only the source list holds definitions. -/
theorem viewDefn_at (store : Store key params pvs heights traces events d)
    (checked : View.checkInventory key = true) (ranks : Judgment.Delta.checkValueProviders key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    (facts : ViewFacts key params pvs traces events d block first src p w) (s : Nat)
    {lvl slot arity ty value : F}
    (sent : ((243, [block, first, lvl, slot, arity, ty, value]), (1 : F)) ∈ events) :
    ∃ (cv : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint),
      (View.introView src p w s).find? (indexNames.constant (d.slot slot)) =
        some (.defnInfo cv (encode cv.levelParams (readExpr d traces value)) hint) ∧
      cv.levelParams.length = arity.val ∧ cv.type = encode cv.levelParams (readExpr d traces ty) ∧
      Core.exprLpb (readExpr d traces value) ≤ arity.val := by
  obtain ⟨_, decoded⟩ := viewDefn_of_history store checked ranks facts.history facts.values
    facts.slots reader groups sent
  have listed := facts.requests.definitions sent decoded
  have found := View.sourceDefn_lookup decoded
    (fun target sort arity type body _ => by
      rw [arity, type, body] at listed
      exact listed)
    (fun _ => listed)
  refine ⟨_, _, lookup_at (lvl := 0) (by decide) (Nat.zero_le _) found, formals_length _, rfl, ?_⟩
  rcases decoded with ⟨_, _, _, _, body, _⟩ | valid
  · rw [body]
    exact Nat.zero_le _
  · exact valid.2.2.1.2.2

/-- A unit `NpLit(0, slot)` request: the reserved `Nat` with its constructors. -/
theorem natSlot_at (store : Store key params pvs heights traces events d)
    (checked : View.checkInventory key = true)
    (facts : ViewFacts key params pvs traces events d block first src p w) {slot : F}
    (sent : ((248, [block, first, 0, slot]), (1 : F)) ∈ events) :
    ∃ ty rank, before.1.natAddress (d.slot slot) = true ∧
      before.1.constType (d.slot slot) 0 ty rank ∧ NatSlots before.1 := by
  obtain ⟨⟨ty, rank, _, stored⟩, role⟩ := View.lit_of_request store checked facts.history
    facts.literals.nat facts.literals.ctors facts.literals.strings facts.literals.types sent
  rcases role with ⟨_, address, support⟩ | ⟨kind, _⟩
  · exact ⟨ty, rank, address, stored, support⟩
  · exact absurd kind (by decide)

/-- A unit `NpLit(1, slot)` request: the reserved `String` and its package. -/
theorem stringSlot_at (store : Store key params pvs heights traces events d)
    (checked : View.checkInventory key = true)
    (facts : ViewFacts key params pvs traces events d block first src p w) {slot : F}
    (sent : ((248, [block, first, 1, slot]), (1 : F)) ∈ events) :
    ∃ ty rank, before.1.stringAddress (d.slot slot) = some .stringType ∧
      before.1.constType (d.slot slot) 0 ty rank ∧ StringSlots before.1 := by
  obtain ⟨⟨ty, rank, _, stored⟩, role⟩ := View.lit_of_request store checked facts.history
    facts.literals.nat facts.literals.ctors facts.literals.strings facts.literals.types sent
  rcases role with ⟨kind, _⟩ | ⟨_, address, support⟩
  · exact absurd kind (by decide)
  · exact ⟨ty, rank, address, stored, support⟩

end VLean.K.Nested.Typing
