import Proof.K.RecItem
import Proof.K.GroupedExport.Family
import Proof.K.GroupedExport.Direct
import Proof.K.GroupedExport.Nested

/-! The rows behind the rules of a recursor chain, with their positions.

`RecItem.LocalPlan` lists the rows that absorb the absolute digest of one rule.
A row that satisfies the plan is a `LocalItem`, whether or not its provider on
bus 82 has a nonzero multiplicity. The chain of states is walked back to its
head, and every absorbed digest keeps its row and its position. -/

set_option autoImplicit false
namespace VLean.K.History.RuleImport
open Swirl J0 Expressions ExportCore
open RecItem (LocalPlan localPlans LocalItem sent_of_row)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Every row of the three rule AIRs has the registers of its plans. The first
row of a direct chain reads the empty array of constructors. -/
def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    (localPlans.all fun p => a.id != p.air || p.check a) &&
    (a.id != 213 || (a.interactions.contains (GroupedExport.snocRequest 5 13 16) &&
      a.zeros.contains (.mul (c 5) (c 16))))

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {a : Air} {r : Frame} {out : List Event}

theorem plan_checked (checked : checkInventory key = true) {p : LocalPlan} (listed : p ∈ localPlans)
    (member : a ∈ key.circuit.airs) (airId : a.id = p.air) : p.check a = true := by
  have at_ := List.all_eq_true.mp checked a member
  simp only [Bool.and_eq_true] at at_
  simpa only [airId, bne_self_eq_false, Bool.false_or] using List.all_eq_true.mp at_.1 p listed

theorem empty_checked (checked : checkInventory key = true) (member : a ∈ key.circuit.airs)
    (airId : a.id = 213) : GroupedExport.snocRequest 5 13 16 ∈ a.interactions ∧
      Swirl.Expr.mul (c 5) (c 16) ∈ a.zeros := by
  have at_ := List.all_eq_true.mp checked a member
  simpa only [airId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem]
    using (Bool.and_eq_true_iff.mp at_).2

/-- A row of this evaluation absorbs `digest` as the rule at position `i` of
the recursor in the slot `recursor`. -/
def RuleRow (key : OracleCircuit) (params : Array F) (events : List Event) (recursor : F) (i : Nat)
    (digest : Digest) : Prop :=
  ∃ p a r out, p ∈ localPlans ∧ a ∈ key.circuit.airs ∧ a.id = p.air ∧ row a params r = some out ∧
    (∀ e ∈ out, e ∈ events) ∧ cell r.cur p.gate = 1 ∧ p.check a = true ∧
    cell r.cur p.recursor = recursor ∧ (total params r p.index).val = i ∧ rowDigest r p.digest = digest

/-- The row is a local item. The multiplicity of its bus 82 provider is free. -/
theorem RuleRow.localItem {recursor : F} {i : Nat} {digest : Digest}
    (h : RuleRow key params events recursor i digest)
    (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (compress : UnitCompressLogged log events)
    (functional : Functional log) :
    ∃ j : F, j.val = i ∧ LocalItem key params traces events log recursor j digest := by
  obtain ⟨p, a, r, out, listed, member, airId, accepted, included, live, checked, rfl, position, rfl⟩ := h
  have registers := checked
  simp only [LocalPlan.check, Bool.and_eq_true] at registers
  obtain ⟨prior, link⟩ := GroupedExport.step_of_row registers.1.1.1.2 accepted included live compress
  exact ⟨total params r p.index, position, p, a, r, out,
    { plan := listed
      air := member
      airId := airId
      accepted := accepted
      included := included
      live := live
      checked := checked
      slot := rfl
      position := rfl
      digestEq := rfl
      slotRecord := p.recursor_slot checked accepted included live
      prior := prior
      owner := p.chain_owner checked accepted included live
      chainIndex := p.chain_position batch arrays checked accepted included live
      link := link
      next_unique := fun _ other => functional _ other _ link rfl rfl }⟩

/-- Walk a chain back to its first message. The position of each message is
the number of rules before it, and every rule has the property `P` at its
position. -/
theorem walk {bus : Nat} (rank pos : List F → Nat) (fixed : List F → List F)
    (state : List F → Digest) (First : List F → Prop) (P : List F → Nat → Digest → Prop)
    (step : ∀ message, ((bus, message), (1 : F)) ∈ events → (First message ∧ pos message = 0) ∨
      ∃ prior rule, ((bus, prior), (1 : F)) ∈ events ∧ rank prior < rank message ∧
        fixed prior = fixed message ∧ pos message = pos prior + 1 ∧
        (⟨state prior, rule, state message⟩ : Call) ∈ log ∧ P (fixed message) (pos prior) rule)
    {message : List F} (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ origin rules, First origin ∧ fixed origin = fixed message ∧
      Absorb log (state origin) rules (state message) ∧ rules.length = pos message ∧
      ∀ i rule, rules[i]? = some rule → P (fixed message) i rule := by
  generalize size : rank message = n
  induction n using Nat.strong_induction_on generalizing message with
  | ind n ih =>
    rcases step message sent with ⟨first, zero⟩ | ⟨prior, rule, earlier, smaller, same, next, call, own⟩
    · exact ⟨message, [], first, rfl, .done, zero.symm, fun i rule at_ => by simp at at_⟩
    · obtain ⟨origin, rules, first, unchanged, chain, length, rows⟩ := ih _ (size ▸ smaller) earlier rfl
      refine ⟨origin, rules ++ [rule], first, unchanged.trans same, Literals.absorb_snoc chain call,
        by rw [List.length_append, length, next]; rfl, ?_⟩
      intro i x at_
      by_cases inside : i < rules.length
      · rw [List.getElem?_append_left inside] at at_
        exact same ▸ rows i x at_
      · rw [List.getElem?_append_right (by omega)] at at_
        have last : i - rules.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp at_).1
          simp only [List.length_singleton] at this
          omega
        rw [last] at at_
        obtain rfl : rule = x := by simpa using at_
        obtain rfl : i = pos prior := by omega
        exact own

/-- An interface digest whose rules, at their positions, have the property `P`. -/
def Ruled (log : Log) (info : Digest) (P : Nat → Digest → Prop) : Prop :=
  ∃ header name type rules, Absorb log zero (header :: name :: type :: rules) info ∧
    ∀ i rule, rules[i]? = some rule → P i rule

/-- The rules that extend a head on another row are the rules of the interface. -/
theorem ruled_of_head {r0 : Frame} {p : GroupedExport.Plan} {rules : List Digest} {info : Digest}
    {P : Nat → Digest → Prop} (head : GroupedExport.Head log events params r0 p)
    (chain : Absorb log (rowDigest r0 (p.state + 16)) rules info)
    (rows : ∀ i rule, rules[i]? = some rule → P i rule) : Ruled log info P :=
  ⟨_, _, _, rules, GroupedExport.absorb_append head.blocks chain, rows⟩

theorem Ruled.mono {info : Digest} {P Q : Nat → Digest → Prop} (h : Ruled log info P)
    (weaker : ∀ i rule, P i rule → Q i rule) : Ruled log info Q := by
  obtain ⟨header, name, type, rules, opened, rows⟩ := h
  exact ⟨header, name, type, rules, opened, fun i rule at_ => weaker i rule (rows i rule at_)⟩

end VLean.K.History.RuleImport
