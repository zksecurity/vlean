import Proof.EndToEnd.Selection.Archive
import Proof.K.History.Reuse.Terms
import Proof.K.AxiomSets.Prior.Direct
import Proof.K.AxiomSets.Prior.Staged
import Proof.K.AxiomSets.Prior.Nested
import Proof.K.AxiomSets.Direct
import Proof.K.AxiomSets.Staged
import Proof.K.AxiomSets.Nested

/-! A selected member pays for the types and equations of its whole block.
Intersect the set bound with the rank bound on the same terms. The resulting
support transfers to the block that was first admitted at the shared slot. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core Core.Families Core.Admission TermAdmission
open Core.Families.Nested (PublicBlock)
open CoreSoundness.Locality (Kept)
open K.History K.AxiomSets
open K.History.Reuse (Placed DeclaredBlock)
open K.History.Closure (keptMono MemberKept)

structure SupportChecks (key : OracleCircuit) : Prop extends Checks key where
  direct : DirectSupport.checkInventory key = true
  staged : Staged.checkInventory key = true
  relative : NestedSupport.checkBlockAxioms key = true
  publications : NestedSupport.checkPublicationSets key = true

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {Δ : Context} {b b' t : Batch key params log} {bound : List J0.Digest}
  {n : F} {p q : PublicBlock} {B : Core.Families.Block} {P Q : Nat → Prop}

def Scope (P : Nat → Prop) (p : PublicBlock) (i : Nat) : Prop :=
  P i ∨ ∃ c ∈ p.constants, c.index = i

structure BlockTerms (P : Nat → Prop) (p : PublicBlock) : Prop where
  types : ∀ c ∈ p.constants, Kept (Scope P p) c.type
  rules : ∀ r ∈ p.recursors, ∀ k ∈ r.rules, Kept (Scope P p) k.rhs

theorem scope_ordinary (i : Nat) :
    Scope P ⟨B, []⟩ i ↔ (P i ∨ ∃ e ∈ B.entries, e.constant.index = i) := by
  simp [Scope, PublicBlock.constants]

theorem ordinary_terms (kept : ∀ m ∈ B.members,
    MemberKept (fun i => P i ∨ ∃ e ∈ B.entries, e.constant.index = i) m) :
    BlockTerms P ⟨B, []⟩ := by
  constructor
  · intro c mem
    simp only [PublicBlock.constants, List.map_nil, List.append_nil] at mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    exact keptMono (fun i => (scope_ordinary i).mpr) (DirectSupport.entry_kept kept inside)
  · intro r mem k rule
    simp only [PublicBlock.recursors, List.append_nil] at mem
    obtain ⟨m, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨c, ctor, rfl⟩ := List.mem_map.mp rule
    exact keptMono (fun i => (scope_ordinary i).mpr) ((kept m inside).ctors c ctor).2

theorem BlockTerms.ordinary (terms : BlockTerms (HasType Δ) ⟨B, []⟩) :
    ∀ m ∈ B.members, MemberKept (Stage.Scope Δ B) m := by
  have move : ∀ i, Scope (HasType Δ) ⟨B, []⟩ i → Stage.Scope Δ B i :=
    fun i => (scope_ordinary i).mp
  have typed (c : Constant) (h : ∃ e ∈ B.entries, e.constant = c) : Kept (Stage.Scope Δ B) c.type :=
    keptMono move (terms.types c (List.mem_append_left _ (List.mem_map.mpr h)))
  intro m hm
  refine ⟨typed _ (Closure.formerEntry hm), typed _ (Closure.recursorEntry hm), ?_⟩
  intro c hc
  refine ⟨typed _ (Closure.ctorEntry hm hc), keptMono move ?_⟩
  exact terms.rules _ (List.mem_append_left _ (List.mem_map_of_mem hm)) _ (List.mem_map_of_mem hc)

private theorem paid {e : VLean.Expr} (past : Available b ids bound Δ n.val)
    (earlier : Kept (Scope (Prior b ids n.val) p) e) (within : Kept (Within b ids bound) e) :
    Kept (Scope (HasType Δ) p) e := by
  have h (i : Nat) (prior : Scope (Prior b ids n.val) p i) (under : Within b ids bound i) :
      Scope (HasType Δ) p i := prior.imp_left fun pr => past i pr under
  induction e <;> simp only [Kept] at *
  all_goals grind

theorem declared_terms (env : SelectionSetup key params log ids) (checks : SupportChecks key)
    (logged : SetupLogged params log) (signed : Union.EmptySigned params)
    (declared : DeclaredBlock b ids n p) (past : Available b ids bound Δ n.val)
    (inside : ∃ c ∈ p.constants, Within b ids bound c.index) :
    BlockTerms (HasType Δ) p := by
  have pkg := env.rules.packages
  have prior : BlockTerms (Prior b ids n.val) p := by
    cases declared with
    | direct s => exact ordinary_terms (direct_kept env.layout env.setup pkg checks.scope s)
    | staged row sealed =>
      exact ordinary_terms (staged_kept env.layout env.setup checks.scope pkg env.rules.providers row sealed)
    | nested row base =>
      have ⟨types, rules⟩ := nested_kept (ids := ids) env.layout env.setup pkg row base
      exact ⟨types, rules⟩
  have support : FamilySupport b ids p := by
    cases declared with
    | direct s =>
      exact direct_familySupport env.layout env.setup pkg.direct ⟨checks.sets,checks.direct⟩ logged signed s
    | staged row sealed =>
      exact Staged.family_support b ids env.layout env.setup pkg.evidence checks.sets checks.staged
        logged signed sealed
    | nested row base =>
      exact NestedSupport.nested_family_support b ids env.layout env.setup
        ⟨pkg,checks.sets,env.layout.exprSlots,checks.relative,checks.publications⟩ logged signed row base
  obtain ⟨c,hc,within⟩ := inside
  have all := support c hc within
  exact ⟨fun x hx => paid past (prior.types x hx) (all.types x hx),
    fun r hr k hk => paid past (prior.rules r hr k hk) (all.rules r hr k hk)⟩

theorem declared_rows (env : SelectionSetup key params log ids)
    (declared : DeclaredBlock b ids n p) : Placed b ids p ∧ NestedRules b ids p := by
  have checks := env.rules.packages
  have layout := env.layout
  have setup := env.setup
  cases declared with
  | direct s =>
    have rows := b.direct_rows ids layout setup checks s
    exact ⟨rows.2.2.2,rows.2.2.1.nested⟩
  | staged row sealed =>
    have rows := b.staged_rows ids layout setup checks row sealed
    exact ⟨rows.2.2.2,rows.2.2.1.nested⟩
  | nested row base =>
    have counts : b.CountsRules := b.countsRules layout setup checks.recFields checks.contributions
    have e := b.nested_evidence ids layout setup checks.parents row base checks.interfaces
      checks.nested.arities
    have f := b.nested_fields ids layout setup checks.parents row base checks.interfaces
      checks.nested.arities checks.dataFields checks.recFields checks.nested.certificate.formation.gates
      checks.nested.certificate.formation.members.members
    have t := b.nested_rules ids layout setup checks.parents row base checks.interfaces
      checks.contributions counts
    obtain ⟨ls, slots⟩ := b.nested_reuse ids layout setup checks.parents row base checks.recursorNames
      checks.nested.members.spans
    exact ⟨⟨.nested e f ls t, slots⟩, t⟩

theorem BlockTerms.transfer (env : SelectionSetup key params log ids) (terms : BlockTerms P p)
    (left : Placed b ids p) (rules : NestedRules b ids p)
    (right : Placed b' ids q) (rules' : NestedRules t ids q)
    (shared : ∃ c ∈ p.constants, ∃ d ∈ q.constants, c.index = d.index) : BlockTerms P q := by
  have move : ∀ i, Scope P p i → Scope P q i := by
    rintro i (old | ⟨c, mem, rfl⟩)
    · exact .inl old
    obtain ⟨d,hd,eq⟩ := left.shape.overlap_of_addressed right.shape env.setup.good env.setup.functional
      left.slots.addressed right.slots.addressed shared c mem
    exact .inr ⟨d,hd,eq.symm⟩
  obtain ⟨c,hc,d,hd,eq⟩ := shared
  obtain ⟨types, rules⟩ := right.terms env.layout env.setup env.rules.packages left rules' rules
    ⟨d,hd,c,hc,eq.symm⟩
  constructor
  · intro x hx
    obtain ⟨y,hy,_,same⟩ := types x hx
    rw [same]
    exact keptMono move (terms.types y hy)
  · intro r hr k hk
    obtain ⟨s,hs,_,same⟩ := rules r hr
    exact keptMono move (terms.rules s hs k (same ▸ hk))

end VLean.EndToEnd.Selection
