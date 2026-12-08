import Proof.Families.NestedRoseRawAdmission
import Proof.Families.NestedBoxChain
import Proof.Families.NestedMutualChain

/-!
# The public nested witnesses as admitted histories

Each history is built from empty on the raw admission arm: the admitted `UserList` family, then the nested block
with its raw certificate (`*_certificate_extension`), its fresh names and its unprotected constants. The
`Box`-nested block's history goes through the history of `Box`, so its second step's `previous` is the real
admission of `[nested Box, family UserList]`.

No history here has a point declaration, so each is `StandardAxiomsOnly`. The observations pin, for later
trusted challenges, the block's identity (former, constructor and recursor names), its member and auxiliary
counts, and the certificate witness's class count and outside-key (seed) count.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicWitnessHistories
open Core Core.Admission Core.Families Core.Families.Nested VLean.TermAdmission
open VLean.FamilySoundness.NestedRose (listBlock history userBefore actualRoles)

/-- A history without a point declaration has no axiom. -/
theorem standardOf_noPoints {h : List Declaration} (none : ∀ p, Declaration.point p ∉ h) :
    StandardAxiomsOnly h := by
  intro later p prior hs _
  exact (none p (hs ▸ List.mem_append_right _ (List.mem_cons_self))).elim

/-! ## The toy `Lean.Syntax` -/

def synHistory : List Declaration := Declaration.nested NestedSyntax.block :: history

theorem syn_newNames : NewNames history (.nested NestedSyntax.block) := by
  unfold NewNames; decide

theorem syn_reaches : Admits synHistory (NestedSyntax.block.published userBefore actualRoles) :=
  .nested UserListElimination.reachesFamily syn_newNames NestedRawChain.syn_unprotected
    NestedSyntax.syn_certificate_extension

theorem syn_standard : StandardAxiomsOnly synHistory :=
  standardOf_noPoints (by
    intro p hp
    simp only [synHistory, history, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> cases h)


theorem syn_observations :
    NestedSyntax.block.original.members.length = 1 ∧ NestedSyntax.block.auxiliary.length = 1 ∧
    NestedSyntax.block.original.numParams = 0 ∧ NestedSyntax.block.original.numUniverses = 0 ∧
    NestedSyntax.block.original.members.map (·.former.name) = [Reserved.leanSyntaxName] ∧
    NestedSyntax.block.original.members.map (fun m => m.ctors.map (·.name)) =
      [[Reserved.leanSyntaxName.str "missing", Reserved.leanSyntaxName.str "node"]] ∧
    NestedSyntax.rread.classes.length = 2 ∧
    (ConLeche.classSeeds (PublicCheck.relaxedCtx NestedRose.roseSources NestedSyntax.block NestedSyntax.rw)
      NestedSyntax.rw.holes NestedSyntax.rw.classes).length = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, NestedSyntax.rread_len, ?_⟩
  rw [NestedSyntax.rw_seeds]; rfl

/-! ## The two-key nested-mutual block -/

def mutHistory : List Declaration := Declaration.nested NestedMutual.block :: history

theorem mut_newNames : NewNames history (.nested NestedMutual.block) := by
  unfold NewNames; decide

theorem mut_reaches : Admits mutHistory (NestedMutual.block.published userBefore actualRoles) :=
  .nested UserListElimination.reachesFamily mut_newNames NestedRawChain.mut_unprotected
    NestedMutual.mut_certificate_extension

theorem mut_standard : StandardAxiomsOnly mutHistory :=
  standardOf_noPoints (by
    intro p hp
    simp only [mutHistory, history, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> cases h)

theorem mut_observations :
    NestedMutual.block.original.members.length = 2 ∧ NestedMutual.block.auxiliary.length = 2 ∧
    NestedMutual.block.original.numParams = 0 ∧ NestedMutual.block.original.numUniverses = 0 ∧
    NestedMutual.block.original.members.map (·.former.name) = [NestedMutual.nameA, NestedMutual.nameB] ∧
    NestedMutual.block.original.members.map (fun m => m.ctors.map (·.name)) =
      [[NestedMutual.nameA.str "mk"], [NestedMutual.nameB.str "mk"]] ∧
    NestedMutual.rread.classes.length = 4 ∧
    (ConLeche.classSeeds (PublicCheck.relaxedCtx NestedRose.roseSources NestedMutual.block NestedMutual.rw)
      NestedMutual.rw.holes NestedMutual.rw.classes).length = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, NestedMutual.rread_len, ?_⟩
  rw [NestedMutual.rw_seeds]; rfl

/-! ## The parameterized nested `Box` -/

def boxHistory : List Declaration := Declaration.nested NestedBox.block :: history

theorem box_newNames : NewNames history (.nested NestedBox.block) := by
  unfold NewNames; decide

theorem box_reaches : Admits boxHistory (NestedBox.block.published userBefore actualRoles) :=
  .nested UserListElimination.reachesFamily box_newNames NestedRawChain.box_unprotected
    NestedBox.box_certificate_extension

theorem box_standard : StandardAxiomsOnly boxHistory :=
  standardOf_noPoints (by
    intro p hp
    simp only [boxHistory, history, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> cases h)

theorem box_observations :
    NestedBox.block.original.members.length = 1 ∧ NestedBox.block.auxiliary.length = 1 ∧
    NestedBox.block.original.numParams = 1 ∧ NestedBox.block.original.numUniverses = 0 ∧
    NestedBox.block.original.members.map (·.former.name) = [NestedBox.boxName] ∧
    NestedBox.block.original.members.map (fun m => m.ctors.map (·.name)) =
      [[NestedBox.boxName.str "value", NestedBox.boxName.str "node"]] ∧
    NestedBox.rread.classes.length = 2 ∧
    (ConLeche.classSeeds (PublicCheck.relaxedCtx NestedRose.roseSources NestedBox.block NestedBox.rw)
      NestedBox.rw.holes NestedBox.rw.classes).length = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, NestedBox.rread_len, ?_⟩
  rw [NestedBox.rw_seeds]; rfl

/-! ## The block nested through the prior nested `Box` -/

def thrHistory : List Declaration := Declaration.nested NestedThroughBox.block :: boxHistory

theorem thr_newNames : NewNames boxHistory (.nested NestedThroughBox.block) := by
  unfold NewNames; decide

theorem thr_reaches :
    Admits thrHistory (NestedThroughBox.block.published NestedBox.before2
      (Reserved.roles (canonical boxHistory))) :=
  .nested box_reaches thr_newNames NestedRawChain.thr_unprotected
    NestedThroughBox.thr_certificate_extension

theorem thr_standard : StandardAxiomsOnly thrHistory :=
  standardOf_noPoints (by
    intro p hp
    simp only [thrHistory, boxHistory, history, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h <;> cases h)

theorem thr_observations :
    NestedThroughBox.block.original.members.length = 1 ∧ NestedThroughBox.block.auxiliary.length = 2 ∧
    NestedThroughBox.block.original.numParams = 0 ∧ NestedThroughBox.block.original.numUniverses = 0 ∧
    NestedThroughBox.block.original.members.map (·.former.name) = [NestedThroughBox.nameX] ∧
    NestedThroughBox.block.original.members.map (fun m => m.ctors.map (·.name)) =
      [[NestedThroughBox.nameX.str "mk"]] ∧
    NestedThroughBox.rread.classes.length = 3 ∧
    (ConLeche.classSeeds (PublicCheck.relaxedCtx NestedBox.sources2 NestedThroughBox.block NestedThroughBox.rw)
      NestedThroughBox.rw.holes NestedThroughBox.rw.classes).length = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, NestedThroughBox.rread_len, ?_⟩
  rw [NestedThroughBox.rw_seeds]; rfl


/-! ## The challenge-shaped signatures -/

theorem list_member :
    listBlock.members.map (fun m => (m.former.index, m.former.name)) = [(0, NestedRose.listName)] := rfl

theorem mut_signature :
    NestedMutual.block.original.numUniverses = 0 ∧ NestedMutual.block.original.numParams = 0 ∧
    NestedMutual.block.original.members.map (fun m => (m.former.index, m.former.type, m.ctors.map (·.type))) =
      [(4, .sort (.succ .zero), [.pi (.app (.const 0 [.zero]) (.const 5 [])) (.const 4 [])]),
       (5, .sort (.succ .zero), [.pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 5 [])])] ∧
    NestedMutual.block.auxiliary.length = 2 := ⟨rfl, rfl, rfl, rfl⟩

theorem box_signature :
    NestedBox.block.original.numUniverses = 0 ∧ NestedBox.block.original.numParams = 1 ∧
    NestedBox.block.original.members.map (fun m => (m.former.index, m.former.type, m.ctors.map (·.type))) =
      [(4, .pi (.sort (.succ .zero)) (.sort (.succ .zero)),
        [.pi (.sort (.succ .zero)) (.pi (.bvar 0) (.app (.const 4 []) (.bvar 1))),
         .pi (.sort (.succ .zero)) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 0)))
           (.app (.const 4 []) (.bvar 1)))])] ∧
    NestedBox.block.auxiliary.length = 1 := ⟨rfl, rfl, rfl, rfl⟩

theorem thr_signature :
    NestedThroughBox.block.original.numUniverses = 0 ∧ NestedThroughBox.block.original.numParams = 0 ∧
    NestedThroughBox.block.original.members.map (fun m => (m.former.index, m.former.type, m.ctors.map (·.type))) =
      [(9, .sort (.succ .zero), [.pi (.app (.const 4 []) (.const 9 [])) (.const 9 [])])] ∧
    NestedThroughBox.block.auxiliary.length = 2 := ⟨rfl, rfl, rfl, rfl⟩

theorem syn_signature :
    NestedSyntax.block.original.numUniverses = 0 ∧ NestedSyntax.block.original.numParams = 0 ∧
    NestedSyntax.block.original.members.map (fun m => (m.former.index, m.former.type, m.ctors.map (·.type))) =
      [(4, .sort (.succ .zero), [.const 4 [], .pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 4 [])])] ∧
    Reserved.syntaxWitness 4 NestedSyntax.block = true := ⟨rfl, rfl, rfl, by decide⟩

end VLean.FamilySoundness.NestedPublicWitnessHistories
