import Proof.Families.NestedBoxRawWitness
import Proof.Families.NestedThroughBoxRawWitness
import Proof.Families.NestedRawChains

/-!
# Nested through an already nested family, over the raw installer

The history `[nested X, nested Box, family UserList]`: the parameterized nested `Box` follows the `UserList`
family, and `X.mk : Box X → X` follows `Box`, so the second certificate's sources hold an original member of a
prior nested declaration. For any admitted history ending in this chain, the prefix model of the `UserList`
family over the history's own names is extended by `Box` and then by `X`, each with the stored and iota readings
and the block's readiness. The only premise beyond the fold's own is `Admits` of the history before the second
step, which the admission arm supplies.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRawChain
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche.Model
open VLean.TermAdmission VLean.TermAdmission.SmallBasis
open VLean.FamilySoundness.NestedRose (listBlock history userBefore actualRoles)

theorem box_unprotected :
    ∀ c ∈ NestedBox.block.constants, c.name ∉ Reserved.protectedNames := by decide

theorem thr_unprotected :
    ∀ c ∈ NestedThroughBox.block.constants, c.name ∉ Reserved.protectedNames := by decide

theorem box_thr_nested_unprotected :
    NestedUnprotected [Declaration.nested NestedThroughBox.block, Declaration.nested NestedBox.block,
      Declaration.family listBlock] := by
  intro p hp
  simp only [List.mem_cons, Declaration.nested.injEq, reduceCtorEq, or_false, List.not_mem_nil] at hp
  rcases hp with rfl | rfl
  · exact thr_unprotected
  · exact box_unprotected

/-- **The parameterized nested `Box` step over any admitted history ending in it.** -/
theorem box_chain_extension {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration} {final : Context}
    (hist : Admits xs final) (suffix : (Declaration.nested NestedBox.block :: history) <:+ xs)
    (unprotected : NestedUnprotected xs)
    (coverage : ∀ b, Declaration.family b ∈ xs → Covered (.family b)) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V history userBefore (basisNames xs) a env)
      (ex : s.Extension (Declaration.nested NestedBox.block :: history)
        (NestedBox.block.published userBefore (Reserved.roles (canonical history)))),
      StoredNested (basisNames xs) ex.after.env NestedBox.block ∧
      NestedIotaReads ex.after.model.normalize (basisNames xs) NestedBox.block ∧ ex.after.NestedReady := by
  obtain ⟨a, s, _, nready, keeps⟩ := listPrefix (V := V) hist ((List.suffix_cons _ _).trans suffix) coverage
  obtain ⟨ex, stored, reads, ready⟩ := publicRelaxedNestedExtensions hist unprotected a suffix
    VLean.TermAdmission.UserListElimination.reachesFamily NestedBox.box_certificate_extension s keeps nready
  exact ⟨a, s, ex, stored, reads, ready⟩

/-- **A block nested through the prior nested `Box`**, after the `Box` step: the second extension's sources hold
`Box`'s former and constructors. `previous` is the admission of the history before the second step. -/
theorem box_thr_chain_extension {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration} {final : Context}
    (hist : Admits xs final)
    (suffix : (Declaration.nested NestedThroughBox.block :: Declaration.nested NestedBox.block :: history) <:+ xs)
    (unprotected : NestedUnprotected xs)
    (coverage : ∀ b, Declaration.family b ∈ xs → Covered (.family b))
    (previous : Admits (Declaration.nested NestedBox.block :: history) NestedBox.before2) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V history userBefore (basisNames xs) a env)
      (ex1 : s.Extension (Declaration.nested NestedBox.block :: history)
        (NestedBox.block.published userBefore (Reserved.roles (canonical history))))
      (ex2 : ex1.after.Extension (Declaration.nested NestedThroughBox.block :: Declaration.nested NestedBox.block :: history)
        (NestedThroughBox.block.published NestedBox.before2
          (Reserved.roles (canonical (Declaration.nested NestedBox.block :: history))))),
      StoredNested (basisNames xs) ex2.after.env NestedThroughBox.block ∧
      NestedIotaReads ex2.after.model.normalize (basisNames xs) NestedThroughBox.block ∧ ex2.after.NestedReady := by
  have suffix1 : (Declaration.nested NestedBox.block :: history) <:+ xs :=
    (List.suffix_cons _ _).trans suffix
  obtain ⟨a, s, _, nready, keeps⟩ := listPrefix (V := V) hist ((List.suffix_cons _ _).trans suffix1) coverage
  obtain ⟨ex1, st1, rd1, nr1⟩ := publicRelaxedNestedExtensions hist unprotected a suffix1
    VLean.TermAdmission.UserListElimination.reachesFamily NestedBox.box_certificate_extension s keeps nready
  obtain ⟨ex2, st2, rd2, nr2⟩ := publicRelaxedNestedExtensions hist unprotected a suffix previous
    NestedThroughBox.thr_certificate_extension ex1.after (fun k c found => ex1.keep k c (keeps k c found)) nr1
  exact ⟨a, s, ex1, ex2, st2, rd2, nr2⟩

end VLean.FamilySoundness.NestedRawChain
