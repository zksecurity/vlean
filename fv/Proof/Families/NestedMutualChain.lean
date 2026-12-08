import Proof.Families.NestedMutualRawWitness
import Proof.Families.NestedRawChains

/-!
# The two-key nested-mutual chain over the raw installer

As `NestedRawChains` for `Rose` and the toy `Lean.Syntax`: for any admitted history ending in the block after the
`UserList` family, the prefix model, the extension by the block with its stored and iota readings, and the block's
readiness, from the raw certificate of `NestedMutualRawWitness`. The block names no protected constant.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRawChain
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche.Model
open VLean.TermAdmission VLean.TermAdmission.SmallBasis
open VLean.FamilySoundness.NestedRose (listBlock history userBefore actualRoles)

theorem mut_unprotected :
    ∀ c ∈ NestedMutual.block.constants, c.name ∉ Reserved.protectedNames := by decide

theorem mut_nested_unprotected :
    NestedUnprotected [Declaration.nested NestedMutual.block, Declaration.family listBlock] := by
  intro p hp
  simp only [List.mem_cons, Declaration.nested.injEq, reduceCtorEq, or_false, List.not_mem_nil] at hp
  subst hp
  exact mut_unprotected

/-- **The two-key nested-mutual step over any admitted history ending in the chain.** -/
theorem mut_chain_extension {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration} {final : Context}
    (hist : Admits xs final) (suffix : (Declaration.nested NestedMutual.block :: history) <:+ xs)
    (unprotected : NestedUnprotected xs)
    (coverage : ∀ b, Declaration.family b ∈ xs → Covered (.family b)) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V history userBefore (basisNames xs) a env)
      (ex : s.Extension (Declaration.nested NestedMutual.block :: history)
        (NestedMutual.block.published userBefore (Reserved.roles (canonical history)))),
      StoredNested (basisNames xs) ex.after.env NestedMutual.block ∧
      NestedIotaReads ex.after.model.normalize (basisNames xs) NestedMutual.block ∧ ex.after.NestedReady := by
  obtain ⟨a, s, _, nready, keeps⟩ := listPrefix (V := V) hist ((List.suffix_cons _ _).trans suffix) coverage
  obtain ⟨ex, stored, reads, ready⟩ := publicRelaxedNestedExtensions hist unprotected a suffix
    VLean.TermAdmission.UserListElimination.reachesFamily NestedMutual.mut_certificate_extension s keeps nready
  exact ⟨a, s, ex, stored, reads, ready⟩

end VLean.FamilySoundness.NestedRawChain
