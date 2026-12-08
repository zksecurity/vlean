import Proof.Families.NestedSyntaxRawWitness
import Proof.TermAdmission.NestedRelaxedCallback
import Proof.TermAdmission.PublicFamilyInstallation

/-!
# The actual from-empty `Rose` and toy `Lean.Syntax` chains over the raw certificate

Both nested blocks follow the admitted `UserList` family. For any admitted history `xs` containing the chain
as a suffix, with no protected nested name and every family covered, this module derives from the fold's own
data (the empty model of the small basis, the family installer, the keeps) the global `HN` prefix model of
the `UserList` prefix, then applies the raw installer to the certificate of `NestedRoseRawWitness` /
`NestedSyntaxRawWitness`. The conclusions are the extension of the prefix model by the block with its stored
and iota readings and the block's own readiness. The admission arm itself is not assumed to exist: the history
`hist` is an abstract parameter, and neither a checker run nor an axiom is used.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRawChain
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche.Model
open VLean.TermAdmission VLean.TermAdmission.SmallBasis
open VLean.FamilySoundness.NestedRose (listBlock history userBefore actualRoles)

/-- **The global prefix model of the `UserList` family**, over the history's own names. -/
theorem listPrefix {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration} {final : Context}
    (hist : Admits xs final) (suffix : history <:+ xs)
    (coverage : ∀ b, Declaration.family b ∈ xs → Covered (.family b)) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V history userBefore (basisNames xs) a env),
      s.Ready ∧ s.NestedReady ∧ Keeps env s.env := by
  obtain ⟨initial, cover⟩ := SmallBasis.modeled V
  let a : Nat → List Nat → V := fun _ _ => ConLeche.SetTheory.empty
  let s0 : HistoryModel V [] empty (basisNames xs) a env :=
    HistoryModel.empty (fun _ _ => historyNamesInjective hist (env.consts.map (·.name))) a initial cover
  obtain ⟨ex, reading⟩ := publicFamilyExtensions hist coverage a (prior := []) (before := empty)
    (after := userBefore) (b := listBlock) suffix .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
    (fun e mem pin => (VLean.TermAdmission.UserListElimination.unprotected e mem pin).elim)
    VLean.TermAdmission.UserListElimination.familyStep s0 (fun _ _ found => found) (fun _ _ => rfl)
  have r0 : s0.Ready := fun _ h => nomatch h
  have n0 : s0.NestedReady := fun _ h => nomatch h
  exact ⟨a, ex.after,
    r0.cons ex.keep ex.agree (fun _ eq => (Declaration.family.inj eq).symm ▸ reading),
    n0.cons ex.keep ex.agree (by intro _ impossible; cases impossible),
    fun k c found => ex.keep k c found⟩


/-! ## The `Rose` chain -/

theorem rose_unprotected :
    ∀ c ∈ NestedRose.block.constants, c.name ∉ Reserved.protectedNames := by decide

theorem rose_nested_unprotected :
    NestedUnprotected [Declaration.nested NestedRose.block, Declaration.family listBlock] := by
  intro p hp
  simp only [List.mem_cons, Declaration.nested.injEq, reduceCtorEq, or_false, List.not_mem_nil] at hp
  subst hp
  exact rose_unprotected

/-- **The `Rose` step over any admitted history ending in the chain**: the prefix model of the `UserList`
family over the history's own names, and its extension by the block with the stored and iota readings. -/
theorem rose_chain_extension {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration} {final : Context}
    (hist : Admits xs final) (suffix : (Declaration.nested NestedRose.block :: history) <:+ xs)
    (unprotected : NestedUnprotected xs)
    (coverage : ∀ b, Declaration.family b ∈ xs → Covered (.family b)) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V history userBefore (basisNames xs) a env)
      (ex : s.Extension (Declaration.nested NestedRose.block :: history)
        (NestedRose.block.published userBefore (Reserved.roles (canonical history)))),
      StoredNested (basisNames xs) ex.after.env NestedRose.block ∧
      NestedIotaReads ex.after.model.normalize (basisNames xs) NestedRose.block ∧ ex.after.NestedReady := by
  obtain ⟨a, s, _, nready, keeps⟩ := listPrefix (V := V) hist ((List.suffix_cons _ _).trans suffix) coverage
  obtain ⟨ex, stored, reads, ready⟩ := publicRelaxedNestedExtensions hist unprotected a suffix
    VLean.TermAdmission.UserListElimination.reachesFamily NestedRose.rose_certificate_extension s keeps nready
  exact ⟨a, s, ex, stored, reads, ready⟩

/-! ## The toy `Lean.Syntax` chain -/

theorem syn_unprotected :
    ∀ c ∈ NestedSyntax.block.constants, c.name ∉ Reserved.protectedNames := by decide

theorem syn_nested_unprotected :
    NestedUnprotected [Declaration.nested NestedSyntax.block, Declaration.family listBlock] := by
  intro p hp
  simp only [List.mem_cons, Declaration.nested.injEq, reduceCtorEq, or_false, List.not_mem_nil] at hp
  subst hp
  exact syn_unprotected

/-- **The toy `Lean.Syntax` step over any admitted history ending in the chain.** -/
theorem syn_chain_extension {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration} {final : Context}
    (hist : Admits xs final) (suffix : (Declaration.nested NestedSyntax.block :: history) <:+ xs)
    (unprotected : NestedUnprotected xs)
    (coverage : ∀ b, Declaration.family b ∈ xs → Covered (.family b)) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V history userBefore (basisNames xs) a env)
      (ex : s.Extension (Declaration.nested NestedSyntax.block :: history)
        (NestedSyntax.block.published userBefore (Reserved.roles (canonical history)))),
      StoredNested (basisNames xs) ex.after.env NestedSyntax.block ∧
      NestedIotaReads ex.after.model.normalize (basisNames xs) NestedSyntax.block ∧ ex.after.NestedReady := by
  obtain ⟨a, s, _, nready, keeps⟩ := listPrefix (V := V) hist ((List.suffix_cons _ _).trans suffix) coverage
  obtain ⟨ex, stored, reads, ready⟩ := publicRelaxedNestedExtensions hist unprotected a suffix
    VLean.TermAdmission.UserListElimination.reachesFamily NestedSyntax.syn_certificate_extension s keeps nready
  exact ⟨a, s, ex, stored, reads, ready⟩

/-- The block declares `Lean.Syntax` at slot `4` with its nullary `missing` constructor, as the planned
`autoParam` identity reads it. -/
theorem syn_syntaxWitness : Reserved.syntaxWitness 4 NestedSyntax.block = true := by decide

end VLean.FamilySoundness.NestedRawChain
