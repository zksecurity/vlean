import Proof.Families.MutualSeparation
import Proof.Families.RecursiveArgumentBounds

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- Actual argument domains inherit the walked field's separation. The
endpoint is unrestricted because it is the recursive target, which may
be any member of the block. -/
theorem MutualOpening.argumentDomainInvariants {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (nameInjective : Function.Injective names.constant) {j count : Nat} {W : Expr}
    (hit : cl.walked[j]? = some W)
    (arguments : PiDomainsAbsent (blockHeads b) count W)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) :
    ∃ domains terminal, (opening.walkedTerm W).stripPis count = some (domains,terminal) ∧
      ∀ D ∈ domains, ∀ ρ, InvOnF (RecursiveBoundLevels L.params.length b.members.length
        (ordinaryField cl.fields cl.recursiveFields) j)
        (fun σ => eval M φ σ ρ D) := by
  let ns := declarationNames names b.recFormals
  let idx := recursiveDepth L.params.length b.members.length opening.depths
  let substitute := ConLeche.nestCanonSub (blockFormerNames b names)
    ((familyFormals b.numUniverses).map ConLeche.Level.param) L.params.length
  obtain ⟨ds,last,strip,absent⟩ := arguments.translated ns idx nameInjective
  have unchanged : ds.map (fun D => D.replaceApps substitute 0 L.params.length) = ds := by
    have every : ∀ D ∈ ds, D.replaceApps substitute 0 L.params.length = D := by
      intro D mem
      apply plainDomainUnchanged
      have h := absent D mem
      rwa [memberNames_blockHeads] at h
    calc
      ds.map (fun D => D.replaceApps substitute 0 L.params.length) = ds.map (fun D => D) :=
        List.map_congr_left every
      _ = ds := by simp
  have transformed := replaceRawFields (f := substitute) (p := L.params.length) strip
  rw [unchanged] at transformed
  refine ⟨ds,_,transformed,?_⟩
  intro D mem ρ σ τ agree
  apply eval_congr_ment D ρ
  intro q mentioned
  apply agree
  apply opening.separated.fieldMentAllowed ns opening.depths opening.injective
    L.params.length b.members.length
    (fun j x h => FieldOpeningAt.fieldPosition opening.frame h) hit q
  rw [← erasedMention (term ns idx W) [] q (q+1)]
  exact stripDomainMention strip mem q mentioned

/-- The recursive argument bound reads no hole and no earlier recursive
field. Only the actual Pi domains contribute to the bound. -/
theorem MutualOpening.argumentBoundInvariant {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (nameInjective : Function.Injective names.constant) {j count : Nat} {W : Expr}
    (hit : cl.walked[j]? = some W)
    (arguments : PiDomainsAbsent (blockHeads b) count W)
    (base : Nat) (later : L.params.length+b.members.length+j ≤ base)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w : Nat) :
    InvOnF (RecursiveBoundLevels L.params.length b.members.length
      (ordinaryField cl.fields cl.recursiveFields) j)
      (recursiveSpineBound M φ w base count (opening.walkedTerm W)) := by
  obtain ⟨ds,last,strip,invariant⟩ := opening.argumentDomainInvariants nameInjective hit arguments M φ
  apply recursiveSpineBoundInvariant M φ w _ count base _ last ds strip invariant
  intro k _
  refine ⟨by omega,?_⟩
  intro l before _ eq
  omega

private theorem walkedSnoc {α : Type _} {xs : List α} {last x : α} {i : Nat}
    (hit : (xs ++ [last])[i]? = some x) : xs[i]? = some x ∨ x = last := by
  by_cases earlier : i < xs.length
  · exact Or.inl (by rwa [List.getElem?_append_left earlier] at hit)
  · have valid := (List.getElem?_eq_some_iff.mp hit).1
    have atEnd : i = xs.length := by simp only [List.length_append,List.length_singleton] at valid; omega
    subst i
    exact Or.inr (by simpa using hit.symm)

/-- The walked form of an erased or recursive mutual field closes its
argument telescope over family-free actual domains. -/
theorem MutualFieldsWith.walkedArguments {ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit}
    (fold : MutualFields ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit) :
    ∀ (j : Nat) (W : Expr), walked[j]? = some W →
      Occurs W (blockHeads b) false ∨ ∃ count, PiDomainsAbsent (blockHeads b) count W := by
  induction fold with
  | nil => simp
  | plain fs ds hs cs ws rs x domain bit prev absent ih =>
    intro j W walkedAt
    rcases walkedSnoc walkedAt with h | h
    · exact ih j W h
    · left
      subst W; exact absent
  | erased fs ds hs cs ws rs args argumentDomains x domain terminal cursor bit prev view absent ih =>
    intro j W walkedAt
    rcases walkedSnoc walkedAt with h | h
    · exact ih j W h
    · left
      subst W
      exact closeArgumentsAbsent args argumentDomains terminal view.independentDomains absent
  | recursive fs ds hs cs ws rs args argumentDomains indices x domain terminal cursor hypType call hypDepth bit t target motive prev view =>
    rename_i ih
    intro j W walkedAt
    rcases walkedSnoc walkedAt with h | h
    · exact ih j W h
    · right
      subst W
      exact ⟨args.length,view.opens.walkedArgumentDomains view.independentDomains⟩

end VLean.Core.Families
