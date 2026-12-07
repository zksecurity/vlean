import Proof.Families.MutualOpening
import Proof.Families.RecursiveOrdinaryBounds

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- The extra fold outputs stay aligned with the actual constructor
fields; erased occurrences do not become recursive field positions. -/
theorem MutualFieldsWith.walkedLength {ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit}
    (fold : MutualFields ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit) :
    walked.length = fields.length ∧ hyps.length = calls.length ∧ ∀ x ∈ recursiveFields, x ∈ fields := by
  induction fold with
  | nil => simp
  | plain =>
    rename_i absent ih
    refine ⟨by simpa using ih.1,ih.2.1,fun x mem => List.mem_append_left _ (ih.2.2 x mem)⟩
  | erased =>
    rename_i view absent ih
    refine ⟨by simpa using ih.1,ih.2.1,fun x mem => List.mem_append_left _ (ih.2.2 x mem)⟩
  | recursive =>
    rename_i ih
    refine ⟨by simpa using ih.1,by simpa using ih.2.1,?_⟩
    intro x mem
    rcases List.mem_append.mp mem with prior | last
    · exact List.mem_append_left _ (ih.2.2 x prior)
    · exact List.mem_append_right _ last

private theorem getSnoc {α : Type _} {xs : List α} {last x : α} {i : Nat}
    (hit : (xs ++ [last])[i]? = some x) :
    (i < xs.length ∧ xs[i]? = some x) ∨ (i = xs.length ∧ x = last) := by
  by_cases earlier : i < xs.length
  · exact Or.inl ⟨earlier,by rwa [List.getElem?_append_left earlier] at hit⟩
  · have valid := (List.getElem?_eq_some_iff.mp hit).1
    have atEnd : i = xs.length := by simp only [List.length_append,List.length_singleton] at valid; omega
    subst i
    exact Or.inr ⟨rfl,by simpa using hit.symm⟩

/-- Every field marked ordinary by the mutual fold has a walked form free
of every member former, including an erased recursive occurrence. -/
theorem MutualFieldsWith.ordinaryAbsent {ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit}
    (fold : MutualFields ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit) :
    ∀ (i : Nat) (x W : Expr), fields[i]? = some x → walked[i]? = some W → x ∉ recursiveFields →
      Occurs W (blockHeads b) false := by
  induction fold with
  | nil => simp
  | plain fs ds hs cs ws rs x domain bit prev absent ih =>
    intro i y W fieldAt walkedAt ordinary
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · exact ih i y W fieldAt (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt) ordinary
    · have eq : W = domain := by simpa [prev.walkedLength.1] using walkedAt.symm
      subst W
      exact absent
  | erased fs ds hs cs ws rs args argumentDomains x domain terminal cursor bit prev view absent ih =>
    intro i y W fieldAt walkedAt ordinary
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · exact ih i y W fieldAt (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt) ordinary
    · have eq : W = closeArguments args argumentDomains terminal := by
        simpa [prev.walkedLength.1] using walkedAt.symm
      subst W
      exact closeArgumentsAbsent args argumentDomains terminal view.independentDomains absent
  | recursive fs ds hs cs ws rs args argumentDomains indices x domain terminal cursor hypType call hypDepth bit t target motive prev =>
    rename_i ih
    intro i y W fieldAt walkedAt ordinary
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · exact ih i y W fieldAt (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt)
        (fun h => ordinary (List.mem_append_left _ h))
    · exact False.elim (ordinary (List.mem_append_right _ List.mem_cons_self))

theorem blockFormerNames_declaration (b : Block) (n : Names) (ps : List ConLeche.Name) :
    blockFormerNames b (declarationNames n ps) = blockFormerNames b n := rfl

/-- The selected walked term in the canonical mutual hole frame: every
member former is replaced by its hole after the shared parameters. -/
def MutualOpening.walkedTerm {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names) (W : Expr) : ConLeche.Expr :=
  ((term (declarationNames names b.recFormals)
      (recursiveDepth L.params.length b.members.length opening.depths) W).eraseFVarTys).replaceApps
    (ConLeche.nestCanonSub (blockFormerNames b names)
      ((familyFormals b.numUniverses).map ConLeche.Level.param) L.params.length) 0 L.params.length

/-- An ordinary walked field reads no member hole and no earlier
recursive field. -/
theorem MutualOpening.ordinaryInvariant {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (nameInjective : Function.Injective names.constant) {j : Nat} {W : Expr}
    (hit : cl.walked[j]? = some W)
    (ordinary : ordinaryField cl.fields cl.recursiveFields j = true)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) :
    InvOnF (RecursiveBoundLevels L.params.length b.members.length
      (ordinaryField cl.fields cl.recursiveFields) j)
      (evalF M φ (opening.walkedTerm W)) := by
  have fold := opening.folded
  have valid : j < cl.fields.length := by
    rw [← fold.walkedLength.1]
    exact (List.getElem?_eq_some_iff.mp hit).1
  let x := cl.fields[j]
  have atField : cl.fields[j]? = some x := List.getElem?_eq_getElem valid
  have notRecursive : x ∉ cl.recursiveFields := by
    simpa [ordinaryField,atField] using ordinary
  have absent := fold.ordinaryAbsent j x W atField hit notRecursive
  let ns := declarationNames names b.recFormals
  let idx := recursiveDepth L.params.length b.members.length opening.depths
  have rawClear : (term ns idx W).nestOcc (blockFormerNames b names) 0 0 = false := by
    have h := occurrenceAtRoot ns nameInjective idx absent
    rwa [memberNames_blockHeads] at h
  have erasedClear : ((term ns idx W).eraseFVarTys).nestOcc (blockFormerNames b names) 0 0 = false :=
    (occursAfterErase _ _).trans rawClear
  have bound := opening.separated.fieldBoundInvariant ns opening.depths opening.injective
    L.params.length b.members.length
    (fun j x h => FieldOpeningAt.fieldPosition opening.frame h) hit M φ ConLeche.ρ₀
  unfold MutualOpening.walkedTerm
  rw [plainDomainUnchanged _ _ _ erasedClear]
  intro σ τ agree
  change eval M φ σ ConLeche.ρ₀ (term ns idx W).eraseFVarTys =
    eval M φ τ ConLeche.ρ₀ (term ns idx W).eraseFVarTys
  rw [← eval_erasedEq σ (erasedEq_eraseFVarTys (term ns idx W)) ConLeche.ρ₀,
    ← eval_erasedEq τ (erasedEq_eraseFVarTys (term ns idx W)) ConLeche.ρ₀]
  exact bound σ τ agree

end VLean.Core.Families
