import Proof.Families.RecursiveSeparation

set_option autoImplicit false
namespace VLean.Core.Families

/-- Abstracting a local changes no family-constant occurrence. -/
theorem Occurs.abstractLocal {e block bit} (occurrence : Occurs e block bit) (depth index : Nat) :
    Occurs (abstractLocal depth index e) block bit := by
  induction occurrence generalizing index with
  | occurs_leaf e block leaf =>
    cases e <;> simp only [occurrenceLeaf] at leaf <;> try contradiction
    all_goals first
      | exact .occurs_leaf _ _ rfl
      | (simp only [Families.abstractLocal]; split <;> exact .occurs_leaf _ _ rfl)
  | occurs_const slot us block bit member => exact .occurs_const slot us block bit member
  | occurs_proj slot i x block bit target ih =>
    exact .occurs_proj slot i _ block bit (ih index)
  | occurs_app a b block left right first second iha ihb =>
    exact .occurs_app _ _ block left right (iha index) (ihb index)
  | occurs_lam a b block left right first second iha ihb =>
    exact .occurs_lam _ _ block left right (iha index) (ihb (index+1))
  | occurs_pi a b block left right first second iha ihb =>
    exact .occurs_pi _ _ block left right (iha index) (ihb (index+1))
  | occurs_let a b v block left right value first second val iha ihb ihv =>
    exact .occurs_let _ _ _ block left right value (iha index) (ihb (index+1)) (ihv index)

/-- An erased view stays family-free when its argument telescope closes. -/
theorem closeArgumentsAbsent {block : List Expr} (args domains : List Expr) (terminal : Expr)
    (inputs : ∀ a ∈ domains, Occurs a block false) (endpoint : Occurs terminal block false) :
    Occurs (closeArguments args domains terminal) block false := by
  induction args generalizing domains with
  | nil => exact endpoint
  | cons x args ih =>
    cases domains with
    | nil => cases x <;> exact endpoint
    | cons A domains =>
      have rest := ih domains (fun a h => inputs a (List.mem_cons_of_mem _ h))
      cases x <;> first
        | exact rest
        | exact .occurs_pi _ _ _ false false (inputs A List.mem_cons_self) (VLean.Core.Families.Occurs.abstractLocal rest _ _)

private theorem getSnoc {α : Type _} {xs : List α} {last x : α} {i : Nat}
    (hit : (xs ++ [last])[i]? = some x) :
    (i < xs.length ∧ xs[i]? = some x) ∨ (i = xs.length ∧ x = last) := by
  by_cases earlier : i < xs.length
  · exact Or.inl ⟨earlier,by rwa [List.getElem?_append_left earlier] at hit⟩
  · have valid := (List.getElem?_eq_some_iff.mp hit).1
    have atEnd : i = xs.length := by simp only [List.length_append,List.length_singleton] at valid; omega
    subst i
    exact Or.inr ⟨rfl,by simpa using hit.symm⟩

/-- Every field marked ordinary by the fold has a family-free walked
form, including a field whose raw recursive occurrence was erased. -/
theorem RecursiveFields.ordinaryAbsent {ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit}
    (fold : RecursiveFields ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit) :
    ∀ (i : Nat) (x W : Expr), fields[i]? = some x → walked[i]? = some W → x ∉ recursiveFields →
      Occurs W [recursiveFamily b m] false := by
  induction fold with
  | nil => simp
  | plain =>
    rename_i fs ds hs cs ws rs x domain bit prev absent ih
    intro i y W fieldAt walkedAt ordinary
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · exact ih i y W fieldAt (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt) ordinary
    · have eq : W = domain := by simpa [prev.walkedLength.1] using walkedAt.symm
      subst W
      exact absent
  | erased =>
    rename_i fs ds hs cs ws rs args argumentDomains x domain terminal cursor bit prev view absent ih
    intro i y W fieldAt walkedAt ordinary
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · exact ih i y W fieldAt (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt) ordinary
    · have eq : W = closeArguments args argumentDomains terminal := by
        simpa [prev.walkedLength.1] using walkedAt.symm
      subst W
      exact closeArgumentsAbsent args argumentDomains terminal view.independentDomains absent
  | recursive =>
    rename_i fs ds hs cs ws rs args argumentDomains indices x domain terminal cursor hypType call hypDepth bit prev view target result hyp recur ih
    intro i y W fieldAt walkedAt ordinary
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · exact ih i y W fieldAt (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt)
        (fun h => ordinary (List.mem_append_left _ h))
    · exact False.elim (ordinary (List.mem_append_right _ List.mem_cons_self))

end VLean.Core.Families
