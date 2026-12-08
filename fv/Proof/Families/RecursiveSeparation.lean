import Spec.Rules.Families.Recursive
import Proof.Families.RecursiveOpening

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- The extra fold outputs stay aligned with the actual constructor
fields; erased occurrences do not become recursive field positions. -/
theorem RecursiveFields.walkedLength {ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit}
    (fold : RecursiveFields ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit) :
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
    rename_i view target app hyp recur ih
    refine ⟨by simpa using ih.1,by simpa using ih.2.1,?_⟩
    intro x mem
    rcases List.mem_append.mp mem with prior | last
    · exact List.mem_append_left _ (ih.2.2 x prior)
    · exact List.mem_append_right _ last

/-- Renumbering injective local depths turns the term-level dependency
test into con-leche's occurrence test on the corresponding local. -/
theorem usesLocalTranslate (n : Names) (idx : Nat → Nat) (inj : Function.Injective idx)
    (depth : Nat) (e : Expr) :
    (term n idx e).nestOcc [] (idx depth) (idx depth+1) = usesLocal depth e := by
  induction e with
  | fvar d A ih =>
    by_cases same : depth = d
    · subst d; simp [term,ConLeche.Expr.nestOcc,usesLocal]
    · have diff : idx depth ≠ idx d := fun h => same (inj h)
      have no : ¬ (idx depth ≤ idx d ∧ idx d < idx depth+1) := by omega
      simp [term,ConLeche.Expr.nestOcc,usesLocal,same,no]
  | const c us => simp [term,ConLeche.Expr.nestOcc,usesLocal]
  | _ => simp_all [term,ConLeche.Expr.nestOcc,usesLocal]

theorem usesLocalAbstract {depth selected : Nat} (different : depth ≠ selected) (e : Expr) (index : Nat) :
    usesLocal depth (abstractLocal selected index e) = usesLocal depth e := by
  induction e generalizing index with
  | fvar d A ih =>
    by_cases hit : selected = d
    · subst d; simp [abstractLocal,usesLocal,different]
    · simp [abstractLocal,usesLocal,hit]
  | _ => simp_all [abstractLocal,usesLocal]

/-- Closing fresh argument positions preserves dependencies on earlier
fields. Separation tests the actual Pi domains and the selected endpoint. -/
theorem closeArgumentsClear (depth : Nat) (args domains : List Expr) (terminal : Expr)
    (fresh : ∀ x ∈ args, ∃ d A, x = .fvar d A ∧ depth ≠ d)
    (count : domains.length = args.length) :
    usesLocal depth (closeArguments args domains terminal) = false ↔
      usesLocal depth terminal = false ∧
      ∀ D ∈ domains, usesLocal depth D = false := by
  induction args generalizing domains with
  | nil =>
    have empty : domains = [] := by simpa using count
    subst domains
    simp [closeArguments]
  | cons x args ih =>
    obtain ⟨d,A,rfl,apart⟩ := fresh x List.mem_cons_self
    cases domains with
    | nil => simp at count
    | cons D domains =>
      have rest := ih domains (fun x mem => fresh x (List.mem_cons_of_mem _ mem))
        (Nat.succ.inj count)
      simp only [closeArguments,usesLocal,usesLocalAbstract apart,Bool.or_eq_false_iff,rest]
      constructor
      · rintro ⟨hd,ht,hs⟩
        exact ⟨ht,by simpa using And.intro hd hs⟩
      · rintro ⟨ht,hs⟩
        exact ⟨hs D List.mem_cons_self,ht,fun D mem => hs D (List.mem_cons_of_mem _ mem)⟩

theorem abstractLocalTranslate (n : Names) (idx : Nat → Nat) (inj : Function.Injective idx)
    (depth : Nat) (e : Expr) (index : Nat) :
    term n idx (abstractLocal depth index e) = (term n idx e).abstract1 (idx depth) index := by
  induction e generalizing index with
  | fvar d A ih =>
    by_cases same : depth = d
    · subst d; simp [abstractLocal,term,ConLeche.Expr.abstract1]
    · have diff : idx d ≠ idx depth := fun h => same (inj h).symm
      simp [abstractLocal,term,ConLeche.Expr.abstract1,same,diff]
  | _ => simp_all [abstractLocal,term,ConLeche.Expr.abstract1]

end VLean.Core.Families
