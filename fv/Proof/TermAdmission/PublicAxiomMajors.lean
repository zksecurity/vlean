import Proof.TermAdmission.PublicAxiomWitnesses

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission
open ConLeche.SetTheory hiding empty

private theorem bodySteps (V : Type _) [ConLeche.SetTheory V]
    {rest past : List Declaration} {chosen : List (ConLeche.ConstantVal × (List Nat → V))}
    (noAx : ∀ p, Declaration.point p ∈ rest → p.value ≠ .axiomDecl) :
    SequentialAxioms V rest past chosen := by
  induction rest generalizing past with
  | nil => trivial
  | cons d ds ih =>
    have tail : ∀ p, Declaration.point p ∈ ds → p.value ≠ .axiomDecl :=
      fun p mem => noAx p (.tail _ mem)
    cases d with
    | point p =>
      have off : ¬ (p.value = .axiomDecl ∧ ¬ StandardAxiom past p) :=
        fun h => noAx p (.head _) h.1
      simpa only [SequentialAxioms, ite_eq_right off] using ih tail
    | family b => exact ih tail
    | nested _ => exact ih tail
    | quotient q => exact ih tail

theorem chooseAfterFamily (V : Type _) [ConLeche.SetTheory V] (b : Families.Block) (p : Point)
    (later : List Declaration) (noAx : ∀ q, Declaration.point q ∈ later → q.value ≠ .axiomDecl)
    (nilLevels : p.universes = 0)
    (real : ∀ m : ConLeche.Name → List Nat → V,
      ConLeche.IsModel V m (· ∈ ConLeche.constantsOf (translate [.family b])) →
      ∃ v, let cv := inputValue (inputNames [.family b]) p.name p.universes p.type
           v ∈ˢ ConLeche.Expr.eval m (ConLeche.Level.assign cv.levelParams []) ConLeche.σ₀ ConLeche.ρ₀ cv.type) :
    AxiomHypothesis V (later ++ [.point p,.family b]) := by
  unfold AxiomHypothesis
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  change SequentialAxioms V (.point p :: later.reverse) [.family b] []
  by_cases on : p.value = .axiomDecl ∧ ¬ StandardAxiom [.family b] p
  · rw [SequentialAxioms,ite_eq_left on]
    dsimp only
    intro m valid _
    obtain ⟨v,hv⟩ := real m valid
    refine ⟨fun _ => v, ?_, bodySteps V (fun q mem => noAx q (List.mem_reverse.mp mem))⟩
    intro vs len
    have zero : vs.length = 0 := by simpa [inputValue,universeNames,nilLevels] using len
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp zero
    exact hv
  · rw [SequentialAxioms,ite_eq_right on]
    exact bodySteps V (fun q mem => noAx q (List.mem_reverse.mp mem))

end VLean.TermAdmission
