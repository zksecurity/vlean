import Proof.TermAdmission.PublicAxiomWitnesses
import Proof.TermAdmission.NaturalAxiomMajor
import Proof.TermAdmission.EnumerationElimination
import Proof.TermAdmission.EqualityAxiomMajor

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission
open ConLeche.SetTheory hiding empty
open ConLeche.SetModel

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
    | quotient q => exact ih tail

private theorem oneAxiom (V : Type _) [ConLeche.SetTheory V] (b : Families.Block) (p : Point)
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

theorem NaturalAxiomMajor.publicAxiomChoice (V : Type _) [ConLeche.SetTheory V] :
    AxiomHypothesis V [.point axiomPoint, .family Core.Families.Example.Natural.block] := by
  apply oneAxiom V _ _ []
  · intro q h; cases h
  · rfl
  · intro m valid
    let cv : ConLeche.ConstantVal := ⟨ConLeche.natZeroName,[],.const ConLeche.natName []⟩
    have mem : ConLeche.ConstantInfo.ctorInfo cv 0 0 ConLeche.natName ∈
        ConLeche.constantsOf (translate [.family Core.Families.Example.Natural.block]) := by decide
    exact ⟨m ConLeche.natZeroName [], (valid _ mem [] rfl).1⟩

theorem Enumeration.publicAxiomChoice (V : Type _) [ConLeche.SetTheory V] :
    AxiomHypothesis V [.point axialPoint, .family Core.Families.Example.Enumeration.block] := by
  apply oneAxiom V _ _ []
  · intro q h; cases h
  · rfl
  · intro m valid
    let cv : ConLeche.ConstantVal := ⟨.str (.str .anonymous "Choice") "left",[],
      .const (.str .anonymous "Choice") []⟩
    have mem : ConLeche.ConstantInfo.ctorInfo cv 0 0 (.str .anonymous "Choice") ∈
        ConLeche.constantsOf (translate [.family Core.Families.Example.Enumeration.block]) := by decide
    exact ⟨m cv.name [], (valid _ mem [] rfl).1⟩

theorem EqualityAxiomMajor.publicAxiomChoice (V : Type _) [ConLeche.SetTheory V] :
    AxiomHypothesis V [.point kPoint,.point axiomPoint,.family Core.Families.Example.Equality.block] := by
  apply oneAxiom V _ _ [.point kPoint]
  · intro q h; cases Declaration.point.inj (List.mem_singleton.mp h); exact fun impossible => PointValue.noConfusion impossible
  · rfl
  · intro m valid
    let cv := ConLeche.eqReflA.atLps (universeNames 1)
    have mem : cv ∈ ConLeche.constantsOf (translate [.family Core.Families.Example.Equality.block]) := by decide
    have typed := (valid _ mem [1] rfl).1
    change m ConLeche.eqReflName [1] ∈ˢ piV (univ 1) (fun α => piV α fun a =>
      app (app (app (m ConLeche.eqName [1]) α) a) a) at typed
    have prop0 : (univ 0 : V) ∈ˢ univ 1 := univ_mem_univ 0
    have pt0 : piV (univ 0 : V) (fun x => x) ∈ˢ univ 0 := by
      rw [univ_zero]
      exact piV_mem_univZero_of (fun _ hx => hx)
    let a := piV (univ 0 : V) (fun x => x)
    have first := app_mem_piV (A := univ 1)
      (B := fun α => piV α fun a => app (app (app (m ConLeche.eqName [1]) α) a) a) typed prop0
    have val := app_mem_piV (A := univ 0)
      (B := fun a => app (app (app (m ConLeche.eqName [1]) (univ 0)) a) a) first pt0
    exact ⟨app (app (m ConLeche.eqReflName [1]) (univ 0)) a,val⟩

end VLean.TermAdmission
