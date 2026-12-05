import Proof.Families.DirectBounds

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V]

/-- At every declaration-level assignment, the original field check gives a
type in the former's universe. The corresponding shifted field denotes
exactly that type, without synthesizing a second core Check. -/
theorem DirectField.formedField {ann Γ b member ctor result shifted}
    (field : DirectField ann Γ b member ctor result (some shifted))
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (ag : Agreements Γ.1 Γ.2 n E) (φ : ConLeche.Name → Nat) :
    ∃ domain, ctor.type = .pi domain (.const member.former.index (universes b.numUniverses 0)) ∧
      let ns := declarationNames n (familyFormals b.numUniverses)
      let X := term ns id domain
      term (declarationNames n b.recFormals) id shifted = X ∧
      X.constsResolve E = true ∧ WellDenotedTy m.M φ ConLeche.σ₀ ConLeche.ρ₀ X ∧
      evalS m.M φ X ∈ˢ (univ ((level ns result).eval φ) : V) := by
  cases field with
  | field domain shifted count shape cd independent sort bare positive shift =>
    let ns := declarationNames n (familyFormals b.numUniverses)
    have agreement := agreementsAtFormals (Γ := Γ) ag (familyFormals b.numUniverses)
    obtain ⟨l,⟨t,ck,red⟩,le⟩ := sort
    obtain ⟨wd,mem⟩ := formedInUniverse m agreement ck red cd.1 cd.2.1 φ
    refine ⟨domain,shape,translatedShift b n id shift,closedCheckResolves m agreement.environment ck cd.1,
      ⟨wd,IsTy_of_mem_univ mem⟩,?_⟩
    exact univ_mono (levelComparison ns φ l result le) _ mem

end VLean.Core.Families
