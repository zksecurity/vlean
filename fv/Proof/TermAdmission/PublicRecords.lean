import Spec.TermAdmission.PublicAxioms

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.SetTheory

theorem modelOfInputPoint (V : Type _) [ConLeche.SetTheory V]
    (model : ConLeche.Name → List Nat → V) (n : Names) (p : Point)
    (typed : let cv := inputValue n p.name p.universes p.type
      ∀ vs, vs.length = cv.levelParams.length →
        model cv.name vs ∈ˢ ConLeche.Expr.eval model (ConLeche.Level.assign cv.levelParams vs)
          ConLeche.σ₀ ConLeche.ρ₀ cv.type)
    (defined : let cv := inputValue n p.name p.universes p.type
      ∀ value, p.value = .definition value → ∀ vs, vs.length = cv.levelParams.length →
        model cv.name vs = ConLeche.Expr.eval model (ConLeche.Level.assign cv.levelParams vs)
          ConLeche.σ₀ ConLeche.ρ₀ (term (declarationNames n cv.levelParams) id value))
    (pinned : p.name = ConLeche.quotSoundName → p.value = .axiomDecl →
      let cv := inputValue n p.name p.universes p.type
      (ConLeche.quotAt .sound cv).toConstantVal = cv)
    {c : ConLeche.ConstantInfo} (appears : c ∈ (inputPoint n p).constants) :
    ConLeche.ModelOf model c := by
  let cv := inputValue n p.name p.universes p.type
  cases value : p.value <;> simp only [inputPoint,value] at appears
  case axiomDecl =>
    change c ∈ (ConLeche.Declaration.axiomDecl cv).constants at appears
    by_cases sound : p.name = ConLeche.quotSoundName
    · have hp : cv.name = ConLeche.quotSoundName := sound
      rw [ConLeche.Declaration.constants,ite_eq_left hp] at appears
      obtain rfl := List.mem_singleton.mp appears
      intro vs len
      have ok := pinned sound value
      refine ⟨?_,trivial⟩
      change model (ConLeche.quotAt .sound cv).toConstantVal.name vs ∈ˢ _
      rw [ok] at len ⊢
      exact typed vs len
    · have off : cv.name ≠ ConLeche.quotSoundName := sound
      rw [ConLeche.Declaration.constants,ite_eq_right off] at appears
      split at appears
      · contradiction
      · obtain rfl := List.mem_singleton.mp appears
        exact fun vs len => ⟨typed vs len,trivial⟩
  case definition v =>
    let rhs := term (declarationNames n cv.levelParams) id v
    change c ∈ (ConLeche.Declaration.defnDecl cv rhs .abbrev).constants at appears
    rw [ConLeche.Declaration.constants] at appears
    split at appears
    · obtain rfl := List.mem_singleton.mp appears
      exact fun vs len => ⟨typed vs len,trivial⟩
    · obtain rfl := List.mem_singleton.mp appears
      exact fun vs len => ⟨typed vs len,defined v value vs len⟩
  case theoremDecl v =>
    change c ∈ [ConLeche.ConstantInfo.thmInfo cv] at appears
    obtain rfl := List.mem_singleton.mp appears
    exact fun vs len => ⟨typed vs len,trivial⟩
  case opaqueDecl v =>
    change c ∈ [ConLeche.ConstantInfo.axiomInfo cv] at appears
    obtain rfl := List.mem_singleton.mp appears
    exact fun vs len => ⟨typed vs len,trivial⟩

end VLean.TermAdmission
