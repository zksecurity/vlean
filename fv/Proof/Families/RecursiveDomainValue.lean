import Proof.Families.RecursivePrefixNormalization
import Proof.Families.RecursiveWalkCandidate

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The selected field walk at an actual constructor prefix is the
checked raw domain at the same parameter and preceding-field values. -/
theorem RecursiveOpening.typedWalkedValue {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    {i : Nat} {field domain walked : Expr} (hit : opening.fieldDomains[i]? = some domain)
    (walk : FieldWalk opening.annotation Γ b member params opening.minimumDepth opening.recursiveFields field domain walked)
    (ps prior : List V)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+i) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted)) (ps ++ prior)) :
    eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) opening.depths domain) =
    eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) opening.depths walked) := by
  apply opening.rawTelescope.fieldWalkValue m (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed
    (by simpa using shared) opening.depths (fun j x h => FieldOpeningAt.position opening.frame h)
    (k := params.length+i) ?_ walk (ps ++ prior) fit
  rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact hit

/-- The normalized fixed-point domain is the checked raw constructor
domain at every fitting prefix of a sized candidate. -/
theorem RecursiveOpening.normalizedDomainValue {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    {i : Nat} {field domain walked : Expr} (hit : opening.fieldDomains[i]? = some domain)
    (walk : FieldWalk opening.annotation Γ b member params opening.minimumDepth opening.recursiveFields field domain walked)
    (M : ConLeche.Name → List Nat → V) (normal : ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, [names.constant member.former.index].contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      appList (m.M (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
        d.toLfp.holeVal φ ps X 0)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+i) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted)) (ps ++ prior)) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    eval M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) ConLeche.ρ₀
      (opening.walkedTerm walked) =
    eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) opening.depths domain) := by
  intro d
  have canonical := opening.candidateWalkedValue injective numParams walk M m.M normal result isorts
    agree literals φ ps prior X count read
  have domainEq := opening.typedWalkedValue m ag φ formed shared hit walk ps prior fit
  calc
    eval M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) ConLeche.ρ₀
        (opening.walkedTerm walked) =
      eval m.M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) ConLeche.ρ₀
        (term (declarationNames names b.recFormals) (recursiveDepth params.length 1 opening.depths) walked) := canonical
    _ = eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
        (term (declarationNames names b.recFormals) opening.depths walked) := by
      have parameters : d.nP = params.length := numParams.symm
      have members : d.k = 1 := rfl
      rw [parameters,members]
      exact evalRecursiveShift _ opening.depths m.M φ params.length 1 ps _ prior (count.trans numParams.symm) walked _
    _ = eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
        (term (declarationNames names b.recFormals) opening.depths domain) := domainEq.symm

end VLean.Core.Families
