import Proof.Families.MutualWalkData

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The selected mutual field walk at an actual constructor prefix is the
checked raw domain at the same parameter and preceding-field values. -/
theorem MutualOpening.typedWalkedValue {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements G.1 G.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    {j : Nat} {field domain walked : Expr} (hit : cl.domains[j]? = some domain) {depth : Nat}
    (walk : MutualFieldWalk opening.annotation G b L.params depth cl.recursiveFields field domain walked)
    (ps prior : List V)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+j) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted)) (ps ++ prior)) :
    eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) opening.depths domain) =
    eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) opening.depths walked) := by
  apply opening.rawTelescope.mutualFieldWalkValue m (agreementsAtFormals (Γ := G) ag b.recFormals) formed
    (by simpa using shared) opening.depths (fun j x h => FieldOpeningAt.position opening.frame h)
    (k := L.params.length+j) ?_ walk (ps ++ prior) fit
  rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact hit

/-- The walk recorded by the certificate at every field position. -/
theorem MutualOpening.fieldWalkAt {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names) {j : Nat} {field domain walked : Expr}
    (fieldAt : cl.fields[j]? = some field) (domainAt : cl.domains[j]? = some domain)
    (walkedAt : cl.walked[j]? = some walked) :
    Nonempty (MutualFieldWalk opening.annotation G b L.params
      (max (arrayFvb cl.fields) (arrayFvb L.prefixVars)) cl.recursiveFields field domain walked) :=
  opening.folded.fieldWalkAt j field domain walked fieldAt domainAt walkedAt

end VLean.Core.Families
