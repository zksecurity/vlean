import Proof.CoreSoundness.DataAgreement

set_option autoImplicit false
namespace VLean.CoreSoundness.DataWitness
open ConLeche.Model ConLeche.SetModel ConLeche.SetTheory ConLeche.Sem

-- Both fields are propositions as data. The second projection recovers the truth value
-- in every model of this installed block, distinguishing the two constructor applications.
theorem distinctPairs {V : Type _} [ConLeche.SetTheory V] (m : EnvModel V target) :
    appList (m.M (names.constant 10) []) [univ 0,univ 0,unitSet,unitSet] ≠
    appList (m.M (names.constant 10) []) [univ 0,univ 0,unitSet,empty] := by
  let F := m.M pairName []
  let K := m.M pairMk []
  let U := (univ 0 : V)
  have f : F ∈ˢ piV (univ 1) (fun _ => piV (univ 1) (fun _ => univ 1)) :=
    (m.const_ty pairName pairDecl rfl [] rfl).2
  have k : K ∈ˢ piV (univ 1) (fun a => piV (univ 1) (fun b =>
      piV a (fun _ => piV b (fun _ => app (app F a) b)))) :=
    (m.const_ty pairMk pairCtor rfl [] rfl).2
  let φ : ConLeche.Name → Nat := fun _ => 0
  let entry := pairTable.entry 1
  obtain ⟨_,_,_,_,cv,T,found,_,law⟩ :=
    (m.laws.tower_ok φ).entry pairName 1 entry (by rfl)
  change some pairCtor = _ at found
  cases found
  obtain ⟨typed,iota⟩ := law [] rfl
  have u : U ∈ˢ univ 1 := univ_mem_univ 0
  have one : (unitSet : V) ∈ˢ U := unitSet_mem_univ 0
  have f₁ := app_mem_piV f u
  have f₂ := app_mem_piV f₁ u
  have fk : SpineOk F [U,U] := ⟨appliesTo_of_mem_piV f (IsTy_univ 1) u,
    appliesTo_of_mem_piV f₁ (IsTy_univ 1) u,trivial⟩
  have k₁ := app_mem_piV k u
  have k₂ := app_mem_piV k₁ u
  have k₃ := app_mem_piV k₂ one
  have projection (y : V) (hy : y ∈ˢ U) :
      ConLeche.field 2 (appList K [U,U,unitSet,y]) = y := by
    have mem := app_mem_piV k₃ hy
    have ok : SpineOk K [U,U,unitSet,y] :=
      ⟨appliesTo_of_mem_piV k (IsTy_univ 1) u, appliesTo_of_mem_piV k₁ (IsTy_univ 1) u,
       appliesTo_of_mem_piV k₂ (IsTy_univ 0) one, appliesTo_of_mem_piV k₃ (IsTy_univ 0) hy,trivial⟩
    have guard : TowerGuardAt target m.M φ entry [] pairCtor.toConstantVal :=
      .inl ⟨pairDecl.toConstantVal,_,.succ .zero,rfl,rfl,rfl⟩
    have ty := typed [U,U] (appList K [U,U,unitSet,y]) rfl fk (ne_pt_of_mem_univ f₂) mem (.inl guard)
    have field : ConLeche.field 2 (appList K [U,U,unitSet,y]) ∈ˢ U := ty.2.2
    exact iota [U,U,unitSet,y] rfl ok ⟨u,u,one,hy,trivial⟩ (ne_pt_of_mem_univ field)
  intro eq
  apply unitSet_ne_empty (V := V)
  exact (projection unitSet one).symm.trans ((congrArg (ConLeche.field 2) eq).trans (projection empty (empty_mem_univ 0)))

end VLean.CoreSoundness.DataWitness
