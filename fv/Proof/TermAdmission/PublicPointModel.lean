import Proof.TermAdmission.PublicTermModel
import Proof.TermAdmission.ReservedPointMatches

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness PublicRename
open ConLeche.SetTheory ConLeche.Model

private theorem levelDefined (n : Names) (ps : List ConLeche.Name) (u : Level) (h : lpb u ≤ ps.length) :
    (level (declarationNames n ps) u).allParamsDefined ps = true := by
  induction u <;> simp_all [level,lpb,ConLeche.Level.allParamsDefined,Nat.max_le]
  case param i =>
    have hi : i < ps.length := by omega
    simp [declarationNames,List.getElem?_eq_getElem hi]

theorem termLevelsDefined (n : Names) (ps : List ConLeche.Name) (e : Expr) (h : exprLpb e ≤ ps.length) :
    (term (declarationNames n ps) id e).allLevelParamsDefined ps = true := by
  induction e <;> simp_all [term,exprLpb,ConLeche.Expr.allLevelParamsDefined,Nat.max_le,levelDefined]
  case const c us =>
    intro u hu
    apply levelDefined
    induction us with
    | nil => cases hu
    | cons x xs ih =>
      change max (lpb x) _ ≤ _ at h
      rcases List.mem_cons.mp hu with rfl | mem
      · exact (Nat.max_le.mp h).1
      · exact ih ((Nat.max_le.mp h).2) mem

private theorem trivialReferences (e : Expr) : References (fun _ => True) e := by
  induction e <;> simp_all [References]

theorem quotientSoundInputPinned {ds Γ} (h : Admits ds Γ) {d : Point} (mem : Declaration.point d ∈ ds)
    (name : d.name = ConLeche.quotSoundName) :
    let cv := inputValue (inputNames ds) d.name d.universes d.type
    (ConLeche.quotAt .sound cv).toConstantVal = cv := by
  obtain ⟨prior,_,_,suf,_,step⟩ := pointOrigin h mem
  have hit : Reserved.pointMatches (canonical prior) d = true := by
    cases step with
    | admit _ auth =>
      exact ReservedPointMatches.old_of_non_auto (by rw [name]; decide) (auth (by rw [name]; decide))
  have lookup : ∀ i k, canonical prior i = some k →
      k ∈ [ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName] → (inputNames ds).constant i = k := by
    intro i k authentic _
    exact inputNameAt h (canonicalEntry (canonicalSuffix h suf authentic))
  obtain ⟨_,len,ty⟩ := quotSoundStatement lookup name hit
  let g : ConLeche.Name → ConLeche.Name :=
    fun p => if p = ConLeche.BasisDSL.uN then .num .anonymous 0 else .anonymous
  have renames :
      renameExpr id g (term (declarationNames (inputNames ds) [ConLeche.BasisDSL.uN]) id d.type) =
        term (declarationNames (inputNames ds) (universeNames 1)) id d.type := by
    apply renameTranslatedTerm (P := fun _ => True) _ _ id (trivialReferences _)
    · intros; rfl
    · intro i
      cases i <;> rfl
  dsimp only [inputValue]
  rw [len,name,← renames,ty]
  rfl

theorem HistoryModel.modelOfPublicPoint (V : Type _) [ConLeche.SetTheory V]
    {ds Γ n a base} (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ)
    (unprotected : NestedUnprotected ds)
    {d : Point} (mem : Declaration.point d ∈ ds) {c : ConLeche.ConstantInfo}
    (output : c ∈ (inputPoint (inputNames ds) d).constants) :
    ConLeche.ModelOf (publicValuation V ds n s.model.normalize.M) c := by
  obtain ⟨⟨closed,refs⟩,body⟩ := pointSupported h mem
  obtain ⟨q,typed⟩ := pointTypePublished h mem
  obtain ⟨ci,hit,len,nd,ty⟩ := s.agreements.environment.typeLookup _ _ _ _ typed
  obtain ⟨ci',hit',_,_,reads⟩ := s.normalizedInterprets.2.2.2.2 d mem
  have same : ci' = ci := Option.some.inj (hit'.symm.trans hit)
  subst ci'
  have key : internalName ds n d.name = n.constant d.index :=
    internalNameAt h n (List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton_self _⟩)
  have records (e : Expr) (bound : exprLpb e ≤ d.universes) (support :
      References (fun i => ∃ k, (i,k) ∈ historyEntries ds) e) (vs : List Nat) :=
    evalInputTerm V h n unprotected s.interprets.1 s.model.normalize.M d.universes ci.toConstantVal.levelParams len nd
      support (termLevelsDefined _ _ e (by simpa only [universeNames_length] using bound)) vs
  apply modelOfInputPoint V _ _ d _ _ (fun name _ => quotientSoundInputPinned h mem name) output
  · dsimp only
    intro vs hv
    change (publicValuation V ds n s.model.normalize.M) d.name vs ∈ˢ _
    unfold publicValuation
    rw [key]
    change s.model.normalize.M (n.constant d.index) vs ∈ˢ ConLeche.Expr.eval
      (publicValuation V ds n s.model.normalize.M) (ConLeche.Level.assign (universeNames d.universes) vs)
      ConLeche.σ₀ ConLeche.ρ₀
      (term (declarationNames (inputNames ds) (universeNames d.universes)) id d.type)
    rw [records _ closed.2.2 refs vs,← ty]
    exact (s.model.normalize.const_ty _ _ hit vs (by simpa only [inputValue,universeNames_length,len] using hv)).2
  · dsimp only
    intro value kind vs hv
    have hv' : vs.length = d.universes := by simpa only [inputValue,universeNames_length] using hv
    have bodyEq : d.value.body? = some value := by rw [kind]; rfl
    obtain ⟨ce,inside⟩ := body value bodyEq
    change (publicValuation V ds n s.model.normalize.M) d.name vs = _
    unfold publicValuation
    rw [key]
    change _ = ConLeche.Expr.eval
      (publicValuation V ds n s.model.normalize.M) (ConLeche.Level.assign (universeNames d.universes) vs)
      ConLeche.σ₀ ConLeche.ρ₀
      (term (declarationNames (inputNames ds) (universeNames d.universes)) id value)
    rw [records _ ce.2.2 inside vs]
    simpa only [bodyEq,evaluate] using reads vs hv'

end VLean.TermAdmission
