import Proof.AdmissionSoundness.MinorTyping

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- The motive's declared elimination universe and domain are both tied to the
-- same member as the major. The row closes its index binders in their order.
set_option maxHeartbeats 1600000 in
theorem publishedMotive {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {ps : List Publication} {f : FamilyContext} (member : Admission s j ps)
    (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ps) :
    ∃ (d : Nat) (type : Expr) (indices : List Expr), indices.length = f.indexCount.val ∧
      s.term f.motive = .fvar d type ∧
      ClosePi j.abs (.pi ((s.terms f.params ++ indices).foldl .app (.const f.ind.val (s.universes f.shifted)))
        (.sort (if f.large = 1 then .param 0 else .zero))) indices type := by
  cases member <;> simp [MemberPublication.outputs] at out
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›]
    dsimp only
    have ex (e : Cell) (he) := (v.expressions e (‹s.allStored .expr _› _ he)).1
    have mb := ex motive (by simp)
    have mt := ex motiveTail (by simp)
    have ms := ex motiveSort (by simp)
    have hd := ex indConst (by simp)
    simp only [Store.exprView,‹(s.expr motive).kind = 1›,‹(s.expr motive).y = motiveTy›] at mb
    simp only [Store.exprView,‹(s.expr motiveTail).kind = 6›,‹(s.expr motiveTail).x = majorType›,
      ‹(s.expr motiveTail).y = motiveSort›] at mt
    simp only [Store.exprView,‹(s.expr motiveSort).kind = 2›] at ms
    simp only [Store.exprView,‹(s.expr indConst).kind = 3›,‹(s.expr indConst).x = c›,
      ‹(s.expr indConst).y = shifted›] at hd
    have lv := (v.levels (s.expr motiveSort).x (by assumption)).1
    have tag := ‹(s.level (s.expr motiveSort).x).kind = _›
    have zero := ‹(s.level (s.expr motiveSort).x).x = 0›
    have l : s.decodeLevel (s.expr motiveSort).x = if large = 1 then .param 0 else .zero := by
      rcases ‹IsBit large› with h | h <;> rw [h] at tag ⊢ <;>
        simp only [Store.levelView,tag,zero] at lv <;> exact lv
    have close := ‹j.read (.closePi motiveTail indices motiveTy)›.2
    simp only [Inputs.meaning] at close
    rw [mt.2.2,ms.2,l,appsEq ‹j.read (.apps indConst fullIndices majorType)›.2,
      concatList ‹j.read (.concat params indices fullIndices)›.2,hd.2.2] at close
    exact ⟨_,_,_,((v.exprArrays indices (by apply ‹s.allStored .exprArray _›; simp)).2.1).symm,mb.2.1,close⟩

private theorem noIndexBinders {abs e t} (h : ClosePi abs e [] t) : t = e := by
  generalize he : ([] : List Expr) = xs at h
  cases h with
  | close_pi_nil => rfl
  | close_pi_snoc => simp at he

-- For a member without indices, a fitting major takes the selected motive
-- into the universe specified by the large-elimination bit.
theorem motiveAtMajor {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {ps : List Publication} {f : FamilyContext} (member : Admission s j ps)
    (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ps) (noIdx : f.indexCount.val = 0)
    (names : Names) (index : Nat → Nat) {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} (σ ρ : Nat → V)
    (placed : ∀ d a, s.term f.motive = .fvar d a → σ (index d) ∈ˢ eval M φ σ ρ (term names index a))
    (major : V) (hm : major ∈ˢ appList (M (names.constant f.ind.val)
      ((s.universes f.shifted).map (fun u => (level names u).eval φ)))
      ((s.terms f.params).map (fun x => eval M φ σ ρ (term names index x)))) :
    app (eval M φ σ ρ (term names index (s.term f.motive))) major ∈ˢ
      (univ (if f.large = 1 then φ (names.levelParam 0) else 0) : V) := by
  obtain ⟨d,a,is,len,var,cl⟩ := publishedMotive v member out
  obtain rfl : is = [] := List.length_eq_zero_iff.mp (len.trans noIdx)
  have ty := placed d a var
  rw [noIndexBinders cl,List.append_nil] at ty
  simp only [term,RecursorProof.translateApps,eval_forallE,eval_mkAppN_appList,eval_const,
    List.map_map,Function.comp_def] at ty
  have mem := app_mem_piV ty hm
  rw [var]
  split at mem <;> rename_i h <;> simp only [h,↓reduceIte] <;> exact mem

end VLean.AdmissionSoundness
