import Spec.CoreSoundness.Recursor
import Proof.CoreSoundness.Recursor
import Proof.CoreSoundness.TypingKit
import Proof.CoreSoundness.Strings
import ConLeche.Model.Rules.IotaSound
import ConLeche.Verify.Rules.RedBridge

set_option autoImplicit false
namespace VLean.CoreSoundness.RecursorProof
open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
variable {V : Type _} [ConLeche.SetTheory V] {s : Environment} {n : Names} {env : ConLeche.Env}
variable {ds : RecursorRows.Declarations} {φ : ConLeche.Name → Nat}

private theorem pis {e t : Expr} {k : Nat} (h : PiTail e k t) (n : Names) :
    ((term n id e).peelPis k).isSome = true := by
  induction h <;> simp_all [term,ConLeche.Expr.peelPis]

private theorem resultSort {e : Expr} {k : Nat} {u : Level} (h : PiTail e k (.sort u)) (n : Names) :
    ConLeche.formerResSort (term n id e) = some (level n u) := by
  have res {e t : Expr} {k : Nat} (h : PiTail e k t) :
      (term n id e).piResult = (term n id t).piResult := by
    induction h <;> simp_all [term,ConLeche.Expr.piResult]
  simp [ConLeche.formerResSort,res h,term,ConLeche.Expr.piResult]

private theorem neverZero {u : Level} (h : Pos u) (n : Names) :
    (level n u).zeronessOf = .never := by
  induction h with
  | lp_succ => rfl
  | lp_max_l _ _ _ ih => simp only [level,ConLeche.Level.zeronessOf,ih]; rfl
  | lp_max_r a _ _ ih =>
    simp only [level,ConLeche.Level.zeronessOf,ih]
    cases (level n a).zeronessOf <;> rfl
  | lp_imax _ _ _ ih => exact ih

private theorem leftBound (xs : List Expr) (e : Expr) :
    e.lbr ≤ (xs.foldl Expr.app e).lbr := by
  induction xs generalizing e with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih (.app e x))

private theorem appAppend (xs ys : List ConLeche.Expr) (e : ConLeche.Expr) :
    ConLeche.Expr.mkAppN e (xs ++ ys) = (ConLeche.Expr.mkAppN e xs).mkAppN ys := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih => exact ih (.app e x)

private theorem run (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (ra : RecursorAgreement s ds n env) (w : World) {e out : Expr} (d : RecursorRows.Row)
    (pre : RecursorRows.Prefix s ds e d) (pub : RecursorRows.Public s ds d)
    (ctor : RecursorRows.CtorSpine d) (fire : RecursorRows.Fire ds d out) (data : IotaData s ds d)
    (cl : closedPair e out) (step : RedSem m.M φ w.depth (term n w.index d.major) (term n w.index d.reduced)) :
    RedSem m.M φ w.depth (term n w.index e) (term n w.index out) := by
  obtain ⟨kind,_,sp,rd⟩ := pre
  obtain ⟨c,j,q,ar,p,count,rt,rest,ft,u,ord,cd,recTy,rTail,famTy,fTail,pos⟩ := data
  obtain ⟨_,_,_,item,substR,outEq⟩ := fire
  obtain ⟨cv,isK,rules,rec⟩ := ra.recLookup _ _ _ _ kind rd
  obtain ⟨cc,nf,ck⟩ := ra.ctorLookup _ _ _ _ _ _ pub.1 ord cd
  obtain ⟨cf,caps,fam⟩ := ra.familyLookup _ _ _ ord
  obtain ⟨rl,sel,fields,rhs,cmpAr⟩ := ra.itemLookup _ _ _ _ _ _ _ _ _ _ item rec
  obtain ⟨ci,hi,arity,nd,rtEq⟩ := ag.typeLookup _ _ _ _ recTy
  rw [rec] at hi
  cases hi
  obtain ⟨ci,hi,_,_,ftEq⟩ := ag.typeLookup _ _ _ _ famTy
  rw [fam] at hi
  cases hi
  change cv.type = _ at rtEq
  change cf.type = _ at ftEq
  change cv.levelParams.length = _ at arity
  obtain ⟨rh,ras⟩ := spineAgreement n w.index _ _ _ sp
  obtain ⟨kh,kas⟩ := spineAgreement n w.index _ _ _ ctor
  let tr := term n w.index
  let us := d.levels.map (level n)
  let preArgs := (d.prefix ++ d.indices).map tr
  let call := ConLeche.Expr.mkAppN (.const (n.constant d.recSlot) us) (preArgs ++ [tr d.major])
  have callArgs : call.getAppArgs = preArgs ++ [tr d.major] := by simp [call,ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs]
  have preLen : preArgs.length = d.prefix.length + d.indices.length := by simp [preArgs]
  have hlv : us.length = cv.levelParams.length := by simp [us,arity]
  have hcase : ∀ levs : List ConLeche.Level, levs.length = cf.levelParams.length →
      FamNZ env m.M φ cc levs := by
    intro levs len
    obtain ⟨_,hd⟩ := m.wf.ctorHead ck
    refine ⟨cf,caps,by simp [ctorTypeFamily,hd,ConLeche.ctorFamily,fam],len.symm,Or.inl ?_⟩
    simp [ConLeche.formerNeverZero,ConLeche.formerZ,ftEq,resultSort fTail,neverZero pos,
      ConLeche.Level.substPW,ConLeche.PropWhen.bindZ,ConLeche.PropWhen.isNever]
  have recStep := Red.iota_app_sound (φ := φ) (e := call) (major := tr d.reduced) (c3 := false)
    (residual := .bvar 0) m (by simp [call,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppFn]) rec
    (by simp [callArgs,preLen]) hlv (by
      simpa [callArgs,← preLen,List.getD_eq_getElem?_getD] using step) kh ck sel
    (by simp [tr,kas,fields]) (fun _ _ => hcase _ (cmpAr _ _ _ _ _ _ _ ord ck fam _ _))
    (fun h => nomatch h) (fun h => nomatch h) (teleArity_sound (by
      rw [callArgs,List.length_append,preLen,rtEq]
      apply ConLeche.Rules.peelPis_isSome_instantiateLevelParams
      exact pis rTail _)) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (m.ctor_arity _ _ _ _ _ ck)
  have tailBound := Nat.le_trans (leftBound d.prefix d.shifted)
    (Nat.le_trans (leftBound d.fields _) (leftBound d.tail _))
  rw [← outEq,cl.2] at tailBound
  have sf := closedFrame n w.index w.depth d.shifted (universeClosed substR) (by omega)
  have shift : RedSem m.M φ w.depth (rl.rhs.instantiateLevelParams cv.levelParams us) (tr d.shifted) := by
    intro _
    refine ⟨sf.1,sf.2 _,?_⟩
    intro σ _ den _
    obtain ⟨eq,wd⟩ := instanceSem (M := m.M) (φ := φ) n w.index _ nd arity.symm substR σ ConLeche.ρ₀
    rw [rhs] at den ⊢
    exact ⟨wd.mpr den,eq.symm⟩
  have before : call.getAppArgs.take d.prefix.length = d.prefix.map tr := by
    rw [callArgs]
    simp only [preArgs,List.map_append,List.append_assoc]
    rw [← List.length_map (f := tr) (as := d.prefix)]
    exact List.take_left
  have after : (tr d.reduced).getAppArgs.drop d.ctorPrefix.length = d.fields.map tr := by
    simp [tr,kas]
  rw [before,after] at recStep
  have extended := Red.appSpine_sound (Red.trans_sound recStep
    (Red.appSpine_sound shift (d.prefix.map tr ++ d.fields.map tr))) (d.tail.map tr)
  have es := (ConLeche.Expr.mkAppN_getApp (tr e)).symm
  change (tr e).getAppFn = _ at rh
  change (tr e).getAppArgs = _ at ras
  rw [rh,ras] at es
  rw [outEq,translateApps,translateApps,translateApps]
  change RedSem _ _ _ (tr e) _
  rw [es]
  simpa only [call,preArgs,tr,us,List.map_append,appAppend,term,List.map_cons,List.map_nil] using extended

theorem sound (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (ra : RecursorAgreement s ds n env) (w : World) {e out : Expr} (h : IotaReduction s ds e out) :
    RedSem m.M φ w.depth (term n w.index e) (term n w.index out) := by
  cases h with
  | red_iota row pre step pub _ ctor fire data cl
  | red_iota_succ _ row pre step pub _ _ ctor fire data cl =>
    exact run m ag ra w row pre pub ctor fire data cl (redOr ag w step)
  | red_iota_string ex str row pre lit expansion step pub ctor fire data cl =>
    have exp : RedSem m.M φ w.depth (term n w.index (.strLit str)) (term n w.index ex) := by
      rw [expansionTerm ag _ expansion]; exact Red.strLit_soundU.cond
    exact run m ag ra w row pre pub ctor fire data cl (Red.trans_sound (redOr ag w lit)
      (Red.trans_sound exp (redOr ag w step)))

end VLean.CoreSoundness.RecursorProof
