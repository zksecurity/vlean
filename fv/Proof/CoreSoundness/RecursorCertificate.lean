import Proof.CoreSoundness.RecursiveStructure
import Proof.CoreSoundness.Iota
import Spec.CoreSoundness.RecursiveRecursor
import ConLeche.Model.Rules.CertsSound

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open VLean.Core.Recursive (Fact)
open RecursorProof
variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {facts : Fact → Prop} {ds : RecursorRows.Declarations}

theorem peel {cert : Expr → Expr → Prop} {t out : Expr} {xs : List Expr}
    (h : PeelArgs cert t xs out) (n : Names) (r : Nat → Nat) :
    ConLeche.piResidual (term n r t) (xs.map (term n r)) = some (term n r out) := by
  induction h with
  | nil => rfl
  | step a b next x out xs _ inst _ ih => simpa [term,ConLeche.piResidual,instOne inst] using ih

theorem peelScope {cert : Expr → Expr → Prop} {t out : Expr} {xs : List Expr} {P : Nat → Prop}
    (h : PeelArgs cert t xs out) (st : Scoped P t) (sx : ∀ x ∈ xs, Scoped P x) : Scoped P out := by
  induction h with
  | nil => exact st
  | step a b next x out xs _ inst _ ih =>
    exact ih (substScope inst _ st.2 (fun y hy => by simpa using List.mem_singleton.mp hy ▸ sx x (by simp)))
      (fun x hx => sx x (List.mem_cons_of_mem _ hx))

theorem plainScope {e t : Expr} {us : List Level} (h : LInst e us t) : t.fvb = 0 := by
  induction h <;> simp_all [Expr.fvb]

theorem certificates {t out : Expr} {xs : List Expr}
    (h : PeelArgs (fun x a => ∃ t, Core.Recursive.Check facts x t ∧ (t ≠ a → ∃ mode, Core.Recursive.DefEq facts t a mode)) t xs out)
    (ih : ∀ {i}, facts i → Motive m n φ i) (w : World) (st : Scoped w.available t)
    (sx : ∀ x ∈ xs, Scoped w.available x) :
    CertsFSem m.M φ w.depth (term n w.index t) (xs.map (term n w.index)) := by
  induction h with
  | nil => exact CertsF.nil_sound
  | step a b next x out xs arg inst rest recur =>
    obtain ⟨ty,check,cmp⟩ := arg
    have scx := sx x (by simp)
    apply CertsF.cert_sound ((ih check).2 w scx).1 ((opt fun ne => (cmp ne).elim (fun _ h => ih h)) w ((ih check).1 _ scx) st.1)
    rw [← instOne inst]
    exact recur (substScope inst _ st.2 (fun y hy => by simpa using List.mem_singleton.mp hy ▸ scx))
      (fun x hx => sx x (List.mem_cons_of_mem _ hx))

private theorem spineBound {e f x : Expr} {xs : List Expr} (sp : Spine e f xs) (hx : x ∈ xs) :
    x.lbr ≤ e.lbr := by
  induction sp with
  | spine_head => contradiction
  | spine_app _ _ _ _ _ ih =>
    rcases List.mem_append.mp hx with mem | last
    · exact Nat.le_trans (ih mem) (Nat.le_max_left _ _)
    · exact List.mem_singleton.mp last ▸ Nat.le_max_right _ _

theorem fireCertified (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (ra : RecursorAgreement s ds n env) (da : RecursorDomainAgreement s ds n env)
    (ih : ∀ {i}, facts i → Motive m n φ i) (w : World) {e out : Expr} (d : RecursorRows.Row)
    (pre : RecursorRows.Prefix s ds e d) (pub : RecursorRows.Public s ds d) (ctor : RecursorRows.CtorSpine d)
    (fire : RecursorRows.Fire ds d out) (data : IotaCertificate s ds facts d)
    (cl : closedPair e out) (sc : Scoped w.available e) (scm : Scoped w.available d.reduced)
    (step : RedSem m.M φ w.depth (term n w.index d.major) (term n w.index d.reduced)) :
    RedSem m.M φ w.depth (term n w.index e) (term n w.index out) := by
  obtain ⟨c,j,q,rt,rest,rty,dom,body,ct,cty,res,vs,ps,is,rps,ris,head,ord,cd,recTy,rTail,ri,rpeel,
    dhead,nps,levels,pairs,ctorTy,ci,cpeel,idx⟩ := data
  obtain ⟨kind,_,sp,rd⟩ := pre
  obtain ⟨_,_,_,item,substR,outEq⟩ := fire
  obtain ⟨cv,isK,rules,rec⟩ := ra.recLookup _ _ _ _ kind rd
  obtain ⟨cc,nf,ck⟩ := ra.ctorLookup _ _ _ _ _ _ pub.1 ord cd
  obtain ⟨cf,caps,fam⟩ := ra.familyLookup _ _ _ ord
  obtain ⟨rl,sel,fields,rhs,_⟩ := ra.itemLookup _ _ _ _ _ _ _ _ _ _ item rec
  obtain ⟨cvr,hi,arity,nd,rtEq⟩ := ag.typeLookup _ _ _ _ recTy
  rw [rec] at hi
  cases hi
  change cv.type = _ at rtEq
  change cv.levelParams.length = _ at arity
  obtain ⟨cvc,hc,car,cnd,ctEq⟩ := ag.typeLookup _ _ _ _ ctorTy
  rw [ck] at hc
  cases hc
  change cc.type = _ at ctEq
  change cc.levelParams.length = _ at car
  obtain ⟨rh,ras⟩ := spineAgreement n w.index _ _ _ sp
  obtain ⟨kh,kas⟩ := spineAgreement n w.index _ _ _ ctor
  obtain ⟨dh,das⟩ := spineAgreement n w.index _ _ _ dhead
  let tr := term n w.index
  let us := d.levels.map (level n)
  let preArgs := (d.prefix ++ d.indices).map tr
  let call := ConLeche.Expr.mkAppN (.const (n.constant d.recSlot) us) (preArgs ++ [tr d.major])
  let ctorArgs := (d.ctorPrefix ++ d.fields).map tr
  let major := ConLeche.Expr.mkAppN (.const (n.constant d.ctorSlot) (vs.map (level n))) ctorArgs
  have callArgs : call.getAppArgs = preArgs ++ [tr d.major] := by simp [call,ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs]
  have preLen : preArgs.length = d.prefix.length + d.indices.length := by simp [preArgs]
  have hlv : us.length = cv.levelParams.length := by simp [us,arity]
  have cargs : major.getAppArgs = ctorArgs := by simp [major,ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs]
  have lev : (d.ctorLevels.map (level n)).map (ConLeche.Level.eval φ) = (vs.map (level n)).map (ConLeche.Level.eval φ) := by
    rcases levels with h | h
    · rw [h]
    · simpa only [List.map_map,Function.comp_def,readLevel] using arrayValue (fun i => φ (n.levelParam i)) h
  have same : ProjectionLevels.view φ (tr d.reduced) = ProjectionLevels.view φ major := by
    have form := (ConLeche.Expr.mkAppN_getApp (tr d.reduced)).symm
    change (tr d.reduced).getAppFn = _ at kh
    change (tr d.reduced).getAppArgs = _ at kas
    rw [kh,kas] at form
    rw [form,ProjectionLevels.viewApps,ProjectionLevels.viewApps]
    have eq := congrArg (List.map numberLevel) lev
    simp only [List.map_map,Function.comp_def] at eq
    simp only [term,ProjectionLevels.view,List.map_map,Function.comp_def,eq,tr,ctorArgs]
  have rv := (plainView n w.index _ _ nd arity.symm ri).symm
  have ctv := (plainView n w.index _ _ cnd car.symm ci).symm
  rw [← rtEq] at rv
  rw [← ctEq] at ctv
  change cc.type.instantiateLevelParams cc.levelParams (vs.map (level n)) = term n w.index cty at ctv
  have dr := peel rpeel n w.index
  rw [← rv] at dr
  have cmp := da.domain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd item ord cd rec ck sel us preArgs (tr d.major)
    _ _ _ hlv preLen (by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      have bound := spineBound sp (List.mem_append_left _ (List.mem_append_left _ hx))
      rw [cl.1] at bound
      rw [ConLeche.Expr.looseBVarsBounded_iff,boundedTerm]
      simpa using bound) dr dh
  rw [← callArgs] at cmp
  have cr := peel cpeel n w.index
  rw [← ctv] at cr
  have spre (x) (hx : x ∈ d.prefix ++ d.indices) := StructureProof.spineScope sp sc (List.mem_append_left _ (List.mem_append_left _ hx))
  have sargs (x) (hx : x ∈ d.ctorPrefix ++ d.fields) := StructureProof.spineScope ctor scm hx
  have sd := (peelScope rpeel (closedScope _ (plainScope ri)) spre).1
  have params := comparedValues (compare := fun x y => ∃ k, facts (.defeq x y k)) (fun x y h => h.elim (fun k step => ih (i := .defeq x y k) step)) w pairs (fun _ hx => sargs _ (List.mem_append_left _ hx))
    (fun _ hx => StructureProof.spineScope dhead sd (List.mem_append_left _ hx))
  have recStep := Red.iota_app_sound (φ := φ) (e := call) (major := major) (usj := vs.map (level n)) (c3 := true) (residual := tr res) m
    (by simp [call,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppFn]) rec (by simp [callArgs,preLen]) hlv (by
      simpa [callArgs,← preLen,List.getD_eq_getElem?_getD] using Red.trans_sound step (ProjectionLevels.sameReduction same))
    (by simp [major,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppFn]) ck sel
    (by simp [cargs,ctorArgs,fields]) (fun h => nomatch h) (fun _ => by rw [cmp]; exact ConLeche.isEquivList_self _)
    (fun _ => by rw [cmp,cargs,das]; simpa [ctorArgs,List.map_append,← nps,tr] using params)
    (teleArity_sound (by rw [callArgs,List.length_append,preLen,rtEq]
                         apply ConLeche.Rules.peelPis_isSome_instantiateLevelParams; exact pis rTail _))
    (fun _ => by rw [cargs,ctv]; exact certificates cpeel @ih w (closedScope _ (plainScope ci)) sargs)
    (fun _ _ => by rw [cargs]; exact cr)
    (fun _ diff => by
      obtain ⟨spres,count,rpairs⟩ := idx (by intro h; simp [h] at diff)
      have sr := peelScope cpeel (closedScope _ (plainScope ci)) sargs
      have iv := comparedValues (compare := fun x y => ∃ k, facts (.defeq x y k)) (fun x y h => h.elim (fun k step => ih (i := .defeq x y k) step)) w rpairs (fun _ hx => StructureProof.spineScope spres sr (List.mem_append_right _ hx))
        (fun _ hx => spre _ (List.mem_append_right _ hx))
      rw [(spineAgreement n w.index _ _ _ spres).2,callArgs,← preLen,List.take_left]
      simpa [preArgs,tr,List.map_append,← count] using iv)
    (m.ctor_arity _ _ _ _ _ ck)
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
  have after : major.getAppArgs.drop d.ctorPrefix.length = d.fields.map tr := by
    simp [cargs,ctorArgs,tr]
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

end VLean.Core.Recursive
