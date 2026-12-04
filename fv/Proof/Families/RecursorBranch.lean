import Proof.Families.RecursorArguments

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.AdmissionSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At fitting recursor and constructor arguments, the minor at the
constructor's ordinal returns the motive applied to that constructor. -/
theorem RecursorOpening.Checked.branch {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (family : PlainMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Recursive.Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Recursive.Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs : List V) (j : Fin member.ctors.length)
    (prefixFit : FitsS (teleS m.M φ r.pre.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs)) :
    appList (xs.getD (b.numParams + 1 + j) empty) fs ∈ˢ app (xs.getD b.numParams empty)
      (appList (m.M (n.constant member.ctors[j].index) ((familyFormals b.numUniverses).map φ))
        (xs.take b.numParams ++ fs)) := by
  let c := member.ctors[j]
  let ns := declarationNames n b.recFormals
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let ΓF := withTypes Γ b roles b.formers
  have jM : j.val < r.minors.length := by rw [h.count]; exact j.isLt
  have jE : j.val < r.erasure.length := by rw [h.flags]; exact j.isLt
  have row := h.rows j c r.minors[j.val] r.erasure[j.val] (List.getElem?_eq_getElem j.isLt)
    (List.getElem?_eq_getElem jM) (List.getElem?_eq_getElem jE)
  obtain ⟨ct,fields,pds,domains,d,A,sorts,shift,op,lpd,nf,fo,_,_,_,_,minor,close,_,_⟩ := row.shape
  have order := (orderedOfLocals h.order).left
  have plen := prefixFit.length_eq
  have takeLen : (xs.take b.numParams).length = b.numParams := by
    rw [List.length_take,plen,← o.count]; simp [RecursorOpening.pre]
  have len := ctorFit.length_eq
  rw [List.length_append,takeLen] at len
  have flen : fs.length = fields.length := by rw [nf]; exact Nat.add_left_cancel len
  obtain ⟨raw,both⟩ := placeArguments (order.join fo) (xs ++ fs) (by simp [plen,flen])
  simp only [argumentValues,List.map_append] at both
  change argumentValues raw r.pre ++ argumentValues raw fields = _ at both
  have valP : argumentValues raw r.pre = xs := by
    have eq := congrArg (List.take xs.length) both
    simpa only [List.take_left' (show (argumentValues raw r.pre).length = xs.length by simp [argumentValues,plen]),
      List.take_left] using eq
  have valF : argumentValues raw fields = fs := by rw [valP] at both; exact List.append_cancel_left both
  have prefixList : xs = argumentValues raw o.params ++ raw r.motiveDepth :: argumentValues raw r.minors := by
    simpa [argumentValues,RecursorOpening.pre,RecursorOpening.motive,localDepth] using valP.symm
  have psize : (argumentValues raw o.params).length = b.numParams := by simp [argumentValues,o.count]
  have pv : xs.take b.numParams = argumentValues raw o.params := by rw [prefixList,List.take_left' psize]
  have motiveVal : xs.getD b.numParams empty = raw r.motiveDepth := by simp [prefixList,List.getD_eq_getElem?_getD,psize]
  have minVal : xs.getD (b.numParams + 1 + j) empty = raw d := by
    rw [prefixList,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [psize]; omega),psize,
      show b.numParams+1+j.val-b.numParams = j.val+1 by omega,List.getElem?_cons_succ]
    simp only [argumentValues,List.getElem?_map,List.getElem?_eq_getElem jM,Option.map_some,Option.getD_some,minor,localDepth]
  have inPre : r.minors[j.val] ∈ r.pre := by simp [RecursorOpening.pre,List.getElem_mem]
  have mr := h.readPrefix n raw xs valP rc prefixFit _ inPre
  rw [minor] at mr
  change raw d ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id A) at mr
  have frm := formedShift (cc c (List.getElem_mem ..)) row.formed shift n m staged φ
  have locs := o.opened.sharedLocals m (agreementsAtFormals (Γ := Γ) old b.recFormals)
    (formedShift fc family.formed o.shift n m old φ)
  have size := op.rawMembers m (agreementsAtFormals (Γ := ΓF) staged b.recFormals)
    frm (by simpa using locs) raw (fun _ z => False.elim z)
  have args : argumentValues raw (o.params ++ fields) = xs.take b.numParams ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw o.params ++ argumentValues raw fields = _
    rw [pv,valF]
  have tv : term ns emptyWorld.index ct = T := translatedShift b n _ shift
  have annotations := size (by
    change FitsS (evalTele _ _ _ _ _ (term ns emptyWorld.index ct)) (argumentValues raw _)
    rw [tv,List.length_append,o.count,nf,args]; exact ctorFit)
  have closeRead := reopenBinders (fun _ _ _ _ _ => id) close ns id
  have openedVars := orderedOfLocals fo
  have taken := closeRead.applyValues raw ConLeche.ρ₀ (raw d) mr (by
    intro k B mem
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    have typ := annotations x (List.mem_append_right _ hx)
    have var := openedVars.locals x hx
    rw [var] at eq
    change ConLeche.Expr.fvar (localDepth x) _ = .fvar k B at eq
    obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj eq
    exact typ)
  rw [argumentsEval ns raw _ _ openedVars,valF] at taken
  have target := readApplication (M := m.M) (φ := φ) b n raw c.index (o.params ++ fields) (by
    intro x hx; rcases List.mem_append.mp hx with hp | hf
    · exact order.locals x (List.mem_append_left _ hp)
    · exact openedVars.locals x hf)
  change appList (raw d) fs ∈ˢ app (raw r.motiveDepth) (eval _ _ _ _ (term ns id _)) at taken
  rw [target,args] at taken
  rwa [minVal,motiveVal]

end VLean.Core.Families
