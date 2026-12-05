import Proof.Families.IndexedSplit
import Proof.Families.RuleReferences

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- A nonrecursive minor equation is denoted by the lambda it publishes.
Only the prefix of the recursor type is needed, so the subsequent index
binders do not affect its RHS. -/
theorem minorEquationDenoted {prefixVars fields : List Expr} {d : Nat} {B goal rt rhs : Expr}
    (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (order : OrderedBinders prefixVars) (fieldOrder : LocalsAfter fields (arrayFvb prefixVars))
    (hit : .fvar d B ∈ prefixVars) (closedR : rt.fvb = 0) (closedBody : rhs.fvb = 0)
    {t : ConLeche.Expr} (po : OpensAs (prefixVars.map (term ns id)) (term ns id rt) t)
    (closeMinor : ClosePi Abs goal fields B)
    (lam : OpensLambdas ((prefixVars.map (term ns id)) ++ fields.map (term ns id))
      (term ns id rhs) (term ns id (apps (.fvar d B) fields)))
    (typed : WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (term ns id rt)) :
    WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (term ns id rhs) := by
  let pre := prefixVars.map (term ns id)
  let hi := arrayFvb prefixVars
  have tf := translatedNoFvar ns closedR
  have rf := translatedNoFvar ns closedBody
  have t0 := ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) tf
  have r0 := ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) rf
  obtain ⟨_,lp,lf⟩ := lam.splitAt
  have ord := order
  have bound (x) (hx : x ∈ pre) : binderKey x < hi := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have key := ord.locals y hy
    have size := memberFvbBound hy
    conv at size => lhs; arg 1; rw [key]
    conv => lhs; arg 1; arg 3; rw [key]
    exact size
  have below {e : ConLeche.Expr} (he : e.fvarsBelow 0) := ConLeche.Expr.fvarsBelow_mono (Nat.zero_le hi) he
  have tailB := lp.scoped (below r0.fvarsBelow) bound
  have minB := po.domainsBelow (below t0.fvarsBelow) bound d (term ns id B)
    (List.mem_map_of_mem (f := term ns id) hit)
  apply lp.wellDenoted po (orderedFrom ord (fun _ _ => Nat.zero_le _) ns) r0.fvarsBelow t0.fvarsBelow _ _ typed
  intro σ _ ps
  have wt := (WD_fvar_irrel tf ConLeche.σ₀ σ ConLeche.ρ₀).mp typed
  have wtSlots := po.typedBinders wt (fun f mem => by
    have non := ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar tf
    rw [non] at mem; contradiction) ps
  have inPre : ConLeche.Expr.fvar d (term ns id B) ∈ pre :=
    List.mem_map_of_mem (f := term ns id) hit
  have formed := (wtSlots _ _ inPre).1.1
  have value := ps _ _ inPre
  have mf := reopenBinders (fun _ _ _ _ _ => id) closeMinor ns id
  apply lf.wellDenoted mf (orderedFrom (orderedOfLocals fieldOrder) (fun _ => localsAfterDepth fieldOrder) ns)
    tailB minB σ _ formed
  intro τ keep fv
  have depthLt := bound _ inPre
  change d < hi at depthLt
  have old := eval_congr_σ (M := M) (φ := φ) keep ConLeche.ρ₀ minB
  have mem : τ d ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id B) := by rw [keep _ depthLt,old]; exact value
  have wf := (WD_congr_σ (M := M) (φ := φ) keep ConLeche.ρ₀ minB).mpr formed
  have spine := OpensAs.spineOfMember mf τ ConLeche.ρ₀ _ wf mem fv
  change WellDenoted M φ τ ConLeche.ρ₀ (term ns id (fields.foldl .app (.fvar d B)))
  rw [RecursorProof.translateApps]
  refine WD_mkAppN_of_spineOk _ ?_ ?_ spine
  · trivial
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  rw [(orderedOfLocals fieldOrder).locals _ hx]; trivial

theorem IndexedFrame.equationSyntax {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (single : b.members = [member]) (j : Fin member.ctors.length) (n : Names) {E : ConLeche.Env}
    (refs : (member.recursor.translate n b.recFormals).type.constsResolve E = true) :
    let rhs := (blockRule b n member.ctors[j]).rhs
    rhs.constsResolve E = true ∧ (rhs.stripLams (b.recPrefix + member.ctors[j].numFields)).isSome = true := by
  intro rhs
  let ns := declarationNames n b.recFormals
  obtain ⟨minor,flag,hit,_,cert⟩ := o.constructors j
  obtain ⟨_,fields,_,_,_,d,B,_,opening,_,mn,_⟩ := cert.shape
  rw [mn.localExpr] at hit
  have atMinor : .fvar d B ∈ o.prefixVars :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hit))
  have lam := openRuleBinders mn.equationBody ns
  have len := lam.spine
  rw [List.length_map,List.length_append,opening.fieldCount] at len
  change (rhs.stripLams (o.prefixVars.length + member.ctors[j].numFields)).isSome = true at len
  rw [o.prefixLength single] at len
  refine ⟨?_,len⟩
  have openR := reopenBinders (fun _ _ _ _ _ => id) o.recursor.typeShape ns id
  change OpensAs (((o.prefixVars ++ o.indices) ++ [o.major]).map (term ns id)) _ _ at openR
  simp only [List.append_assoc,List.map_append] at openR
  obtain ⟨_,pre⟩ := openR.first
  have all := pre.references refs
  have minorRefs : (term ns id B).constsResolve E = true :=
    all (term ns id (.fvar d B)) (List.mem_map_of_mem (f := term ns id) atMinor)
  have fieldRefs := (reopenBinders (fun _ _ _ _ _ => id) mn.typeShape ns id).references minorRefs
  apply lam.references
  · rw [mn.localExpr,apps,RecursorProof.translateApps]
    exact applicationResolves _ _ minorRefs fieldRefs
  · rw [List.map_append]; intro x hx; exact (List.mem_append.mp hx).elim (all x) (fieldRefs x)

theorem IndexedFrame.computeEquation {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (j : Fin member.ctors.length)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs : List V)
    (typed : WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (prefixFit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs)) :
    let rhs := evalS m.M φ (blockRule b n member.ctors[j]).rhs
    appList rhs (xs ++ fs) = appList (xs.getD (b.numParams+1+j) empty) fs ∧ SpineOk rhs (xs ++ fs) := by
  intro rhs
  let ns := declarationNames n b.recFormals
  obtain ⟨minor,flag,hit,_,cert⟩ := o.constructors j
  obtain ⟨_,fields,_,_,_,d,B,_,opening,_,mn,_⟩ := cert.shape
  obtain ⟨raw,vp,vf,_,_,types⟩ :=
    o.constructorArguments family openFormer j cert opening fc cc rc n m old staged φ xs fs prefixFit ctorFit
  have lam := openRuleBinders mn.equationBody ns
  rw [mn.localExpr] at hit
  rw [mn.localExpr,List.map_append] at lam
  have inPre : .fvar d B ∈ o.prefixVars :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hit))
  have openR := reopenBinders (fun _ _ _ _ _ => id) o.recursor.typeShape ns id
  change OpensAs (((o.prefixVars ++ o.indices) ++ [o.major]).map (term ns id)) _ _ at openR
  simp only [List.append_assoc,List.map_append] at openR
  obtain ⟨_,pre⟩ := openR.first
  have order : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have denoted := minorEquationDenoted ns order opening.fieldOrder inPre rc.1 rhsClosed.1 pre mn.typeShape lam typed
  have closed := translatedNoFvar ns rhsClosed.1
  have wd := (WD_fvar_irrel closed ConLeche.σ₀ raw ConLeche.ρ₀).mp denoted
  rw [← List.map_append] at lam
  change OpensLambdas ((o.prefixVars ++ fields).map (term ns id)) _ _ at lam
  have compute := lam.beta raw ConLeche.ρ₀ types wd
  have value : eval m.M φ raw ConLeche.ρ₀ (term ns id member.ctors[j].rhs) = rhs :=
    eval_fvar_irrel closed raw ConLeche.σ₀ ConLeche.ρ₀
  have args : argumentValues raw (o.prefixVars ++ fields) = xs ++ fs := by
    simpa only [← vp,← vf,argumentValues,List.map_append]
  rw [argumentsEval ns raw _ _ (order.join opening.fieldOrder),args,value] at compute
  have placement : xs = argumentValues raw o.params ++ raw o.motiveDepth :: argumentValues raw o.minors := by
    simpa [argumentValues,IndexedFrame.prefixVars,IndexedFrame.motive,localDepth] using vp.symm
  have plen : (argumentValues raw o.params).length = b.numParams := by simp [argumentValues,o.former.paramCount]
  have atMinor : xs.getD (b.numParams+1+j) empty = raw d := by
    rw [placement,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [plen]; omega),plen,
      show b.numParams+1+j.val-b.numParams = j.val+1 by omega,List.getElem?_cons_succ]
    simp only [argumentValues,List.getElem?_map,hit,Option.map_some,Option.getD_some,localDepth]
  unfold apps at compute
  rw [RecursorProof.translateApps,eval_mkAppN_appList,argumentsEval ns raw _ _ (orderedOfLocals opening.fieldOrder),vf] at compute
  rw [atMinor]
  exact compute

end VLean.Core.Families
