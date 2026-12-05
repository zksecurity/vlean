import Proof.Families.IndexedEndpoint
import Proof.Families.RuleBinders

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At a fitting prefix and constructor spine, read the free variables
of one minor equation in a single valuation. -/
theorem IndexedFrame.constructorArguments {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (j : Fin member.ctors.length) {fields pds domains indices : List Expr} {shifted minor : Expr} {flag : Bool}
    (cert : let F := withTypes Γ b roles b.formers; let R := withTypes Γ b roles b.entries;
      IndexedConstructor ann F R b member member.ctors[j] o.params o.prefixVars o.motive minor o.blockLevel flag)
    (op : IndexedConstructorOpening ann (withTypes Γ b roles b.formers) b member member.ctors[j]
      o.params fields o.prefixVars pds domains indices shifted)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs : List V)
    (prefixFit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs)) :
    let ns := declarationNames n b.recFormals
    ∃ raw : Nat → V, argumentValues raw o.prefixVars = xs ∧ argumentValues raw fields = fs ∧
      xs.take b.numParams = argumentValues raw o.params ∧
      xs.getD b.numParams empty = raw o.motiveDepth ∧
      BinderMembers (M := m.M) (φ := φ) raw ConLeche.ρ₀ ((o.prefixVars ++ fields).map (term ns id)) := by
  intro ns
  let c := member.ctors[j]
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let ΓF := withTypes Γ b roles b.formers
  have order : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have plen := prefixFit.length_eq
  have takeLen : (xs.take b.numParams).length = b.numParams := by
    rw [List.length_take,plen,← o.former.paramCount]; simp [IndexedFrame.prefixVars]
  have len := ctorFit.length_eq
  rw [List.length_append,takeLen] at len
  have flen : fs.length = fields.length := by rw [op.fieldCount]; exact Nat.add_left_cancel len
  obtain ⟨raw,both⟩ := placeArguments (order.join op.fieldOrder) (xs ++ fs) (by simp [plen,flen])
  have both : argumentValues raw o.prefixVars ++ argumentValues raw fields = xs ++ fs := by
    simpa only [argumentValues,List.map_append] using both
  have valP : argumentValues raw o.prefixVars = xs := by
    have eq := congrArg (List.take xs.length) both
    simpa only [List.take_left' (show (argumentValues raw o.prefixVars).length = xs.length by simp [argumentValues,plen]),
      List.take_left] using eq
  have valF : argumentValues raw fields = fs := by rw [valP] at both; exact List.append_cancel_left both
  have prefixList : xs = argumentValues raw o.params ++ raw o.motiveDepth :: argumentValues raw o.minors := by
    simpa [argumentValues,IndexedFrame.prefixVars,IndexedFrame.motive,localDepth] using valP.symm
  have psize : (argumentValues raw o.params).length = b.numParams := by simp [argumentValues,o.former.paramCount]
  have pv : xs.take b.numParams = argumentValues raw o.params := by rw [prefixList,List.take_left' psize]
  have motiveVal : xs.getD b.numParams empty = raw o.motiveDepth := by simp [prefixList,List.getD_eq_getElem?_getD,psize]
  have frm := formedShift cc cert.formed op.shift n m staged φ
  have locs := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) old b.recFormals)
    (formedShift fc family.formed o.former.shift n m old φ)).take o.params.length
  rw [List.take_append_length] at locs
  have size := op.telescope.rawMembers m (agreementsAtFormals (Γ := ΓF) staged b.recFormals)
    frm (by simpa only [List.take_append_length] using locs) raw (fun _ z => False.elim z)
  have args : argumentValues raw (o.params ++ fields) = xs.take b.numParams ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw o.params ++ argumentValues raw fields = _
    rw [pv,valF]
  have tv : term ns emptyWorld.index shifted = T := translatedShift b n _ op.shift
  have annotations := size (by
    change FitsS (evalTele _ _ _ _ _ (term ns emptyWorld.index shifted)) (argumentValues raw _)
    rw [tv,List.length_append,o.former.paramCount,op.fieldCount,args]; exact ctorFit)
  refine ⟨raw,valP,valF,pv,motiveVal,?_⟩
  intro k B mem
  obtain ⟨x,hx,var⟩ := List.mem_map.mp mem
  have typ := (List.mem_append.mp hx).elim (o.readPrefix n φ raw xs valP rc prefixFit x)
    (fun hx => annotations x (List.mem_append_right _ hx))
  rw [(order.join op.fieldOrder).locals _ hx] at var
  change ConLeche.Expr.fvar (localDepth x) _ = .fvar k B at var
  obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj var
  exact typ

theorem constructorIndexValues {E : ConLeche.Env} (m : EnvModel V E)
    {D : LfpDatum V} (recorded : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k)
    {cv : ConLeche.ConstantVal} {parent : ConLeche.Name}
    (found : E.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) parent))
    (closed : cv.type.hasFvar = false) {ds raw : List ConLeche.Expr}
    (strip : cv.type.stripPis (D.nP + D.nF c j) = some (ds,
      ConLeche.Expr.mkAppN (.const parent (D.lps.map .param)) (ConLeche.structPsAt (D.nF c j) D.nP ++ raw)))
    {φ : ConLeche.Name → Nat} {ps fs : List V} (params : FitsS (D.params φ) ps)
    {i : V} (fit : D.HFits φ ps (D.carrier φ ps) i c j fs) (σ : Nat → V) :
    raw.map (eval m.M φ σ (pushList (ps ++ fs) ConLeche.ρ₀)) = projList (D.nIdx c) i := by
  have body : piBody (D.nF c j) (piBody D.nP cv.type) =
      ConLeche.Expr.mkAppN (.const parent (D.lps.map .param)) (ConLeche.structPsAt (D.nF c j) D.nP ++ raw) := by
    rw [← piBody_add,← stripPis_snd_eq_piBody _ strip]
  have noVar := hasFvar_piBody (D.nF c j) (hasFvar_piBody D.nP closed)
  have noVar' : ∀ a ∈ raw, a.hasFvar = false := by
    intro a ha
    apply hasFvar_getAppArgs _ noVar a
    simp only [body, ConLeche.Expr.getAppArgs_mkAppN, ConLeche.Expr.getAppArgs, List.nil_append]
    exact List.mem_append_right _ ha
  have read := (m.lfp_ok D recorded).2.2.2.2.2.2 c hc j fit.1 cv parent found φ ps fs params fit.2.1
  simp only [body,ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append,
    List.drop_left' (show (ConLeche.structPsAt (D.nF c j) D.nP).length = D.nP by simp [ConLeche.structPsAt])] at read
  have normalized : raw.map (eval m.M φ σ (pushList (ps ++ fs) ConLeche.ρ₀)) =
      raw.map (eval m.M φ ConLeche.σ₀ (pushList fs (pushList ps ConLeche.ρ₀))) := by
    rw [pushList_append]
    exact List.map_congr_left (fun a h => eval_fvar_irrel (noVar' a h) _ _ _)
  rw [normalized, read]
  apply List.ext_getElem (fit.2.2.1.trans (projList_length ..).symm)
  intro k hk hk'
  rw [projList_get _ _ _ (by simpa only [projList_length] using hk')]
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some] using
    fit.2.2.2 k (by simpa only [projList_length] using hk')

/-- The selected minor returns the motive at the constructor's actual result indices. -/
theorem IndexedFrame.branch {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (j : Fin member.ctors.length)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs is : List V)
    (prefixFit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs))
    {ds rawIndices : List ConLeche.Expr}
    (stored : (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams+member.ctors[j].numFields) = some (ds,
      ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt member.ctors[j].numFields b.numParams ++ rawIndices)))
    (read : ∀ σ, rawIndices.map (eval m.M φ σ (pushList (xs.take b.numParams ++ fs) ConLeche.ρ₀)) = is) :
    appList (xs.getD (b.numParams+1+j) empty) fs ∈ˢ appList (xs.getD b.numParams empty)
      (is ++ [appList (m.M (n.constant member.ctors[j].index) ((familyFormals b.numUniverses).map φ))
        (xs.take b.numParams ++ fs)]) := by
  let ns := declarationNames n b.recFormals
  obtain ⟨minor,flag,hit,_,cert⟩ := o.constructors j
  obtain ⟨shifted,fields,pds,domains,indices,d,B,sorts,opening,_,minorShape,_⟩ := cert.shape
  obtain ⟨raw,vp,vf,pv,mot,types⟩ :=
    o.constructorArguments family openFormer j cert opening fc cc rc n m old staged φ xs fs prefixFit ctorFit
  have order : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have inPre : minor ∈ o.prefixVars := by
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hit))
  rw [minorShape.localExpr] at inPre hit
  have placement : xs = argumentValues raw o.params ++ raw o.motiveDepth :: argumentValues raw o.minors := by
    simpa [argumentValues,IndexedFrame.prefixVars,IndexedFrame.motive,localDepth] using vp.symm
  have plen : (argumentValues raw o.params).length = b.numParams := by simp [argumentValues,o.former.paramCount]
  have atMinor : xs.getD (b.numParams+1+j) empty = raw d := by
    rw [placement,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [plen]; omega),plen,
      show b.numParams+1+j.val-b.numParams = j.val+1 by omega,List.getElem?_cons_succ]
    simp only [argumentValues,List.getElem?_map,hit,Option.map_some,Option.getD_some,localDepth]
  have fitMinor := types d (term ns id B) (List.mem_map.mpr ⟨_,List.mem_append_left _ inPre,rfl⟩)
  have readPi := reopenBinders (fun _ _ _ _ _ => id) minorShape.typeShape ns id
  have fit := readPi.applyValues raw ConLeche.ρ₀ (raw d) fitMinor (fun k A h =>
    types k A (List.map_append ▸ List.mem_append_right _ h))
  have forFields := orderedOfLocals opening.fieldOrder
  rw [argumentsEval ns raw _ _ forFields,vf] at fit
  have subset : List.Sublist (o.params ++ fields) (o.prefixVars ++ fields) := by
    exact (List.sublist_append_left o.params (o.motive :: o.minors)).append (List.Sublist.refl fields)
  have both : OrderedBinders (o.params ++ fields) :=
    ⟨fun x h => (order.join opening.fieldOrder).locals _ (subset.subset h),
      List.Pairwise.sublist (subset.map localDepth) (order.join opening.fieldOrder).increasing⟩
  have readIdx := cert.resultValues opening n both
    (φ := φ) (M := m.M) raw (by simpa only [o.former.paramCount] using stored)
  rw [argumentValues,List.map_append,← argumentValues,← argumentValues,← pv,vf,read raw] at readIdx
  have target := readApplication (M := m.M) (φ := φ) b n raw member.ctors[j].index (o.params ++ fields) (by
    intro x h
    exact both.locals _ h)
  change appList (raw d) fs ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id
    (.app (apps o.motive indices) (apps (.const member.ctors[j].index (universes b.numUniverses b.large.toNat))
      (o.params ++ fields)))) at fit
  simp only [term,eval_app] at fit
  rw [show (term ns id (apps o.motive indices)) =
      ConLeche.Expr.mkAppN (term ns id o.motive) (indices.map (term ns id)) from RecursorProof.translateApps ..,
    eval_mkAppN_appList,readIdx,target,argumentValues,List.map_append,← argumentValues,← argumentValues,← pv,vf] at fit
  rw [atMinor,mot,appList_append]
  exact fit

end VLean.Core.Families
