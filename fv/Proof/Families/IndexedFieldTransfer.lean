/-
The fields' domains of the public reading of an indexed rule transfer to the proofs' reading.

For the nonrecursive indexed family's recursor, every fit of the recursor's rule prefix followed by
the statement's field domains (`iotaPartsOf`, the minor's annotations) is a fit of the prefix followed
by the proofs' field domains (`iotaPartsAt`, the stored constructor's own).  The fields are read off
the prefix's minor domain, the constructor's raw telescope is then fitted from the prefix's
parameters and these fields, and `FieldTransfer.ofRawTelescope` moves the fit across the
instantiation.  The indices are not read here.
-/
import Proof.Families.IndexedBranch
import Proof.Families.IndexedPublicReads
import Proof.Families.MinorFieldMembership

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem opensAs_cons_inv {x : ConLeche.Expr} {xs : List ConLeche.Expr} {t z : ConLeche.Expr}
    (h : OpensAs (x :: xs) t z) :
    ∃ d a B, x = .fvar d a ∧ t = .forallE a B ∧ OpensAs xs (B.instantiate1 x) z := by
  cases h with
  | cons tail => exact ⟨_,_,_,rfl,rfl,tail⟩

theorem stripPis_domains_noFvar {k : Nat} {e r : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : e.stripPis k = some (ds,r)) (closed : e.hasFvar = false) : ∀ D ∈ ds, D.hasFvar = false := by
  obtain ⟨eq,-⟩ := stripPis_eq_foldr k h
  subst eq
  clear h
  induction ds with
  | nil => simp
  | cons a ds ih =>
    simp only [List.foldr_cons,ConLeche.Expr.hasFvar,Bool.or_eq_false_iff] at closed
    intro D hD
    rcases List.mem_cons.mp hD with rfl | later
    · exact closed.1
    · exact ih closed.2 D later

/-- The `q`-th stripped domain is the domain of the binder reached after peeling `q` binders. -/
theorem stripPis_at {e body D : ConLeche.Expr} {ds : List ConLeche.Expr} {total q : Nat}
    (h : e.stripPis total = some (ds,body)) (hit : ds[q]? = some D) :
    ∃ pre rest, e.stripPis q = some (pre,.forallE D rest) := by
  obtain ⟨_,len⟩ := stripPis_eq_foldr total h
  have lt : q < ds.length := (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨k,hk⟩ : ∃ k, total = q + (k+1) := ⟨total - q - 1,by omega⟩
  rw [hk] at h
  obtain ⟨r,h1,h2⟩ := stripPis_split q h
  have drop : ds.drop q = D :: ds.drop (q+1) := by
    rw [List.drop_eq_getElem_cons lt]
    have := List.getElem?_eq_getElem lt
    rw [this] at hit
    cases Option.some.inj hit
    rfl
  rw [drop] at h2
  cases r <;> try (simp [ConLeche.Expr.stripPis] at h2; done)
  case forallE A B =>
    obtain ⟨⟨ys,z⟩,hs,eq⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨hl,-⟩ := Prod.mk.inj eq
    obtain ⟨rfl,-⟩ := List.cons.inj hl
    exact ⟨_,_,h1⟩


/-- **The semantic transfer of the fields' domains**: both readings of rule `j` exist and, at any
environment model, every fit of the rule prefix and the statement's field domains is a fit of the
prefix and the proofs' field domains. -/
theorem IndexedFrame.publicFieldTransfer {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (single : b.members = [member]) (family : IndexedMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (j : Fin member.ctors.length)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) (inj : Function.Injective n.constant) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E) :
    ∃ p' p : ConLeche.IotaParts,
      ConLeche.iotaPartsOf (member.recursor.translate n b.recFormals) (b.recPrefix + member.numIndices) b.recPrefix j
          (blockRule b n member.ctors[j]) = some p' ∧
      ConLeche.iotaPartsAt (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)) b.numParams
          (b.recPrefix + member.numIndices) b.recPrefix (blockRule b n member.ctors[j]) = some p ∧
      ∀ pre rest, (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix = some (pre,rest) →
        PublicIotaBridge.FieldTransfer m.M pre p'.fieldDoms p.fieldDoms := by
  let ns := declarationNames n b.recFormals
  obtain ⟨minor,flag,hit,_,cert⟩ := o.constructors j
  obtain ⟨io⟩ : Nonempty (IndexedOpening b member member.ctors[j] _ o.params _ n) :=
    cert.opening o.locals_ordered.left.left n inj cc
  obtain ⟨shifted,fields,pds,domains,indices,d,B,sorts,opening,_,mn,_⟩ := cert.shape
  have e1 := o.iotaPartsOf_eq single n (List.getElem?_eq_getElem j.isLt) hit mn opening.fieldOrder
    opening.fieldCount opening.indexCount
  have stored := io.stored
  rw [o.former.paramCount] at stored
  have e2 := iotaPartsAt_eq (m := member) n member.ctors[j] (Nat.le_of_lt (o.numParams_le single)) stored
    (by rw [io.storedIndexCount])
  refine ⟨_,_,e1,e2,?_⟩
  intro pre rest hpre
  obtain ⟨pd,ctorBody,concl,hcb,hfdS,hplen,hle,hparams⟩ := ConLeche.iotaPartsAt_inv e2
  have hpl : pre.length = b.recPrefix := (stripPis_eq_foldr _ hpre).2
  have hTR : (member.recursor.translate n b.recFormals).type = pre.foldr .forallE rest :=
    (stripPis_eq_foldr _ hpre).1
  have hbs : (blockRule b n member.ctors[j]).iotaParams b.recPrefix b.numParams = explicitParams b :=
    hparams.symm
  have hlv : (blockRule b n member.ctors[j]).ctorLevels (familyFormals b.numUniverses) =
      (familyFormals b.numUniverses).map .param := rfl
  have hcb' : (member.ctors[j].translate n (familyFormals b.numUniverses)).type.stripPis b.numParams =
      some (pd,ctorBody) := by
    simp only [Constant.translate,hlv,ConLeche.Expr.instantiateLevelParams_self] at hcb
    exact hcb
  have hfields : (ctorBody.instantiateLift
      ((List.range b.numParams).map (fun i => ConLeche.Expr.bvar (pre.length-1-i))).reverse).stripPis
        member.ctors[j].numFields = some (List.mapIdx (fun i a => a.instantiateLift (explicitParams b).reverse i) (List.drop b.numParams io.rawBinders),concl) := by
    have same : (List.range b.numParams).map (fun i => ConLeche.Expr.bvar (pre.length-1-i)) =
        explicitParams b := by simp [explicitParams,hpl]
    rw [same]
    rw [hbs] at hfdS
    exact hfdS
  obtain ⟨r,hr1,hr2⟩ := stripPis_split b.numParams stored
  have hrr : r = ctorBody := (Prod.mk.inj (Option.some.inj (hr1.symm.trans hcb'))).2
  have bare : (ctorBody.stripPis member.ctors[j].numFields).isSome = true := by
    rw [← hrr,hr2]; rfl
  have bounded : ctorBody.looseBVarsBounded b.numParams = true := by
    have bv : (member.ctors[j].translate n (familyFormals b.numUniverses)).type.looseBVarsBounded 0 = true := by
      apply ConLeche.Expr.looseBVarsBounded_iff.mpr
      change (term (declarationNames n (familyFormals b.numUniverses)) id member.ctors[j].type).bvarBound ≤ 0
      rw [boundedTerm,cc.2.1]
      exact Nat.le_refl _
    have := piBody_bounded b.numParams bv
    rw [stripPis_snd_eq_piBody _ hcb']
    simpa using this
  refine PublicIotaBridge.FieldTransfer.ofRawTelescope hcb' bare bounded hfields
    (hpl ▸ Nat.le_of_lt (o.numParams_le single)) ?_
  intro φ xs fs xlen px fx
  let ΓF := withTypes Γ b roles b.formers
  have order : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have preLen : o.prefixVars.length = pre.length := (o.prefixLength single).trans hpl.symm
  have plen : xs.length = o.prefixVars.length := by rw [preLen]; exact xlen
  have prefixFit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs := by
    rw [preLen,hTR]
    change FitsS (evalTele m.M φ ConLeche.σ₀ pre.length ConLeche.ρ₀ _) xs
    rw [evalTele_foldr_body pre rest (.sort .zero)]
    exact px
  have flen : fs.length = fields.length := by
    have := fx.length_eq
    simpa [explicitParts,closeDoms] using this
  obtain ⟨raw,both⟩ := placeArguments (order.join opening.fieldOrder) (xs ++ fs) (by simp [plen,flen])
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
  have prefixMembers := o.readPrefix n φ raw xs valP rc prefixFit
  have members : BinderMembers (M := m.M) (φ := φ) raw ConLeche.ρ₀ (fields.map (term ns id)) := by
    let q := b.numParams + 1 + j
    let Q := (o.locals.map localDepth).take q
    have hlocal := o.locals_minor hit
    obtain ⟨hlt,hget⟩ := List.getElem?_eq_some_iff.mp hlocal
    obtain ⟨hD',hpi,_⟩ := o.minorDomain n hit mn opening.fieldOrder
    let concl : ConLeche.Expr := term ns id ((apps o.motive indices).app
      (apps (Expr.const member.ctors[j].index (universes b.numUniverses b.large.toNat)) (o.params ++ fields)))
    let D : ConLeche.Expr := bindLocals Q (closePiAt ns id fields concl)
    have hD : (closeDoms ns o.locals)[q]? = some D := hD'
    have strip := o.typeStrip single n
    obtain ⟨pre',rest',hreadq⟩ := stripPis_at strip hD
    have noVar : (member.recursor.translate n b.recFormals).type.hasFvar = false := by
      suffices ∀ t : Expr, t.fvb = 0 → (term ns id t).hasFvar = false from this _ rc.1
      intro t; induction t <;> simp_all [term,Expr.fvb,ConLeche.Expr.hasFvar]
    have noLocals : D.hasFvar = false :=
      stripPis_domains_noFvar strip noVar D (List.mem_of_getElem? hD)
    have openR := reopenBinders (fun _ _ _ _ _ => id) o.recursor.typeShape ns id
    change OpensAs (o.locals.map (term ns id)) (member.recursor.translate n b.recFormals).type _ at openR
    have hdrop : o.locals.drop q = minor :: o.locals.drop (q+1) := by
      rw [List.drop_eq_getElem_cons hlt,hget]
    have split : o.locals = o.locals.take q ++ minor :: o.locals.drop (q+1) := by
      rw [← hdrop,List.take_append_drop]
    rw [split,List.map_append] at openR
    obtain ⟨mid,front,back⟩ := openR.split
    rw [List.map_cons] at back
    obtain ⟨d',a,B',hx,hmid,_⟩ := opensAs_cons_inv back
    rw [mn.localExpr] at hx
    change ConLeche.Expr.fvar d (term ns id B) = _ at hx
    obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj hx
    rw [hmid] at front
    have inner := reopenBinders (fun _ _ _ _ _ => id) mn.typeShape ns id
    have localLen : q < o.locals.length := hlt
    have beforeLen : ((o.locals.take q).map (term ns id)).length = q := by
      simp only [List.length_map,List.length_take]; omega
    have fieldsLen : (fields.map (term ns id)).length = fields.length := List.length_map ..
    have reads : (member.recursor.translate n b.recFormals).type.stripPis
        ((o.locals.take q).map (term ns id)).length = some (pre',.forallE D rest') := by
      rw [beforeLen]; exact hreadq
    have stripE := closePiAt_strip ns fields (orderedOfLocals opening.fieldOrder).locals concl
    have hstrip := stripPis_bindLocalsAt stripE 0 Q
    rw [bindLocalsAt_zero] at hstrip
    let ds0 : List ConLeche.Expr := (closeDoms ns fields).mapIdx (fun i a => bindLocalsAt (0+i) Q a)
    let tip : ConLeche.Expr := bindLocalsAt (0+fields.length) Q (bindLocals (fields.map localDepth) concl)
    have fieldsRead : D.stripPis (fields.map (term ns id)).length = some (ds0,tip) := by
      rw [fieldsLen]; exact hstrip
    have ordTake : OrderedBinders (o.locals.take q) :=
      ⟨fun x h => o.locals_ordered.locals x (List.mem_of_mem_take h),
        List.Pairwise.sublist ((List.take_sublist q _).map localDepth) o.locals_ordered.increasing⟩
    have prefixValues : ((o.locals.take q).map (term ns id)).map (eval m.M φ raw ConLeche.ρ₀) = xs.take q := by
      rw [argumentsEval ns raw _ _ ordTake]
      have prefixLe : q ≤ o.prefixVars.length := by
        rw [o.prefixLength single]
        have : b.recPrefix = b.numParams + 1 + member.ctors.length := by
          simp [Block.recPrefix,Block.constructors,single,List.zipIdx]
        have := j.isLt
        omega
      have takeEq : o.locals.take q = o.prefixVars.take q := by
        unfold IndexedFrame.locals
        rw [List.append_assoc,List.take_append_of_le_length prefixLe]
      rw [takeEq,← valP]
      simp only [argumentValues,List.map_take]
    have fieldValues : (fields.map (term ns id)).map (eval m.M φ raw ConLeche.ρ₀) = fs := by
      rw [argumentsEval ns raw _ _ (orderedOfLocals opening.fieldOrder),valF]
    have dsEq : (ds0.mapIdx fun i d => d.liftLooseBVars (xs.drop q).length i) =
        (explicitParts ns b Q q fields indices).fieldDoms := by
      have dropLen : (xs.drop q).length = b.recPrefix - q := by
        rw [List.length_drop,plen,o.prefixLength single]
      simp only [explicitParts,ds0,List.mapIdx_mapIdx,dropLen,Nat.zero_add]
      rfl
    have lenEq : ds0.length = (explicitParts ns b Q q fields indices).fieldDoms.length := by
      simp [ds0,explicitParts,closeDoms]
    refine OpensAs.minorFieldMembers (M := m.M) (φ := φ) (raw := raw) (ys := xs.drop q) front inner reads fieldsRead noLocals
      prefixValues fieldValues ?_
    rw [List.take_append_drop,dsEq,lenEq]
    exact fx
  have values : ∀ d' A, Expr.fvar d' A ∈ o.params ++ fields →
      raw d' ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id A) := by
    intro d' A mem
    rcases List.mem_append.mp mem with hp | hf
    · exact prefixMembers _ (List.mem_append_left _ hp)
    · exact members d' (term ns id A) (List.mem_map.mpr ⟨_,hf,rfl⟩)
  have frm := formedShift cc cert.formed opening.shift n m staged φ
  have locs := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) old b.recFormals)
    (formedShift fc family.formed o.former.shift n m old φ)).take o.params.length
  rw [List.take_append_length] at locs
  have fit := opening.telescope.rawFits_of_vars m (agreementsAtFormals (Γ := ΓF) staged b.recFormals) frm
    (by simpa only [List.take_append_length] using locs) raw (fun _ z => False.elim z) values
  have tv : term ns emptyWorld.index shifted = (member.ctors[j].translate n (familyFormals b.numUniverses)).type :=
    translatedShift b n _ opening.shift
  have args : argumentValues raw (o.params ++ fields) = xs.take b.numParams ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw o.params ++ argumentValues raw fields = _
    rw [pv,valF]
  change FitsS (evalTele _ _ _ _ _ (term ns emptyWorld.index shifted)) (argumentValues raw _) at fit
  rw [tv,List.length_append,o.former.paramCount,opening.fieldCount,args] at fit
  exact fit

end VLean.Core.Families
