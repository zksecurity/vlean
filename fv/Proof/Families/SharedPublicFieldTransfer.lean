/-
The fields' domains of a public rule reading transfer to the constructor's own, for every recursor
that shares the `IndexedRecursorShape` frame (indexed, recursive, mutual).

`IndexedFieldTransfer.publicFieldTransfer` proves this for the nonrecursive indexed family, using
the indexed frame's own locals.  Here the semantic argument is extracted once, from a
`SharedRecursorFrame` and an arbitrary prefix slot `q` of a minor that closes over `fields ++ hyps`:

* the minor's closing is opened in the recursor's own opening (`OpensAs.split`), and its first
  `fields.length` binders (`OpensAs.first`) are the field-only prefix `minorFieldMembers` reads;
* a fit of the rule prefix followed by the statement's field domains places the prefix and the
  fields in one valuation (fields are ordered after the prefix), reads the fields' memberships off
  the minor's domain, and fits the constructor's raw telescope;
* `FieldTransfer.ofRawTelescope` moves that fit across the instantiation by the parameters.

The caller supplies the stored minor domain `D` and its first `fields.length` closed domains, the
constructor's raw reading (cut at the parameters, instantiated by the prefix's first variables) and
the raw fit of the constructor from its opening (`Opens.ctorRawFit` builds it).
-/
import Proof.Families.IndexedFieldTransfer
import Proof.Families.SharedPublicRecursorFrame
import Proof.Families.SharedPublicMinors
import Proof.Families.RecursivePrefixRead

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- **A fitting recursor prefix types each of its own binders**, for any shared frame. -/
theorem SharedRecursorFrame.readPrefix {ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p}
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (n : Names) {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat) (σ : Nat → V) (xs : List V)
    (placed : argumentValues σ pre = xs)
    (closed : Closed (b.numUniverses+b.large.toNat) m.recursor.type)
    (fit : FitsS (teleS M φ pre.length (m.recursor.translate n b.recFormals).type) xs) :
    ∀ x ∈ pre, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀
      (term (declarationNames n b.recFormals) id (localDomain x)) := by
  let ns := declarationNames n b.recFormals
  let T := (m.recursor.translate n b.recFormals).type
  have orig := reopenBinders (fun _ _ _ _ _ => id) F.shape.typeShape ns id
  change OpensAs (((pre ++ indices) ++ [Expr.fvar majorDepth majorType]).map (term ns id)) T _ at orig
  simp only [List.append_assoc,List.map_append] at orig
  obtain ⟨_,opened⟩ := orig.first
  have ord : OrderedBinders pre := (orderedOfLocals F.shape.localOrder).left.left
  have noVar : T.hasFvar = false := by
    suffices ∀ t : Expr, t.fvb = 0 → (term ns id t).hasFvar = false from this _ closed.1
    intro t; induction t <;> simp_all [term,Expr.fvb,ConLeche.Expr.hasFvar]
  have vals : FitsS (evalTele M φ σ (pre.map (term ns id)).length ConLeche.ρ₀ T)
      ((pre.map (term ns id)).map (eval M φ σ ConLeche.ρ₀)) := by
    rw [argumentsEval ns σ _ _ ord,placed,List.length_map,evalTele_fvar_irrel σ ConLeche.σ₀ _ _ noVar]; exact fit
  intro x hx
  have hit := List.mem_map_of_mem (f := term ns id) hx
  rw [ord.locals _ hx] at hit
  exact opened.members σ ConLeche.ρ₀ vals _ _ hit

/-- **The semantic transfer of the fields' domains, for any shared frame and minor slot**.

The minor at slot `q ≤ rP` of the recursor's locals has the type `minorType`, closed over
`fields ++ hyps` (`typeShape`), its stored domain `D` has its first `fields.length` closed domains
`ds0` (`fieldsRead`), and the constructor's raw telescope cut at `np` parameters reads, once the
parameters are the prefix's first `np` variables, as the field domains `ds`.  `rawFit` fits the
constructor's raw telescope from members of the parameters and fields in their own annotations.
Then every fit of the rule prefix followed by `ds0` lifted over the rest of the prefix is a fit of
the rule prefix followed by `ds`. -/
theorem SharedRecursorFrame.fieldTransfer {ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p}
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (rc : Closed (b.numUniverses+b.large.toNat) m.recursor.type)
    (n : Names) {E : ConLeche.Env} (mm : EnvModel V E)
    {q : Nat} {minor : Expr} (qle : q ≤ rP)
    (atQ : (sharedLocals pre indices majorDepth majorType)[q]? = some minor)
    {fields hyps : List Expr} {concl : Expr} {minorDepth : Nat} {minorType : Expr}
    (localExpr : minor = .fvar minorDepth minorType)
    (typeShape : ClosePi Abs concl (fields ++ hyps) minorType)
    (fieldOrder : LocalsAfter fields (arrayFvb pre))
    {D : ConLeche.Expr}
    (atD : (closeDoms (declarationNames n b.recFormals) (sharedLocals pre indices majorDepth majorType))[q]? = some D)
    {ds0 : List ConLeche.Expr} {tip : ConLeche.Expr} (fieldsRead : D.stripPis fields.length = some (ds0,tip))
    {np : Nat} (npLe : np ≤ rP)
    {ctorTy body result : ConLeche.Expr} {pd ds : List ConLeche.Expr}
    (cut : ctorTy.stripPis np = some (pd,body))
    (bare : (body.stripPis fields.length).isSome = true) (bounded : body.looseBVarsBounded np = true)
    (instantiated : (body.instantiateLift
      ((List.range np).map (fun i => ConLeche.Expr.bvar (rP-1-i))).reverse).stripPis fields.length =
      some (ds,result))
    (rawFit : ∀ (φ : ConLeche.Name → Nat) (raw : Nat → V),
      (∀ d A, Expr.fvar d A ∈ pre.take np ++ fields →
        raw d ∈ˢ eval mm.M φ raw ConLeche.ρ₀ (term (declarationNames n b.recFormals) id A)) →
      FitsS (evalTele mm.M φ ConLeche.σ₀ (np+fields.length) ConLeche.ρ₀ ctorTy)
        (argumentValues raw (pre.take np ++ fields))) :
    ∀ preDoms rest, (m.recursor.translate n b.recFormals).type.stripPis rP = some (preDoms,rest) →
      PublicIotaBridge.FieldTransfer mm.M preDoms
        (ds0.mapIdx fun i d => d.liftLooseBVars (rP-q) i) ds := by
  intro preDoms rest hpre
  let ns := declarationNames n b.recFormals
  let locals := sharedLocals pre indices majorDepth majorType
  have hpl : preDoms.length = rP := (stripPis_eq_foldr _ hpre).2
  have hTR : (m.recursor.translate n b.recFormals).type = preDoms.foldr .forallE rest :=
    (stripPis_eq_foldr _ hpre).1
  have preLen : pre.length = rP := F.preLength
  have instantiated' : (body.instantiateLift
      ((List.range np).map (fun i => ConLeche.Expr.bvar (preDoms.length-1-i))).reverse).stripPis
        fields.length = some (ds,result) := by rw [hpl]; exact instantiated
  refine PublicIotaBridge.FieldTransfer.ofRawTelescope cut bare bounded instantiated' (hpl ▸ npLe) ?_
  intro φ xs fs xlen px fx
  have order : OrderedBinders pre := (orderedOfLocals F.shape.localOrder).left.left
  have plen : xs.length = pre.length := by rw [preLen]; rw [hpl] at xlen; exact xlen
  have prefixFit : FitsS (teleS mm.M φ pre.length (m.recursor.translate n b.recFormals).type) xs := by
    rw [preLen,hTR,← hpl]
    change FitsS (evalTele mm.M φ ConLeche.σ₀ preDoms.length ConLeche.ρ₀ _) xs
    rw [evalTele_foldr_body preDoms rest (.sort .zero)]
    exact px
  have flen : fs.length = fields.length := by
    have := fx.length_eq
    rw [(stripPis_eq_foldr _ fieldsRead).2.symm]
    simpa [List.length_mapIdx] using this
  obtain ⟨raw,both⟩ := placeArguments (order.join fieldOrder) (xs ++ fs) (by simp [plen,flen])
  have both : argumentValues raw pre ++ argumentValues raw fields = xs ++ fs := by
    simpa only [argumentValues,List.map_append] using both
  have valP : argumentValues raw pre = xs := by
    have eq := congrArg (List.take xs.length) both
    simpa only [List.take_left' (show (argumentValues raw pre).length = xs.length by simp [argumentValues,plen]),
      List.take_left] using eq
  have valF : argumentValues raw fields = fs := by rw [valP] at both; exact List.append_cancel_left both
  have pv : xs.take np = argumentValues raw (pre.take np) := by
    rw [← valP]; simp only [argumentValues,List.map_take]
  have prefixMembers := F.readPrefix n φ raw xs valP rc prefixFit
  have members : BinderMembers (M := mm.M) (φ := φ) raw ConLeche.ρ₀ (fields.map (term ns id)) := by
    have hlocal := atQ
    obtain ⟨hlt,hget⟩ := List.getElem?_eq_some_iff.mp hlocal
    have hD : (closeDoms ns locals)[q]? = some D := atD
    have strip := F.typeStrip n
    obtain ⟨pre',rest',hreadq⟩ := stripPis_at strip hD
    have noVar : (m.recursor.translate n b.recFormals).type.hasFvar = false := by
      suffices ∀ t : Expr, t.fvb = 0 → (term ns id t).hasFvar = false from this _ rc.1
      intro t; induction t <;> simp_all [term,Expr.fvb,ConLeche.Expr.hasFvar]
    have noLocals : D.hasFvar = false :=
      stripPis_domains_noFvar strip noVar D (List.mem_of_getElem? hD)
    have openR := reopenBinders (fun _ _ _ _ _ => id) F.shape.typeShape ns id
    change OpensAs (locals.map (term ns id)) (m.recursor.translate n b.recFormals).type _ at openR
    have hdrop : locals.drop q = minor :: locals.drop (q+1) := by
      rw [List.drop_eq_getElem_cons hlt,hget]
    have split : locals = locals.take q ++ minor :: locals.drop (q+1) := by
      rw [← hdrop,List.take_append_drop]
    rw [split,List.map_append] at openR
    obtain ⟨mid,front,back⟩ := openR.split
    rw [List.map_cons] at back
    obtain ⟨d',a,B',hx,hmid,_⟩ := opensAs_cons_inv back
    rw [localExpr] at hx
    change ConLeche.Expr.fvar minorDepth (term ns id minorType) = _ at hx
    obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj hx
    rw [hmid] at front
    have inner0 := reopenBinders (fun _ _ _ _ _ => id) typeShape ns id
    rw [List.map_append] at inner0
    obtain ⟨_,inner⟩ := inner0.first
    have beforeLen : ((locals.take q).map (term ns id)).length = q := by
      simp only [List.length_map,List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hlt)
    have fieldsLen : (fields.map (term ns id)).length = fields.length := List.length_map ..
    have reads : (m.recursor.translate n b.recFormals).type.stripPis
        ((locals.take q).map (term ns id)).length = some (pre',.forallE D rest') := by
      rw [beforeLen]; exact hreadq
    have fieldsRead' : D.stripPis (fields.map (term ns id)).length = some (ds0,tip) := by
      rw [fieldsLen]; exact fieldsRead
    have ordTake : OrderedBinders (locals.take q) :=
      orderedSublist (List.take_sublist q _) F.locals_ordered
    have prefixValues : ((locals.take q).map (term ns id)).map (eval mm.M φ raw ConLeche.ρ₀) = xs.take q := by
      rw [argumentsEval ns raw _ _ ordTake]
      have takeEq : locals.take q = pre.take q := by
        change (pre ++ indices ++ [Expr.fvar majorDepth majorType]).take q = _
        rw [List.append_assoc,List.take_append_of_le_length (by rw [preLen]; exact qle)]
      rw [takeEq,← valP]
      simp only [argumentValues,List.map_take]
    have fieldValues : (fields.map (term ns id)).map (eval mm.M φ raw ConLeche.ρ₀) = fs := by
      rw [argumentsEval ns raw _ _ (orderedOfLocals fieldOrder),valF]
    have dropLen : (xs.drop q).length = rP - q := by
      rw [List.length_drop,plen,preLen]
    have fx' : FitsS (evalTele mm.M φ ConLeche.σ₀ ds0.length (pushList (xs.take q ++ xs.drop q) ConLeche.ρ₀)
        ((ds0.mapIdx fun i d => d.liftLooseBVars (xs.drop q).length i).foldr .forallE (.sort .zero))) fs := by
      have e : ds0.length = (ds0.mapIdx fun i d => d.liftLooseBVars (rP-q) i).length :=
        List.length_mapIdx.symm
      rw [List.take_append_drop,dropLen,e]
      exact fx
    exact OpensAs.minorFieldMembers (M := mm.M) (φ := φ) (raw := raw) (ys := xs.drop q) front inner reads
      fieldsRead' noLocals prefixValues fieldValues fx'
  have values : ∀ d' A, Expr.fvar d' A ∈ pre.take np ++ fields →
      raw d' ∈ˢ eval mm.M φ raw ConLeche.ρ₀ (term ns id A) := by
    intro d' A mem
    rcases List.mem_append.mp mem with hp | hf
    · exact prefixMembers _ (List.mem_of_mem_take hp)
    · exact members d' (term ns id A) (List.mem_map.mpr ⟨_,hf,rfl⟩)
  have fit := rawFit φ raw values
  have args : argumentValues raw (pre.take np ++ fields) = xs.take np ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw (pre.take np) ++ argumentValues raw fields = _
    rw [← pv,valF]
  rw [args] at fit
  exact fit

/-- **The constructor's raw fit, from its opening**: arguments that are members of their carried
annotations fit the constructor's translated type, given the constructor's parameters' shared
locals (the former's opening result). -/
theorem Opens.ctorRawFit {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {c : Constructor}
    {shifted terminal : Expr} {params fields domains : List Expr} {np : Nat}
    (op : Opens ann ΓF true params.length shifted (params ++ fields) domains terminal)
    (hnp : params.length = np)
    (shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted)
    (cc : Closed b.numUniverses c.type) (formed : ∃ u, HasSort ΓF c.type u)
    (n : Names) {E : ConLeche.Env} (mm : EnvModel V E)
    (staged : CoreSoundness.Agreements ΓF.1 ΓF.2 n E) (φ : ConLeche.Name → Nat)
    (locs : SharedLocals mm.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ params)
    (raw : Nat → V)
    (values : ∀ d A, Expr.fvar d A ∈ params ++ fields →
      raw d ∈ˢ eval mm.M φ raw ConLeche.ρ₀ (term (declarationNames n b.recFormals) id A)) :
    FitsS (evalTele mm.M φ ConLeche.σ₀ (np+fields.length) ConLeche.ρ₀
      (c.translate n (familyFormals b.numUniverses)).type) (argumentValues raw (params ++ fields)) := by
  subst hnp
  have frm := formedShift cc formed shift n mm staged φ
  have fit := op.rawFits_of_vars mm (agreementsAtFormals (Γ := ΓF) staged b.recFormals) frm
    (by simpa only [List.take_append_length] using locs) raw (fun _ z => False.elim z) values
  have tv : term (declarationNames n b.recFormals) emptyWorld.index shifted =
      (c.translate n (familyFormals b.numUniverses)).type := translatedShift b n _ shift
  change FitsS (evalTele _ _ _ _ _ (term (declarationNames n b.recFormals) emptyWorld.index shifted))
    (argumentValues raw _) at fit
  rw [tv,List.length_append] at fit
  exact fit

/-- **The proofs' reading of a rule, as the raw telescope `FieldTransfer.ofRawTelescope` takes**:
the stored constructor cut at its parameters, its body bare and bounded, and the fields' domains
`p.fieldDoms` read after instantiating the parameters by the prefix's first variables (the
`rP`-sized prefix's bound variables `rP-1-i`). -/
theorem iotaPartsAt_rawTelescope {b : Block} {c : Constructor} (n : Names) {mI rP : Nat}
    {p : ConLeche.IotaParts}
    (e : ConLeche.iotaPartsAt (c.toConstant.translate n (familyFormals b.numUniverses)) b.numParams mI rP
      (blockRule b n c) = some p)
    (cc : Closed b.numUniverses c.type)
    (stored : ((c.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams + c.numFields)).isSome = true)
    (npLe : b.numParams ≤ rP) :
    ∃ pd body concl,
      (c.translate n (familyFormals b.numUniverses)).type.stripPis b.numParams = some (pd,body) ∧
      (body.stripPis c.numFields).isSome = true ∧ body.looseBVarsBounded b.numParams = true ∧
      (body.instantiateLift ((List.range b.numParams).map (fun i => ConLeche.Expr.bvar (rP-1-i))).reverse).stripPis
        c.numFields = some (p.fieldDoms,concl) := by
  obtain ⟨pd,ctorBody,concl,hcb,hfdS,hplen,hle,hparams⟩ := ConLeche.iotaPartsAt_inv e
  have hlv : (blockRule b n c).ctorLevels (familyFormals b.numUniverses) =
      (familyFormals b.numUniverses).map .param := rfl
  have hcb' : (c.translate n (familyFormals b.numUniverses)).type.stripPis b.numParams = some (pd,ctorBody) := by
    simp only [Constant.translate,hlv,ConLeche.Expr.instantiateLevelParams_self] at hcb
    exact hcb
  have hps : (blockRule b n c).iotaParams rP b.numParams =
      (List.range b.numParams).map (fun i => ConLeche.Expr.bvar (rP-1-i)) := by
    simp [ConLeche.RecRule.iotaParams,blockRule,Nat.min_eq_left npLe]
  have hnf : (blockRule b n c).nfields = c.numFields := rfl
  rw [hps,hnf] at hfdS
  obtain ⟨st,hst⟩ := Option.isSome_iff_exists.mp stored
  obtain ⟨r,hr1,hr2⟩ := stripPis_split b.numParams hst
  have hrr : r = ctorBody := (Prod.mk.inj (Option.some.inj (hr1.symm.trans hcb'))).2
  have bare : (ctorBody.stripPis c.numFields).isSome = true := by
    rw [← hrr,hr2]; rfl
  have bounded : ctorBody.looseBVarsBounded b.numParams = true := by
    have bv : (c.translate n (familyFormals b.numUniverses)).type.looseBVarsBounded 0 = true := by
      apply ConLeche.Expr.looseBVarsBounded_iff.mpr
      change (term (declarationNames n (familyFormals b.numUniverses)) id c.type).bvarBound ≤ 0
      rw [boundedTerm,cc.2.1]
      exact Nat.le_refl _
    have := piBody_bounded b.numParams bv
    rw [stripPis_snd_eq_piBody _ hcb']
    simpa using this
  exact ⟨pd,ctorBody,concl,hcb',bare,bounded,hfdS⟩

theorem closeDoms_take_append (ns : Names) (xs ys : List Expr) :
    (closeDoms ns (xs ++ ys)).take xs.length = closeDoms ns xs := by
  apply List.ext_getElem
  · simp [closeDoms]
  · intro i h1 h2
    have lt : i < xs.length := by simpa [closeDoms] using h2
    simp only [closeDoms,List.getElem_take,List.getElem_mapIdx]
    rw [List.getElem_append_left lt,List.map_append,List.take_append_of_le_length (by simp; omega)]

/-- **The first closed domains of a minor's stored domain**: the stored domain at prefix slot `q`,
the minor's closing over `fields ++ hyps` bound over the earlier locals `Q`, is read through its
first `fields.length` binders as the fields' closed domains, each bound over the earlier locals. -/
theorem closedMinor_fieldDomains (ns : Names) (Q : List Expr) {fields hyps : List Expr}
    (ordX : OrderedBinders (fields ++ hyps)) (concl : ConLeche.Expr) (q : Nat) :
    ∃ tip, (bindLocals ((Q.map localDepth).take q) (closePiAt ns id (fields ++ hyps) concl)).stripPis
      fields.length = some ((closeDoms ns fields).mapIdx
        (fun i a => bindLocalsAt (0+i) ((Q.map localDepth).take q) a),tip) := by
  have strip := closePiAt_strip ns (fields ++ hyps) ordX.locals concl
  have hstrip := stripPis_bindLocalsAt strip 0 ((Q.map localDepth).take q)
  rw [bindLocalsAt_zero] at hstrip
  rw [List.length_append] at hstrip
  obtain ⟨r,h1,h2⟩ := stripPis_split fields.length hstrip
  refine ⟨r,?_⟩
  have tm : ∀ {α β : Type} (l : List α) (f : Nat → α → β) (k : Nat),
      (l.mapIdx f).take k = (l.take k).mapIdx f := by
    intro α β l f k
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getElem_take]
  rw [h1,tm,closeDoms_take_append]

/-- **The public field transfer for any shared frame**: with the statement's reading `p'` of the
fields' domains (`explicitParts` of the minor at slot `q`, which closes over `fields ++ hyps`) and
the proofs' reading `p` through the stored constructor `c` (`iotaPartsAt`), every fit of the rule
prefix followed by `p'.fieldDoms` is a fit of the rule prefix followed by `p.fieldDoms`.  The
recursor's frame is `F`, the minor's closing is `typeShape`, and `rawFit` fits the constructor's
raw telescope from members of the parameters and fields (`Opens.ctorRawFit`). -/
theorem SharedRecursorFrame.publicFieldTransfer {ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p}
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (hrP : rP = b.recPrefix)
    (rc : Closed (b.numUniverses+b.large.toNat) m.recursor.type)
    (n : Names) {E : ConLeche.Env} (mm : EnvModel V E)
    {q : Nat} {minor : Expr} (qle : q ≤ rP)
    (atQ : (sharedLocals pre indices majorDepth majorType)[q]? = some minor)
    {fields hyps : List Expr} {concl : Expr} {minorDepth : Nat} {minorType : Expr}
    (localExpr : minor = .fvar minorDepth minorType)
    (typeShape : ClosePi Abs concl (fields ++ hyps) minorType)
    (ordX : OrderedBinders (fields ++ hyps))
    (fieldOrder : LocalsAfter fields (arrayFvb pre))
    {c : Constructor} (fieldCount : fields.length = c.numFields)
    (cc : Closed b.numUniverses c.type)
    (stored : ((c.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams + c.numFields)).isSome = true)
    {p' p'' : ConLeche.IotaParts}
    (hp' : p'.fieldDoms = (explicitParts (declarationNames n b.recFormals) b
      ((((sharedLocals pre indices majorDepth majorType)).map localDepth).take q) q fields []).fieldDoms)
    (e2 : ConLeche.iotaPartsAt (c.toConstant.translate n (familyFormals b.numUniverses)) b.numParams
      (rP+nIdx) rP (blockRule b n c) = some p'')
    (rawFit : ∀ (φ : ConLeche.Name → Nat) (raw : Nat → V),
      (∀ d A, Expr.fvar d A ∈ pre.take b.numParams ++ fields →
        raw d ∈ˢ eval mm.M φ raw ConLeche.ρ₀ (term (declarationNames n b.recFormals) id A)) →
      FitsS (evalTele mm.M φ ConLeche.σ₀ (b.numParams+fields.length) ConLeche.ρ₀
        (c.translate n (familyFormals b.numUniverses)).type)
        (argumentValues raw (pre.take b.numParams ++ fields))) :
    ∀ preDoms rest, (m.recursor.translate n b.recFormals).type.stripPis rP = some (preDoms,rest) →
      PublicIotaBridge.FieldTransfer mm.M preDoms p'.fieldDoms p''.fieldDoms := by
  subst hrP
  intro preDoms rest hpre
  let ns := declarationNames n b.recFormals
  let locals := sharedLocals pre indices majorDepth majorType
  obtain ⟨pd,body,result,cut,bare,bounded,inst⟩ := iotaPartsAt_rawTelescope n e2 cc stored F.paramsLe
  have closed : term ns id (localDomain minor) = closePiAt ns id (fields ++ hyps) (term ns id concl) := by
    rw [localExpr]
    exact closePiEq (fun _ _ _ _ _ => id) typeShape ns id Function.injective_id
  have atD : (closeDoms ns locals)[q]? = some (bindLocals ((locals.map localDepth).take q)
      (closePiAt ns id (fields ++ hyps) (term ns id concl))) := by
    unfold closeDoms
    rw [List.getElem?_mapIdx, atQ]
    simp only [Option.map_some, closed]
  obtain ⟨tip,fieldsRead⟩ := closedMinor_fieldDomains ns locals ordX (term ns id concl) q
  rw [← fieldCount] at bare inst
  have transfer := F.fieldTransfer rc n mm qle atQ localExpr typeShape fieldOrder atD fieldsRead F.paramsLe
    cut bare bounded inst (by simpa [fieldCount] using rawFit) preDoms rest hpre
  have dsEq : (((closeDoms ns fields).mapIdx
        (fun i a => bindLocalsAt (0+i) ((locals.map localDepth).take q) a)).mapIdx
        fun i d => d.liftLooseBVars (b.recPrefix-q) i) = p'.fieldDoms := by
    rw [hp']
    simp only [explicitParts,List.mapIdx_mapIdx,Nat.zero_add]
    rfl
  rw [dsEq] at transfer
  exact transfer

/-- **The recursive member's public field transfer**: rule `j`'s minor sits at prefix slot
`numParams + 1 + j` of the shared frame and closes over the readout's fields and hypotheses; the
constructor's raw fit comes from its opening and the former's shared locals. -/
theorem RecursiveFrame.publicFieldTransfer {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (single : b.members = [member]) (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (j : Fin member.ctors.length) {minor : Expr} {recursive : Bool} (n : Names)
    (r : RecursiveConstructorReadout ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
      b member member.ctors[j] o.params o.prefixVars o.motive minor o.blockLevel recursive n)
    (hit : o.minors[j.val]? = some minor)
    (formed : ∃ u, HasSort (withTypes Γ b roles b.formers) member.ctors[j].type u)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    {E : ConLeche.Env} (mm : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    {p' p : ConLeche.IotaParts}
    (hp' : p'.fieldDoms = (explicitParts (declarationNames n b.recFormals) b
      (((sharedLocals o.prefixVars o.indices o.majorDepth o.majorType).map localDepth).take
        (b.numParams + 1 + j)) (b.numParams + 1 + j) r.fields []).fieldDoms)
    (e2 : ConLeche.iotaPartsAt (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)) b.numParams
      (b.recPrefix + member.numIndices) b.recPrefix (blockRule b n member.ctors[j]) = some p) :
    ∀ preDoms rest, (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix = some (preDoms,rest) →
      PublicIotaBridge.FieldTransfer mm.M preDoms p'.fieldDoms p.fieldDoms := by
  have F := o.sharedFrame single
  have hP : b.recPrefix = b.numParams + 1 + member.ctors.length := by
    simp [Block.recPrefix,Block.constructors,single,List.zipIdx]
  have jlt := j.isLt
  have pcount := o.former.paramCount
  have atQ : (sharedLocals o.prefixVars o.indices o.majorDepth o.majorType)[b.numParams + 1 + j.val]? = some minor := by
    change (o.prefixVars ++ o.indices ++ [.fvar o.majorDepth o.majorType])[_]? = _
    rw [List.append_assoc,List.getElem?_append_left (by
      have := o.prefixLength single
      omega)]
    simp only [RecursiveFrame.prefixVars,RecursiveFrame.motive]
    rw [List.getElem?_append_right (by omega),show b.numParams + 1 + j.val - o.params.length = j.val + 1 by omega]
    simpa using hit
  have pTake : o.prefixVars.take b.numParams = o.params := by
    rw [← pcount]; exact List.take_left' rfl
  refine F.publicFieldTransfer rfl rc n mm (q := b.numParams + 1 + j.val) (by omega) atQ r.minorShape.localExpr
    r.minorShape.typeShape ?_ r.fieldOrder r.fieldCount cc ?_ hp' e2 ?_
  · exact (r.minorShape.closingOrder r.fieldOrder rfl (by simp [RecursiveFrame.prefixVars])).1
  · have := r.stored
    rw [pcount] at this
    rw [this]; rfl
  · intro φ raw values
    rw [pTake] at values ⊢
    have locs := (openFormer.sharedLocals mm (agreementsAtFormals (Γ := Γ) old b.recFormals)
      (formedShift fc family.formed o.former.shift n mm old φ)).take o.params.length
    rw [List.take_append_length] at locs
    exact Opens.ctorRawFit r.rawTelescope pcount r.shift cc formed n mm staged φ locs raw values

end VLean.Core.Families
