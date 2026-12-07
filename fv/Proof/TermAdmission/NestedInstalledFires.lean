import Proof.TermAdmission.NestedInstalledAgreements
import Proof.Families.NestedFireComparands
import Proof.TermAdmission.NestedFireOrigin
import Proof.Families.NestedPublicMajors

set_option autoImplicit false
namespace VLean.TermAdmission.NestedFires
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open VLean.TermAdmission.NestedAgreements
open VLean.FamilySoundness.NestedFireComparands (getApp_instantiateList_const)

/-- **The plain comparands from the major's syntax.** A plain rule's comparands are the
constructor's level parameters at the recursor's levels and the first `np` leading arguments.
They are the major domain's levels and first `np` arguments exactly when the stored recursor's
major binder is the family at the constructor's own level parameters over the leading parameter
binders. -/
theorem recFireComparands_plain {rl : ConLeche.RecRule} (hfire : rl.fire = .plain) {cv : ConLeche.ConstantVal}
    {p i np : Nat} {ccLps : List ConLeche.Name} {us : List ConLeche.Level} {args : List ConLeche.Expr}
    (major : ConLeche.Expr) {dom body : ConLeche.Expr} {n : ConLeche.Name} {vs : List ConLeche.Level}
    (hlen : args.length = p + i) (hcl : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    (hnp : np ≤ p)
    {pre : List ConLeche.Expr} {dom0 body0 : ConLeche.Expr} {D : ConLeche.Name}
    (hs : cv.type.stripPis (p + i) = some (pre, .forallE dom0 body0))
    (hfn0 : dom0.getAppFn = .const D (ccLps.map ConLeche.Level.param))
    (hargs0 : dom0.getAppArgs.take np = (List.range np).map fun j => ConLeche.Expr.bvar (p + i - 1 - j))
    (hres : ConLeche.piResidual (cv.type.instantiateLevelParams cv.levelParams us) args =
      some (.forallE dom body))
    (hfn : dom.getAppFn = .const n vs) :
    ConLeche.recFireComparands rl np cv.levelParams us ccLps (args ++ [major]) p =
      (vs, dom.getAppArgs.take np) := by
  have hstrip : (cv.type.instantiateLevelParams cv.levelParams us).stripPis (p + i) =
      some (pre.map (·.instantiateLevelParams cv.levelParams us),
        (ConLeche.Expr.forallE dom0 body0).instantiateLevelParams cv.levelParams us) := by
    rw [ConLeche.Expr.stripPis_instantiateLevelParams, hs]; rfl
  have hpb := ConLeche.Model.stripPis_snd_eq_piBody (p + i) hstrip
  have hres' := ConLeche.Model.Rules.piResidual_eq args hcl (by rw [hlen, hstrip]; rfl) hres
  rw [hlen, ← hpb] at hres'
  simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.instantiateList, ConLeche.Expr.forallE.injEq] at hres'
  obtain ⟨hdom, -⟩ := hres'
  have hf0 : (dom0.instantiateLevelParams cv.levelParams us).getAppFn =
      .const D ((ccLps.map ConLeche.Level.param).map (ConLeche.Level.subst cv.levelParams us)) := by
    rw [ConLeche.Expr.getAppFn_instantiateLevelParams, hfn0]; simp [ConLeche.Expr.instantiateLevelParams]
  obtain ⟨h1, h2⟩ := getApp_instantiateList_const args.reverse 0 hf0
  rw [← hdom] at h1 h2
  rw [hfn] at h1
  obtain ⟨-, rfl⟩ := ConLeche.Expr.const.inj h1
  simp only [ConLeche.recFireComparands, hfire]
  refine Prod.ext ?_ ?_
  · simp [List.map_map,Function.comp_def]
  · show List.take np (args ++ [major]) = List.take np dom.getAppArgs
    have elem : ∀ j (hj : j < np), ((ConLeche.Expr.bvar (p + i - 1 - j)).instantiateLevelParams
        cv.levelParams us).instantiateList args.reverse 0 = args[j]'(by omega) := by
      intro j hj
      simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.instantiateList]
      have h2 : p + i - 1 - j - 0 < args.reverse.length := by simp [hlen]; omega
      rw [if_neg (by omega),dif_pos h2,VLean.FamilySoundness.NestedFireComparands.instantiateList_closed
        (hcl _ (List.mem_reverse.mp (List.getElem_mem h2)))]
      simp only [List.getElem_reverse]
      congr 1
      simp [hlen]; omega
    rw [h2, ConLeche.Expr.getAppArgs_instantiateLevelParams, List.map_map, ← List.map_take, hargs0,
      List.take_append_of_le_length (by omega)]
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro j hj1 hj2
      have hj : j < np := by simpa using hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      exact (elem j hj).symm


theorem recFire_cases (sh : ConLeche.BlockShape) (rc : ConLeche.RecShape) :
    ConLeche.recFire sh rc = .plain ∨ ∃ lvls pins, ConLeche.recFire sh rc = .nested lvls pins := by
  unfold ConLeche.recFire
  split
  · exact .inl rfl
  · split
    · split
      · exact .inr ⟨_,_,rfl⟩
      · exact .inl rfl
    · exact .inl rfl

/-- **The exact plain major reading.** A plain rule of a stored recursor of the block reads its
family at the constructor's own level parameters, over the leading parameter binders: the
recursor type's major binder, after the `mi` leading binders, is the family constant at the
constructor's level parameters, applied first to those leading parameters. For an original
recursor this is the restored shadow major `F.{ℓ} params indices`. -/
def PlainMajor (n : Names) (E : ConLeche.Env) (p : PublicBlock) : Prop :=
  ∀ x ∈ p.recursors, ∀ cv mi rp ik rs, E.find? (n.constant x.constant.index) =
      some (.recInfo cv mi rp ik rs) →
    ∀ rl ∈ rs, rl.fire = .plain → ∀ cvC np nf T,
      E.find? rl.ctor = some (.ctorInfo cvC np nf T) →
      np ≤ rp ∧ ∃ (pre : List ConLeche.Expr) (dom0 body0 : ConLeche.Expr) (D : ConLeche.Name),
        cv.type.stripPis mi = some (pre, .forallE dom0 body0) ∧
        dom0.getAppFn = .const D (cvC.levelParams.map ConLeche.Level.param) ∧
        dom0.getAppArgs.take np = (List.range np).map fun j => ConLeche.Expr.bvar (mi - 1 - j)

/-- A stored recursor of the block is a recursor of the install's reading. -/
theorem rec_of_mem {n E₀ E p shape} (h : Installed n E₀ E p shape) {x : RecursorRecord}
    (hx : x ∈ p.recursors) :
    ∃ rc ∈ shape.recs, E.find? (n.constant x.constant.index) =
      some (.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := ConLeche.recFire shape rc }))) := by
  have hmem : (x.constant.translate n p.original.recFormals,p.recPrefix + x.numIndices,p.recPrefix,false,
      x.rules.map fun row => (⟨n.constant row.ctor,row.numFields,.plain,
        term (declarationNames n p.original.recFormals) id row.rhs⟩ : ConLeche.RecRule)) ∈
      shape.recs.map (fun rc => (rc.cvR,rc.mI,rc.rP,rc.isK,rc.rules)) := by
    rw [h.al.recs]; exact List.mem_map_of_mem hx
  obtain ⟨rc,hrc,htuple⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at htuple
  obtain ⟨h1,-⟩ := htuple
  refine ⟨rc,hrc,?_⟩
  have f := h.fires rc hrc
  rw [h1] at f ⊢
  exact f


/-- **The major-domain agreement of the published context**, from the old agreement, the install's
reads and firing, and the exact plain major reading. The nested rules close from the accepted reads. -/
theorem domain_agreement {roles ann c p shadow layout aux after} {n : Names} {E₀ E : ConLeche.Env}
    {shape : ConLeche.BlockShape}
    (cert : Certificate roles ann c p shadow layout aux after)
    (old : Agreements c.before.1 c.before.2 n E₀) (owners : OwnersTyped c.before)
    (keep : Keeps E₀ E) (inst : Installed n E₀ E p shape) (plain : PlainMajor n E p) :
    RecursorDomainAgreement (p.published (markPrivate c.before c.hidden) roles).1
      (p.published (markPrivate c.before c.hidden) roles).2 n E := by
  let B := markPrivate c.before c.hidden
  refine ⟨?_⟩
  intro r k j nf rhs c' ord np fields q rp i rank cv ik rules cc count rl data item link ctor hr hc hrl
    us args major dom body lvls hus hlen hcl hres hfn
  rcases (FamilySoundness.NestedPublicLookups.published_recItem p B roles r j nf k rhs).mp item with
    item | ⟨x,hx,it,hit,hxr,-,hkk,-⟩
  · obtain ⟨hr0,hk0⟩ := owners.recItem r j nf k rhs item
    have data' : c.before.1.recData r rp i rank := by
      rcases (FamilySoundness.NestedPublicLookups.published_recData p B roles r rp i rank).mp data with
        h | ⟨x,hx,hidx,_⟩
      · exact h
      · exact absurd (hidx ▸ recursor_newIdx hx) (old_not_new cert hr0)
    have link' : c.before.2.ctorOf k c' ord := by
      rcases (FamilySoundness.NestedPublicLookups.published_ctorOf p B roles k c' ord).mp link with
        h | ⟨m,hm,d,hd,-,rfl⟩
      · exact h
      · exact absurd (ctor_newIdx hm (List.mem_of_getElem? hd)) (old_not_new cert hk0)
    have ctor' : c.before.2.ctorData k np fields q := by
      rcases (FamilySoundness.NestedPublicLookups.published_ctorData p B roles k np fields q).mp ctor with
        h | ⟨m,hm,d,hd,hidx,_⟩
      · exact h
      · exact absurd (hidx ▸ ctor_newIdx hm hd) (old_not_new cert hk0)
    rw [kept_of_hasType old.environment keep hr0] at hr
    rw [kept_of_hasType old.environment keep hk0] at hc
    exact old.recursorDomain.domain r k j nf rhs c' ord np fields q rp i rank cv ik rules cc count rl
      data' item link' ctor' hr hc hrl us args major dom body lvls hus hlen hcl hres hfn
  · subst hxr hkk
    obtain ⟨rc,hrc,hfind⟩ := rec_of_mem inst hx
    have e := Option.some.inj (hr.symm.trans hfind)
    have hreads : ConLeche.RecReads E.find? (.recInfo cv (rp + i) rp ik rules) := by
      rw [e]; exact inst.reads rc hrc
    have hrlmem := List.mem_of_find?_eq_some hrl
    have e5 : rules = rc.rules.map ({ · with fire := ConLeche.recFire shape rc }) := by
      injection e
    obtain ⟨rl',-,hrl'⟩ := List.mem_map.mp (e5 ▸ hrlmem)
    have hf : rl.fire = ConLeche.recFire shape rc := by rw [← hrl']
    have hctorEq : rl.ctor = n.constant it.ctor := by simpa using List.find?_some hrl
    rcases recFire_cases shape rc with h | ⟨lv, pins, h⟩
    · have hp := plain x hx cv (rp + i) rp ik rules hr rl hrlmem (hf.trans h) cc np count (n.constant c')
        (hctorEq ▸ hc)
      obtain ⟨hnp,pre,dom0,body0,D,hs,hfn0,hargs0⟩ := hp
      exact recFireComparands_plain (hf.trans h) major hlen hcl hnp hs hfn0 hargs0 hres hfn
    · exact FamilySoundness.NestedFireComparands.recFireComparands_nested_of_reads inst.wf hr hreads hrl
        (hf.trans h) hc major hlen hcl hres hfn

/-- **The level counts of the non-plain rules**, from the accepted run: a `.nested` rule's levels are
those of its container's stored family, which the rule's constructor concludes in. A recursor never
fires `.levels`. -/
theorem fire_levels {n E₀ E p shape} (inst : Installed n E₀ E p shape) (keep : Keeps E₀ E) :
    FireLevels n E p := by
  intro x hx cv mi rp ik rs hfind rl hrl lvls hfire cvC np nf C hctor cvT caps hT
  obtain ⟨rc, hrc, hfind'⟩ := rec_of_mem inst hx
  have e := Option.some.inj (hfind.symm.trans hfind')
  have e5 : rs = rc.rules.map ({ · with fire := ConLeche.recFire shape rc }) := by injection e
  obtain ⟨rl', hrl', hrleq⟩ := List.mem_map.mp (e5 ▸ hrl)
  have hf : rl.fire = ConLeche.recFire shape rc := by rw [← hrleq]
  have hctor' : rl'.ctor = rl.ctor := by rw [← hrleq]
  obtain ⟨pins, h⟩ : ∃ pins, rl.fire = .nested lvls pins := by
    rcases hfire with h | h
    · exact h
    · exfalso
      rcases recFire_cases shape rc with h' | ⟨l, ps, h'⟩
      · rw [hf, h'] at h; exact nomatch h
      · rw [hf, h'] at h; exact nomatch h
  obtain ⟨C₀, cv₀, caps₀, hC₀, hlen, hrules⟩ :=
    FireOrigin.fire_origin (ConLeche.readBlock_declared inst.read) inst.run rc hrc lvls pins (hf ▸ h)
  obtain ⟨cvC', np', nf', T', bs, body, us, hc₀, hs, hg⟩ := hrules rl' hrl'
  rw [hctor'] at hc₀
  have hc₁ := keep _ _ hc₀
  rw [hctor] at hc₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hc₁)
  have mem : ConLeche.ConstantInfo.ctorInfo cvC np nf C ∈ E.consts := by
    unfold ConLeche.Env.find? at hctor
    exact List.mem_of_find?_eq_some hctor
  obtain ⟨us', hus'⟩ := inst.wf.ctors _ mem cvC np nf C rfl
  have hbody : ConLeche.Expr.mkAppN (.const C₀ us) body.getAppArgs = body := by
    have := ConLeche.Expr.mkAppN_getApp body
    rwa [hg] at this
  rw [← hbody] at hs
  have hpr := ConLeche.piResult_getAppFn_of_stripPis (np + nf) hs
  rw [hpr] at hus'
  obtain ⟨rfl, -⟩ := ConLeche.Expr.const.inj hus'
  have hC₁ := keep _ _ hC₀
  rw [hT] at hC₁
  obtain ⟨rfl, -⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj hC₁)
  exact hlen

/-- A stored recursor of the block: the recogniser's record is the translated one, with its rules. -/
theorem rec_data {n E₀ E p shape} (h : Installed n E₀ E p shape) {x : RecursorRecord}
    (hx : x ∈ p.recursors) :
    ∃ rc ∈ shape.recs, rc.cvR = x.constant.translate n p.original.recFormals ∧
      rc.mI = p.recPrefix + x.numIndices ∧ rc.rP = p.recPrefix ∧
      rc.rules = x.rules.map (fun row => (⟨n.constant row.ctor,row.numFields,.plain,
        term (declarationNames n p.original.recFormals) id row.rhs⟩ : ConLeche.RecRule)) ∧
      E.find? (n.constant x.constant.index) =
        some (.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := ConLeche.recFire shape rc }))) := by
  have hmem : (x.constant.translate n p.original.recFormals,p.recPrefix + x.numIndices,p.recPrefix,false,
      x.rules.map fun row => (⟨n.constant row.ctor,row.numFields,.plain,
        term (declarationNames n p.original.recFormals) id row.rhs⟩ : ConLeche.RecRule)) ∈
      shape.recs.map (fun rc => (rc.cvR,rc.mI,rc.rP,rc.isK,rc.rules)) := by
    rw [h.al.recs]; exact List.mem_map_of_mem hx
  obtain ⟨rc,hrc,htuple⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at htuple
  obtain ⟨h1,h2,h3,-,h5⟩ := htuple
  refine ⟨rc,hrc,h1,h2,h3,h5,?_⟩
  have f := h.fires rc hrc
  rw [h1] at f ⊢
  exact f

/-- The recogniser reads each record's target off its stored type. -/
theorem rec_tgt {nP : Nat} {block : List ConLeche.ConstantInfo} {shape : ConLeche.BlockShape}
    (read : ConLeche.readBlock nP block = .ok shape) :
    ∀ rc ∈ shape.recs, rc.tgt = ConLeche.recTargetOf shape.memberNames rc.mI rc.cvR.type := by
  obtain ⟨-,-,-,-,-,-,-,cvTs,cs,rs,nIdxs,-,-,-,-,-,-,-,hrecs⟩ := ConLeche.readBlock_inv read
  intro rc hrc
  rw [hrecs] at hrc
  obtain ⟨r,-,rfl⟩ := List.mem_map.mp hrc
  rfl

/-- The levels of the major's head, translated at the recursor's formals, are the family's own. -/
theorem universes_term (n : Names) (b : Block) :
    (universes b.numUniverses b.large.toNat).map (level (declarationNames n b.recFormals)) =
      (familyFormals b.numUniverses).map ConLeche.Level.param := by
  unfold universes familyFormals
  simp only [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' : i < b.numUniverses := List.mem_range.mp hi
  cases hl : b.large
  · simp [Block.recFormals, hl, level, declarationNames, familyFormals, hi', Bool.toNat]
  · simp [Block.recFormals, hl, level, declarationNames, familyFormals, hi', Bool.toNat,
      Nat.add_comm 1 i]

/-- **The plain major reading**, from the literal majors of the public recursor types. -/
theorem plain_of_majors {roles ann c p shadow layout aux after} {n : Names} {E₀ E : ConLeche.Env}
    {shape : ConLeche.BlockShape}
    (cert : Certificate roles ann c p shadow layout aux after)
    (inst : Installed n E₀ E p shape) (majors : PublicMajors p) : PlainMajor n E p := by
  intro x hx cv mi rp ik rs hfind rl hrl hplain cvC np nf T hctor
  obtain ⟨rc, hrc, hcv, hmI, hrP, hrules, hfind'⟩ := rec_data inst hx
  have e := Option.some.inj (hfind.symm.trans hfind')
  injection e with e1 e2 e3 e4 e5
  subst e1 e2 e3
  rw [hcv, hmI, hrP]
  rcases List.mem_append.mp hx with hx0 | hxa
  · -- an original recursor
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx0
    obtain ⟨dom, body, args, hpi, hspine, htake⟩ := majors.original m hm
    have hrlmem : rl ∈ rc.rules.map ({ · with fire := ConLeche.recFire shape rc }) := e5 ▸ hrl
    obtain ⟨rl', hrl', hrleq⟩ := List.mem_map.mp hrlmem
    rw [hrules] at hrl'
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hrl'
    obtain ⟨d, hd, hdi⟩ : ∃ d ∈ m.ctors, d.index = row.ctor := by
      obtain ⟨d, hd, hdr⟩ := List.mem_map.mp hrow
      exact ⟨d, hd, by rw [← hdr]⟩
    have hrlctor : rl.ctor = n.constant d.index := by rw [← hrleq, hdi]
    have hhit := inst.ctor_hit hm hd
    rw [← hrlctor, hctor] at hhit
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hhit)
    obtain ⟨pre, hpre⟩ := FamilySoundness.NestedPublicMajors.piTail_stripPis
      (declarationNames n p.original.recFormals) hpi
    obtain ⟨hfn, hargs⟩ := FamilySoundness.NestedPublicMajors.spine_term
      (declarationNames n p.original.recFormals) hspine
    refine ⟨?_, pre, term (declarationNames n p.original.recFormals) id dom,
      term (declarationNames n p.original.recFormals) id body, n.constant m.former.index, ?_, ?_, ?_⟩
    · unfold PublicBlock.recPrefix; omega
    · exact hpre
    · rw [hfn]
      simp only [term, ConLeche.Expr.getAppFn, Constant.translate]
      rw [universes_term]
      rfl
    · rw [hargs]
      simp only [term, ConLeche.Expr.getAppArgs, List.nil_append]
      have : (args.map (term (declarationNames n p.original.recFormals) id)).take p.original.numParams =
          (args.take p.original.numParams).map (term (declarationNames n p.original.recFormals) id) :=
        (List.map_take ..).symm
      rw [this, htake]
      simp [leadingParamBvars, term, Constant.translate]
  · -- an auxiliary recursor never fires plain
    exfalso
    obtain ⟨dom, body, h, us, args, hpi, hspine, hout⟩ := majors.auxiliary x hxa
    have hrlmem : rl ∈ rc.rules.map ({ · with fire := ConLeche.recFire shape rc }) := e5 ▸ hrl
    obtain ⟨rl', -, hrleq⟩ := List.mem_map.mp hrlmem
    have hf : ConLeche.recFire shape rc = .plain := by
      rw [← hplain, ← hrleq]
    obtain ⟨pre, hpre⟩ := FamilySoundness.NestedPublicMajors.piTail_stripPis
      (declarationNames n p.original.recFormals) hpi
    obtain ⟨hfn, -⟩ := FamilySoundness.NestedPublicMajors.spine_term
      (declarationNames n p.original.recFormals) hspine
    have hty : rc.cvR.type = term (declarationNames n p.original.recFormals) id x.constant.type := by
      rw [hcv]; rfl
    have hmI' : rc.mI = p.recPrefix + x.numIndices := hmI
    have hstrip : rc.cvR.type.stripPis rc.mI =
        some (pre, .forallE (term (declarationNames n p.original.recFormals) id dom)
          (term (declarationNames n p.original.recFormals) id body)) := by
      rw [hty, hmI']; exact hpre
    have hdom : (term (declarationNames n p.original.recFormals) id dom).getAppFn =
        .const (n.constant h) (us.map (level (declarationNames n p.original.recFormals))) := by
      rw [hfn]; rfl
    have htg := rec_tgt inst.read rc hrc
    have hnames := inst.al.names
    have hnot : shape.memberNames.findIdx? (· == n.constant h) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro nm hnm
      rw [hnames] at hnm
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hnm
      cases hb : (n.constant m.former.index == n.constant h)
      · rfl
      · exact absurd (List.mem_map.mpr ⟨m, hm, inst.inj _ _ (beq_iff_eq.mp hb)⟩) hout
    have htgt : rc.tgt = shape.memberNames.length := by
      rw [htg]
      unfold ConLeche.recTargetOf
      rw [hstrip]
      simp only [hdom, hnot, Option.getD_none]
    have hk : ¬ rc.tgt < shape.k := by
      rw [htgt]; simp [ConLeche.BlockShape.memberNames, ConLeche.BlockShape.k]
    unfold ConLeche.recFire at hf
    rw [ite_eq_right hk, hstrip] at hf
    simp only [hdom] at hf
    exact nomatch hf

end VLean.TermAdmission.NestedFires
