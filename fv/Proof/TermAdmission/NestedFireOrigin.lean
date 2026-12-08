import Proof.Families.NestedFireComparands
import ConLeche.Model.Inductives.GenRecPreRun

/-!
Where a nested recursor's firing comes from, read off the block's accepted run: the levels of a
`.nested` firing number the levels of the container's stored family, and every rule's constructor is
a stored constructor of the pre-block environment concluding in that container. Pure facts of the
checker's stages; no model.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.FireOrigin
open ConLeche

theorem nestCtorEntry_head {C : Name} {ci : ConstantInfo} {y : ConstantVal × Nat × Nat}
    (h : nestCtorEntry C ci = some y) :
    ∃ T bs body us, ci = .ctorInfo y.1 y.2.1 y.2.2 T ∧
      y.1.type.stripPis (y.2.1 + y.2.2) = some (bs, body) ∧ body.getAppFn = .const C us := by
  unfold nestCtorEntry at h
  split at h
  next cv nPc nF T =>
    split at h
    next bs body hs =>
      split at h
      next n us hfn =>
        split at h
        next hn =>
          simp only [Option.some.injEq] at h
          subst h
          have : n = C := by simpa using hn
          subst this
          exact ⟨T, bs, body, us, rfl, hs, hfn⟩
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem nestContainer_entries {ctx : NestCtx} {C : Name} {nP : Nat} {L : List (ConstantVal × Nat)}
    (h : nestContainer ctx C = some (nP, L)) :
    ∀ x ∈ L, ∃ n np T bs body us, ctx.find? n = some (.ctorInfo x.1 np x.2 T) ∧
      x.1.type.stripPis (np + x.2) = some (bs, body) ∧ body.getAppFn = .const C us := by
  unfold nestContainer at h
  split at h
  next caps _ =>
    dsimp only at h
    generalize hcs : List.filterMap _ caps.ctors = cs at h
    have hall : ∀ y ∈ cs, ∃ n T bs body us, ctx.find? n = some (.ctorInfo y.1 y.2.1 y.2.2 T) ∧
        y.1.type.stripPis (y.2.1 + y.2.2) = some (bs, body) ∧ body.getAppFn = .const C us := by
      intro y hy
      rw [← hcs] at hy
      obtain ⟨n, -, hn⟩ := List.mem_filterMap.mp hy
      cases hf : ctx.find? n with
      | none => rw [hf] at hn; exact nomatch hn
      | some ci =>
        rw [hf, Option.bind_some] at hn
        obtain ⟨T, bs, body, us, hci, hs, hg⟩ := nestCtorEntry_head hn
        exact ⟨n, T, bs, body, us, by rw [hf, hci], hs, hg⟩
    clear hcs
    rcases cs with _ | ⟨⟨c1, nPc, nF⟩, rest⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact fun x hx => nomatch hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨n, T, bs, body, us, hf, hs, hg⟩ := hall y hy
      exact ⟨n, y.2.1, T, bs, body, us, hf, hs, hg⟩
  · exact nomatch h

/-- The major of a generated recursor is one of the pass's classes. -/
theorem out_class {mode : CheckMode} {fe₁ fe : FEnv} {p : BlockShape} {nestedBit : Bool}
    {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (hcls : checkBlockClasses (pureOps mode) fe₁ p params = .ok (rd, Ms₀))
    (h : genRecCheck (pureOps mode) fe p nestedBit params tbl rd Ms₀ block = .ok out)
    {i : Nat} {rc : RecShape} {o : ConstantVal × TargetMajor × List Expr}
    (hrc : p.recs[i]? = some rc) (ho : out[i]? = some o) :
    ∃ M₀, M₀ ∈ Ms₀ ∧ ∃ nfs, o.2.1 = { M₀ with nfs := nfs } := by
  obtain ⟨R⟩ := genRecCheck_run h
  obtain ⟨C⟩ := checkBlockClasses_run hcls
  obtain ⟨-, hallG⟩ := classRecTysOk_run R.hcvGs
  obtain ⟨-, hallO⟩ := classRecsRulesOk_run R.hrules
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i rc hrc
  obtain ⟨rhss, hoi, -⟩ := hallO i cvG c hG hc
  rw [ho] at hoi
  obtain rfl := Option.some.inj hoi
  have hMs : (genRecGen p params R.Ms R.formerTysC rd R.ctors R.pre).cls = R.Ms := rfl
  show ∃ M₀, M₀ ∈ Ms₀ ∧ ∃ nfs, (genRecGen p params R.Ms R.formerTysC rd R.ctors R.pre).cls.getD c default = { M₀ with nfs := nfs }
  rw [hMs]
  -- the class index is in range
  have hcl : c < Ms₀.length := by
    obtain ⟨hlenN, -⟩ := classesNfs_run R.hMs
    obtain ⟨hlenK, -⟩ := classMajors_run C.hMs
    have hkl : C.keys.length = rd.classes.length := mapM_ok_length C.hkeys
    obtain ⟨s, hs⟩ := ConLeche.classRead_recCls_motive C.hrd c (List.mem_of_getElem? hc)
    have := ConLeche.Model.motiveSlot_lt_classesR rd.slots [] c s hs
    have e : (ConLeche.ClassRead.classes ⟨rd.slots, []⟩).length = rd.classes.length := rfl
    omega
  obtain ⟨hlenN, hallN⟩ := classesNfs_run R.hMs
  obtain ⟨nfs, hN, -⟩ := hallN c Ms₀[c] (List.getElem?_eq_getElem hcl)
  rw [List.getD_eq_getElem?_getD, hN, Option.getD_some]
  exact ⟨Ms₀[c], List.getElem_mem hcl, nfs, rfl⟩

/-- An outside class is a stored inductive at its levels, whose constructors are the container's. -/
theorem class_outside {mode : CheckMode} {fe₁ : FEnv} {p : BlockShape} {params : List Expr}
    {rd : ClassRead} {Ms₀ : List TargetMajor}
    (hcls : checkBlockClasses (pureOps mode) fe₁ p params = .ok (rd, Ms₀))
    {M₀ : TargetMajor} (hM : M₀ ∈ Ms₀) (hm : M₀.member = none) :
    (∃ cv caps, fe₁.find? M₀.ind = some (.indInfo cv caps) ∧
      M₀.lvls.length = cv.levelParams.length) ∧
    (∃ nPc, targetCtorsOf fe₁ M₀.ind = some (nPc, M₀.ctors)) ∧
    p.memberNames.findIdx? (· == M₀.ind) = none := by
  obtain ⟨C⟩ := checkBlockClasses_run hcls
  have hpin := classMajors_pins C.hMs M₀ hM
  have hkey := targetMajorPins_key hpin hm
  have hmaj : ∃ nPc, targetCtorsOf fe₁ M₀.ind = some (nPc, M₀.ctors) ∧
      p.memberNames.findIdx? (· == M₀.ind) = none := by
    obtain ⟨hlen, hall⟩ := classMajors_run C.hMs
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hM
    have hik : i < C.keys.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    obtain ⟨M', hM', ⟨CR⟩⟩ := hall i C.keys[i] (List.getElem?_eq_getElem hik)
    rw [hi] at hM'
    obtain rfl := Option.some.inj hM'
    obtain ⟨-, -, hfi, -, hct, -⟩ := CR.major.outside_facts hm
    exact ⟨_, hct, hfi⟩
  obtain ⟨nPc, hct, hfi⟩ := hmaj
  refine ⟨?_, ⟨nPc, hct⟩, hfi⟩
  unfold familyKeyCheck at hkey
  cases hf : fe₁.find? M₀.ind with
  | none => rw [hf] at hkey; simp [throw, throwThe, MonadExceptOf.throw] at hkey
  | some ci =>
    rw [hf] at hkey
    cases ci with
    | indInfo cv caps =>
      refine ⟨cv, caps, rfl, ?_⟩
      simp only [bind, Except.bind] at hkey
      split at hkey
      · assumption
      · simp [throw, throwThe, MonadExceptOf.throw] at hkey
    | _ => simp [throw, throwThe, MonadExceptOf.throw] at hkey

theorem streamRulesShape_ctor {rec : Name} :
    ∀ {rs : List RecRule} {cs : List (ConstantVal × Nat)},
      streamRulesShape (m := CheckM) rec rs cs = .ok () →
      ∀ r ∈ rs, ∃ c ∈ cs, r.ctor = c.1.name
  | [], [], _ => fun r hr => nomatch hr
  | [], _ :: _, h => by simp [streamRulesShape, throw, throwThe, MonadExceptOf.throw] at h
  | _ :: _, [], h => by simp [streamRulesShape, throw, throwThe, MonadExceptOf.throw] at h
  | r :: rs, c :: cs, h => by
    unfold streamRulesShape at h
    dsimp only at h
    by_cases hc : (r.ctor == c.1.name && r.nfields == c.2) = true
    · rw [ite_eq_left hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨c, List.mem_cons_self .., hc.1⟩
      · obtain ⟨c', hc', e⟩ := streamRulesShape_ctor h x hx
        exact ⟨c', List.mem_cons_of_mem _ hc', e⟩
    · rw [ite_eq_right hc] at h
      exact nomatch h

theorem consBlockInds_find {p₁ : BlockShape} {isRec : Bool} {cvs : List ConstantVal} {i : Nat}
    {env : Env} {n : Name} {ci : ConstantInfo}
    (h : (consBlockInds p₁ isRec cvs i env).find? n = some ci) :
    (∃ cv caps, ci = .indInfo cv caps ∧ cv ∈ cvs ∧ cv.name = n) ∨ env.find? n = some ci := by
  rw [consBlockInds_consts'] at h
  unfold Env.find? at h ⊢
  simp only [List.find?_append] at h
  cases hf : (((cvs.zipIdx i).map fun x => ConstantInfo.indInfo x.1 (blockCapsAt p₁ x.2 isRec)).reverse.find?
      (·.name == n)) with
  | none => rw [hf] at h; exact .inr (by simpa using h)
  | some x =>
    rw [hf] at h
    obtain rfl := Option.some.inj (by simpa using h)
    refine .inl ?_
    have hmem := List.mem_of_find?_eq_some hf
    have hn := List.find?_some hf
    obtain ⟨⟨cv, j⟩, hcv, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hmem)
    have hmem' : cv ∈ (cvs.zipIdx i).map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hcv
    rw [List.zipIdx_map_fst] at hmem'
    exact ⟨cv, _, rfl, hmem', by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using hn⟩

theorem env_find_name {env : Env} {n : Name} {ci : ConstantInfo} (h : env.find? n = some ci) :
    ci.name = n := by
  unfold Env.find? at h
  simpa using List.find?_some h

/-- **Where a nested recursor's firing comes from**, read off the block's accepted run: the levels of
a `.nested` firing number the levels of the container's stored family, and every rule's constructor
is a stored constructor of the pre-block environment concluding in that container. -/
theorem fire_origin {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (hd : ∀ m ∈ p₀.members, m.declared = m.cvT)
    (run : Semantics.BlockRun env block p₀ env₂) :
    ∀ rc ∈ p₀.recs, ∀ lvls pins, recFire p₀ rc = .nested lvls pins →
      ∃ C cv caps, env.find? C = some (.indInfo cv caps) ∧ lvls.length = cv.levelParams.length ∧
        ∀ rl ∈ rc.rules, ∃ cvC np nf T bs body us,
          env.find? rl.ctor = some (.ctorInfo cvC np nf T) ∧
          cvC.type.stripPis (np + nf) = some (bs, body) ∧ body.getAppFn = .const C us := by
  intro rc hrc lvls pins hf
  obtain ⟨ms, hms, hAt, hdc, hR⟩ := run
  obtain ⟨-, hdecl, hname, -, -⟩ := reduceMembers_inv hd hms
  obtain ⟨hndC, hnd, -, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st, isorts,
    out, Q, hInd, hCtors, hctx, hcls, hPos, hst, -, hsorts, hRec, -, hS, hQ, -, hfin⟩ := hR
  obtain ⟨ms0, rest, cvTa0, s0, cvs', -, hq, hcons, -⟩ := checkBlockInds_shape hInd
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hrc
  have hrc₁ : p₁.recs[i]? = some rc := by rw [hq]; exact hi
  obtain ⟨hlenR, hallS⟩ := streamRecsCheck_inv hS
  have hio : i < out.length := by
    have := (List.getElem?_eq_some_iff.mp hrc₁).1; omega
  obtain ⟨o, ho⟩ : ∃ o, out[i]? = some o := ⟨_, List.getElem?_eq_getElem hio⟩
  obtain ⟨hshape, hnested, -⟩ := streamRecCheck_inv (hallS i rc o hrc₁ ho)
  have hRec' : genRecCheck (pureOps .verified)
      (mkFEnv (consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁
      (blockNestedBit p₁ kinds) ctx.params st.ctorNfs.toList rd Ms block = .ok out := hRec
  obtain ⟨htgt, hlt⟩ := genRecCheck_outMajor hcls hRec' hrc₁ ho
  obtain ⟨M₀, hM₀, nfs', hoM⟩ := out_class hcls hRec' hrc₁ ho
  have hk : p₁.k = p₀.k := by
    have := congrArg List.length hdc
    simp only [List.length_map] at this
    rw [hq]; exact this
  have hrf : recFire p₀ rc = recFire p₁ rc := by unfold recFire; rw [hk]
  cases hmem : o.2.1.member with
  | some m =>
    exfalso
    have := hlt m hmem
    rw [hrf] at hf
    unfold recFire at hf
    rw [ite_eq_left (by rw [htgt, hmem]; exact this)] at hf
    exact nomatch hf
  | none =>
    have hM₀m : M₀.member = none := by rw [hoM] at hmem; exact hmem
    have hnt : ¬ rc.tgt < p₁.k := by rw [htgt, hmem]; simp
    have hgen : generatedFire o.2.1 rc.rP = .nested o.2.1.lvls (o.2.1.ds.map (Expr.abstractPrefix rc.rP 0)) := by
      simp [generatedFire, hmem, auxRuleFire]
    rw [hgen] at hnested
    have hf1 := recFire_nested hnt hnested
    rw [hrf, hf1] at hf
    obtain ⟨rfl, -⟩ := RecRuleFire.nested.inj hf
    have hlv : o.2.1.lvls = M₀.lvls := by rw [hoM]
    obtain ⟨⟨cv, caps, hfind, hlen⟩, ⟨nPc, hct⟩, hfi⟩ := class_outside hcls hM₀ hM₀m
    rw [hlv]
    rw [mkFEnv_find?] at hfind
    -- the container is old
    have hnames : ∀ cv' ∈ ms.map (·.declared), cv'.name ≠ M₀.ind := by
      intro cv' hcv' heq
      rw [hdecl] at hcv'
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcv'
      rw [hd m hm] at heq
      have hmn : M₀.ind ∈ p₁.memberNames := by
        have : p₁.memberNames = p₀.members.map (·.cvT.name) := by
          rw [hq]; exact hname
        rw [this, ← heq]
        exact List.mem_map_of_mem (f := fun m : MemberShape => m.cvT.name) hm
      have := (List.findIdx?_eq_none_iff.mp hfi) _ hmn
      simp at this
    have hold : ∀ n ci, env₁.find? n = some ci →
        ((∀ cv caps, ci ≠ .indInfo cv caps) ∨ (∀ cv' ∈ ms.map (·.declared), cv'.name ≠ n)) →
        env.find? n = some ci := by
      intro n ci h hni
      rw [hcons] at h
      rcases consBlockInds_find h with ⟨cv', caps', rfl, hmem', hn'⟩ | h
      · exfalso
        rcases hni with hni | hni
        · exact hni cv' caps' rfl
        · exact hni cv' hmem' hn'
      · exact h
    refine ⟨M₀.ind, cv, caps, hold _ _ hfind (.inr hnames), hlen, ?_⟩
    intro rl hrl
    obtain ⟨c, hc, hrlc⟩ := streamRulesShape_ctor hshape rl hrl
    have hcM : c ∈ M₀.ctors := by
      have : o.2.1.ctors = M₀.ctors := by rw [hoM]
      rw [← this]; exact hc
    unfold targetCtorsOf at hct
    obtain ⟨n, np, T, bs, body, us, hfn, hs, hg⟩ := nestContainer_entries hct c hcM
    have hfn' : env₁.find? n = some (.ctorInfo c.1 np c.2 T) := by
      rw [← mkFEnv_find?]; exact hfn
    have hnm : c.1.name = n := env_find_name hfn'
    refine ⟨c.1, np, c.2, T, bs, body, us, ?_, hs, hg⟩
    rw [hrlc, hnm]
    exact hold n _ hfn' (.inl fun _ _ h => nomatch h)

end VLean.TermAdmission.FireOrigin
