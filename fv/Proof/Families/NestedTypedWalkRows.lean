import Proof.Families.NestedTypedWalk

/-! The run preserves the finite row predicate while field heads normalize. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTypedWalkRows
open ConLeche VLean.FamilySoundness.NestedTypedWalk
  VLean.FamilySoundness.NestedInferredStages VLean.Families.NestedLiteralWalkRows
  VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralWhnf

section Run

variable {Ty : Typing} {NF : Normalization} {KT : KeyTyping}
variable {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}

/-- **The claim of the run at a judgment**: from every state the judgment's in-progress list
describes whose rows satisfy `P`, the corresponding run, at every fuel at least the index,
succeeds with the judgment's kinds and normal forms, and its output state's rows satisfy `P`. -/
def TypedRunOK (Ty : Typing) (NF : Normalization) (KT : KeyTyping) (P : NestCtorNf → Prop) (env : Env) (ctx : NestCtx) (n : Nat) : PosJR → Prop
  | .field act prog dep kb e k nf => ∀ fuel, n ≤ fuel → ∀ st, RInvP P st act →
      ∃ k' st', nestPos (pureOps .verified) env ctx fuel prog dep kb e st = .ok (k', nf, st') ∧
        k' = k ∧ RInvP P st' act
  | .tele act prog base nF j cur ks nds res => ∀ fuel, n ≤ fuel → ∀ st, RInvP P st act →
      ∃ ks' st', (∀ err, nestFields (nestPos (pureOps .verified) env ctx fuel) prog base
          err nF j cur st = .ok (ks', nds, res, st')) ∧ ks' = ks ∧ RInvP P st' act
  | .ctors act prog hi us ds names holes cs => ∀ fuelOf : ConLeche.Expr → Nat,
      (∀ x ∈ cs, ∀ crest, nestCrest names us ds holes
        (x.1.type.instantiateLevelParams x.1.levelParams us) = some crest →
        n ≤ fuelOf crest) → ∀ st, RInvP P st act →
      ∃ os st', nestCtors ctx (pureOps .verified) env
          (fun crest => nestPos (pureOps .verified) env ctx (fuelOf crest)) prog hi us
          ds names holes cs st = .ok (os, st') ∧ RInvP P st' act ∧ os.length = cs.length ∧
        ∀ (j : Nat) (ctor : ConstantVal × Nat) (o : List NestFieldKind × ConLeche.Expr), cs[j]? = some ctor →
          os[j]? = some o → ∃ crest m ks nds cur,
            nestCrest names us ds holes (ctor.1.type.instantiateLevelParams ctor.1.levelParams us)
              = some crest ∧
            TypedWalk Ty NF KT P env ctx m (.tele act prog hi ctor.2 0 crest ks nds cur) ∧
            o.1 = ks ∧ o.2 = closeTelescope nds hi cur ∧
            P (nestCtorNf ctx prog hi us ds ctor.1 nds cur)
  | .frame act prog us ds grp => ∀ fuel, n ≤ fuel →
      FrameRunP P (pureOps .verified) env ctx (nestPos (pureOps .verified) env ctx fuel) act prog
        us ds grp

theorem newOkTyped_of {rec : List NestHole → Nat → Nat → ConLeche.Expr → NestState →
      CheckM (NestFieldKind × ConLeche.Expr × NestState)}
    {n : Nat} {act : List NestKey} {prog : List NestHole} {c : Name} {us : List ConLeche.Level}
    {ds : List ConLeche.Expr} {grp : List (Name × ConLeche.Expr)}
    (h : TypedWalk Ty NF KT P env ctx n (.frame act (nestWalkStack ctx prog ds) us ds grp))
    (hhead : (grp.headD default).1 = c)
    (hrun : FrameRunP P (pureOps .verified) env ctx rec act (nestWalkStack ctx prog ds) us ds grp) :
    NewOkP P (pureOps .verified) env ctx rec act prog c us ds := by
  cases h with
  | frame hne _ _ _ hinst _ hgrp _ _ _ _ =>
    rw [hhead] at hgrp
    exact ⟨grp, hne, hhead, fun p hp => by
      obtain ⟨nI, hI⟩ := hinst p hp
      exact ⟨nI, hI.run _ env⟩, hgrp, hrun⟩

/-- **The run of a literal walk with rows.** -/
theorem typedWalk_run (typed : TypingRun Ty) (normal : NormalizationRun NF)
    (keys : KeyTypingRun KT) {n : Nat} {J : PosJR} (h : TypedWalk Ty NF KT P env ctx n J) :
    TypedRunOK Ty NF KT P env ctx n J := by
  induction h with
  | @const n act prog dep kb e w hn hocc =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := normal env dep e w hn
    refine ⟨.ordinary, st, ?_, rfl, hI⟩
    rw [nestPos]
    simp only [hw, bind, Except.bind]
    rw [ite_eq_left (by simpa using hocc)]
    rfl
  | @pi n m act prog dep kb e a b k nb hn hocc ha hm hb ih =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := normal env dep e (.forallE a b) hn
    obtain ⟨k', st', hr, hk, hI'⟩ := ih f (by omega) st hI
    refine ⟨k', st', ?_, hk, hI'⟩
    rw [nestPos]
    simp only [hw, bind, Except.bind]
    rw [ite_eq_right (by simpa using hocc)]
    simp only [ha, Bool.false_eq_true, ite_false, hr]
    rfl
  | @hole n act prog dep kb e w i ty hn hocc hfn hlo hhi hlen hfree =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := normal env dep e w hn
    refine ⟨if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP), st, ?_, ?_, hI⟩
    · rw [nestPos]
      simp only [hw, bind, Except.bind]
      rw [ite_eq_right (by simpa using hocc)]
      simp only [hfn]
      split
      · simp [ConLeche.Expr.getAppFn] at hfn
      · rename_i hfn'
        simp only [nestHoleAt_of_root prog hlo hhi]
        have hc : ((w.getAppArgs.all fun x =>
              !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) &&
            (w.getAppArgs.length == ctx.nIdxs.getD (i - ctx.nP) 0))
            = true := by
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            Bool.not_eq_eq_eq_not, Bool.not_true]
          exact ⟨hfree, hlen⟩
        rw [ite_eq_left hc, ite_eq_left hhi]
        rfl
    · by_cases hkb : kb = 0 <;> simp [hkb]
  | @frameHole n act prog dep kb e w i ty h hn hocc hfn hlo hhi hk hfree har =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := normal env dep e w hn
    refine ⟨.inProgress, st, ?_, rfl, hI⟩
    rw [nestPos]
    simp only [hw, bind, Except.bind]
    rw [ite_eq_right (by simpa using hocc)]
    simp only [hfn]
    split
    · simp [ConLeche.Expr.getAppFn] at hfn
    · rename_i hfn'
      simp only [nestHoleAt_of_frame hlo hk]
      have hc : ((w.getAppArgs.all fun x =>
            !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) &&
          (w.getAppArgs.length == h.nIdx)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true]
        exact ⟨hfree, har⟩
      rw [ite_eq_left hc, ite_eq_right (by omega)]
      rfl
  | @cont n m act prog dep kb e w c us L nPc nI cty grp hn hocc hfn hnm hC hlen hquot hidx hds
      hdsw hsc hnI hact hhead hm hfr ih =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := normal env dep e w hn
    obtain ⟨k', st', hr, hk, hI'⟩ := nestCont_okP (rec := nestPos (pureOps .verified) env ctx f)
      (kb := kb) (us := us) hI hC hlen hquot hidx hds (hnI.run _ env) hact
      (newOkTyped_of hfr hhead (ih f (by omega)))
    refine ⟨k', st', ?_, hk, hI'⟩
    rw [nestPos]
    simp only [hw, bind, Except.bind]
    rw [ite_eq_right (by simpa using hocc)]
    simp only [hfn]
    rw [ite_eq_right (by simpa using hnm)]
    rw [hr]
    split
    · simp [ConLeche.Expr.getAppFn] at hfn
    · rfl
  | @frame n m act prog us ds grp ctors hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm hwalk ih =>
    intro fuel hf st hI
    have h₁ := nestGroupCtors_ok (ctx := ctx) (nPc := ds.length) _ ctors hctors
    obtain ⟨os, st', h', hI', -, -⟩ := ih (fun _ => fuel) (fun _ _ _ _ => by omega) st hI
    replace h' := And.intro h' True.intro
    refine ⟨st', ?_, hI'⟩
    have hk : familyKeyChecks (pureOps .verified) env ctx.find? (ctx.hiAt prog.length) us ds
        (grp.map (·.1)) = .ok () := (familyKeyChecks_ok _).mpr fun c hc => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc; exact keys _ _ _ _ _ _ (hkty p hp)
    simp only [nestFrame, bind, Except.bind, h₁, hk]
    rw [grpNews_mapIdx]
    split
    · rename_i heq; exact absurd (heq.symm.trans h'.1) (by simp)
    · rename_i v heq
      have := heq.symm.trans h'.1
      simp only [Except.ok.injEq] at this
      subst this
      rfl
  | ctorsNil =>
    intro fuelOf _ st hI
    exact ⟨[], st, rfl, hI, rfl, fun _ _ _ hj => by simp at hj⟩
  | @ctorsCons n m₁ m₂ act prog hi us ds names holes cv nF cs crest sv ks nds cur hnd hcrest
      hinfer hrow hm₁ htele hu4 hres hidx hm₂ hrest iht ihr =>
    intro fuelOf hf st hI
    have hty : (pureOps .verified).inferType env hi crest = .ok (.sort sv) :=
      typed _ _ _ _ hinfer
    have hsort : (pureOps .verified).ensureSort env hi (.sort sv) = .ok sv :=
      ensureSort_sort .verified env hi sv
    simp only [nestCtors, bind, Except.bind]
    rw [ite_eq_left hnd]
    simp only [hcrest, unwrapOr, pure, Except.pure, hty, hsort]
    obtain ⟨ks', st₁, h₁, hks, hI₁⟩ :=
      iht (fuelOf crest) (by have := hf _ List.mem_cons_self crest hcrest; omega) st hI
    simp only [h₁]
    subst hks
    rw [ite_eq_right (by
      rw [hu4]; simp)]
    rw [ite_eq_left (by simp [hres, hidx])]
    obtain ⟨os, st', h₂, hI', hosl, hos⟩ := ihr fuelOf
      (fun x hx c' hc' => by have := hf x (List.mem_cons_of_mem _ hx) c' hc'; omega)
      { st₁ with ctorNfs := st₁.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur) }
      ⟨hI₁.1, fun e he => by
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hI₁.2 e he
        · exact hrow⟩
    simp only [h₂]
    refine ⟨_, st', rfl, hI', by simp [hosl], fun j ctor o hj ho => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ho
      subst hj ho
      exact ⟨crest, m₁, ks', nds, cur, hcrest, htele, rfl, rfl, hrow⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj ho
      exact hos j ctor o hj ho
  | teleNil =>
    intro fuel _ st hI
    exact ⟨[], st, fun _ => rfl, rfl, hI⟩
  | @teleCons n m₁ m₃ act prog base nF j a b k nd ks nds res hm₁ ha hm₃ hb iha ihb =>
    intro fuel hf st hI
    obtain ⟨k₁, st₁, h₁, hk₁, hI₁⟩ := iha fuel (by omega) st hI
    obtain ⟨ks₂, st₃, h₃, hks₂, hI₃⟩ := ihb fuel (by omega) st₁ hI₁
    refine ⟨k₁ :: ks₂, st₃, fun err => ?_, by simp [hk₁, hks₂], hI₃⟩
    simp only [nestFields, bind, Except.bind, h₁]
    simp only [h₃]
    rfl

end Run


section Root

variable {Ty : Typing} {NF : Normalization} {KT : KeyTyping}
variable (typed : TypingRun Ty) (normal : NormalizationRun NF) (keys : KeyTypingRun KT)
include typed normal keys
variable {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}

/-- **The root frame's run, with rows**: every member's constructor list walked by a literal
derivation at the root key, within the constructors' fuel, from a state whose rows satisfy `P`.
Every constructor's kinds, normal form and recorded row are the derivation's. -/
theorem nestRoot_typedRows {holes : List ConLeche.Expr} :
    ∀ (css : List (List (ConstantVal × Nat))) (st : NestState), RInvP P st [] →
      (∀ cs ∈ css, ∃ n, (∀ x ∈ cs, ∀ crest, nestCrest ctx.names (ctx.lps.map .param) ctx.params
          holes (x.1.type.instantiateLevelParams x.1.levelParams (ctx.lps.map .param))
            = some crest → n ≤ whnfWalkFuel crest) ∧
        TypedWalk Ty NF KT P env ctx n (.ctors [] [] (ctx.hiAt 0)
        (ctx.lps.map .param) ctx.params ctx.names holes cs)) →
      ∃ outs st', nestRoot (pureOps .verified) env ctx holes css st = .ok (outs, st') ∧
        RInvP P st' [] ∧ outs.length = css.length ∧
        (∀ (c : Nat) (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × ConLeche.Expr)),
          css[c]? = some cs → outs[c]? = some os → os.length = cs.length) ∧
        ∀ (c : Nat) (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × ConLeche.Expr)),
          css[c]? = some cs → outs[c]? = some os →
          ∀ (j : Nat) (ctor : ConstantVal × Nat) (o : List NestFieldKind × ConLeche.Expr),
            cs[j]? = some ctor → os[j]? = some o → ∃ crest m ks nds cur,
              nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                (ctor.1.type.instantiateLevelParams ctor.1.levelParams (ctx.lps.map .param))
                = some crest ∧
              TypedWalk Ty NF KT P env ctx m (.tele [] [] (ctx.hiAt 0) ctor.2 0 crest ks nds cur) ∧
              o.1 = ks ∧ o.2 = closeTelescope nds (ctx.hiAt 0) cur ∧
              P (nestCtorNf ctx [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctor.1 nds cur)
  | [], st, hI, _ => ⟨[], st, rfl, hI, rfl, fun _ _ _ hc => by simp at hc, fun _ _ _ hc => by simp at hc⟩
  | cs :: css, st, hI, hall => by
    obtain ⟨n, hn, hd⟩ := hall cs List.mem_cons_self
    obtain ⟨os, st₁, h₁, hI₁, hosl, hos⟩ := typedWalk_run typed normal keys hd whnfWalkFuel hn st hI
    obtain ⟨outs, st', h₂, hI', hol, hosls, houts⟩ := nestRoot_typedRows css st₁ hI₁
      (fun cs' hcs' => hall cs' (List.mem_cons_of_mem _ hcs'))
    refine ⟨os :: outs, st', ?_, hI', by simp [hol], ?_, fun c cs' os' hc ho => ?_⟩
    · simp only [nestRoot, bind, Except.bind, h₁, h₂, pure, Except.pure]
    · intro c cs' os' hc ho
      cases c with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc ho
        subst hc ho
        exact hosl
      | succ c =>
        simp only [List.getElem?_cons_succ] at hc ho
        exact hosls c cs' os' hc ho
    · cases c with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc ho
        subst hc ho
        exact hos
      | succ c =>
        simp only [List.getElem?_cons_succ] at hc ho
        exact houts c cs' os' hc ho

/-- **The nested positivity check succeeds on a root literal walk, and its table keeps `P`.** -/
theorem nestedBlockPositivity_typedRows {holes : List ConLeche.Expr}
    (hh : nestHoles ctx = some holes) {ctorss : List (List (ConstantVal × Nat))}
    (hunif : ∀ cs ∈ ctorss, ∀ ctor ∈ cs, nestUniformOk ctx ctor.1 = true)
    (hall : ∀ cs ∈ ctorss, ∃ n, (∀ x ∈ cs, ∀ crest,
        nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
          (x.1.type.instantiateLevelParams x.1.levelParams (ctx.lps.map .param)) = some crest →
        n ≤ whnfWalkFuel crest) ∧
      TypedWalk Ty NF KT P env ctx n (.ctors [] [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params
        ctx.names holes cs)) :
    ∃ r, nestedBlockPositivity (pureOps .verified) env ctx ctorss = .ok r ∧
      ∀ e ∈ r.ctorNfs.toList, P e := by
  obtain ⟨outs, st', h, hI, -, -, -⟩ := nestRoot_typedRows typed normal keys (P := P) (env := env) (ctx := ctx)
    (holes := holes) ctorss {} ⟨rfl, fun e he => by simp at he⟩ hall
  have hU : nestUniform (m := CheckM) ctx ctorss = .ok () := by
    unfold nestUniform
    rw [(List.findSome?_eq_none_iff).mpr fun cs hcs =>
      List.find?_eq_none.mpr fun ctor hctor => by simp [hunif cs hcs ctor hctor]]
    rfl
  refine ⟨⟨st'.keys, outs.map (·.map (·.1)), outs.map (·.map (·.2)), st'.ctorNfs⟩, ?_, hI.2⟩
  simp only [nestedBlockPositivity, bind, Except.bind, hh, unwrapOr, pure, Except.pure, hU, h]

end Root


end VLean.FamilySoundness.NestedTypedWalkRows
