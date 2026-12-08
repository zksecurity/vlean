import Proof.Families.NestedLiteralWalk
import Proof.Families.NestedLiteralRules

/-!
# The literal walk with its recorded rows, and its run

`LiteralWalkP P` is `LiteralWalk` with one more premise at each constructor of a frame or of
the root: the row the walk records (`nestCtorNf`) satisfies the predicate `P`. Its run
(`literalWalkP_run`) succeeds from every state whose recorded rows satisfy `P`, with the same
kinds and normal forms, and every row of the output state satisfies `P` as well (the run only
pushes the rows the derivation names).
-/

set_option autoImplicit false
namespace VLean.Families.NestedLiteralWalkRows
open ConLeche VLean.Families.NestedLiteralWhnf VLean.Families.NestedLiteralKeys
  VLean.FamilySoundness.NestedLiteralInference VLean.Families.NestedLiteralWalk

/-- **The literal walk, recording only rows with `P`.** -/
inductive LiteralWalkP (P : NestCtorNf → Prop) (env : Env) (ctx : NestCtx) : Nat → PosJR → Prop where
  | const {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr}
      (hlit : WalkWhnf env e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      LiteralWalkP P env ctx (n + 1) (.field act prog dep kb e .ordinary e)
  | pi {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {a b : Expr}
      {k : NestFieldKind} {nb : Expr}
      (hocc : (Expr.forallE a b).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hm : m < n)
      (hb : LiteralWalkP P env ctx m
        (.field act prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) k nb)) :
      LiteralWalkP P env ctx n (.field act prog dep kb (.forallE a b) k (.forallE a (nb.abstract1 dep)))
  | hole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr} {i : Nat}
      {ty : Expr}
      (hlit : WalkWhnf env e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .fvar i ty) (hlo : ctx.nP ≤ i) (hhi : i < ctx.hiAt 0)
      (hlen : e.getAppArgs.length = ctx.nIdxs.getD (i - ctx.nP) 0)
      (hfree : ∀ x ∈ e.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      LiteralWalkP P env ctx (n + 1)
        (.field act prog dep kb e
          (if kb = 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP)) e)
  | frameHole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr}
      {i : Nat} {ty : Expr} {h : NestHole}
      (hlit : WalkWhnf env e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .fvar i ty) (hlo : ctx.hiAt 0 ≤ i) (hhi : i < ctx.hiAt prog.length)
      (hk : prog.reverse[i - ctx.hiAt 0]? = some h)
      (hfree : ∀ x ∈ e.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (har : e.getAppArgs.length = h.nIdx) :
      LiteralWalkP P env ctx (n + 1) (.field act prog dep kb e .inProgress e)
  | cont {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr}
      {c : Name} {us : List Level} {L : List (ConstantVal × Nat)} {nPc nI : Nat} {cty : Expr}
      {grp : List (Name × Expr)}
      (hlit : LiteralWhnf env e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .const c us) (hnm : ctx.names.contains c = false)
      (hC : nestContainer ctx c = some (nPc, L)) (hlen : e.getAppArgs.length = nPc + nI)
      (hquot : c ≠ quotName)
      (hidx : ∀ x ∈ e.getAppArgs.drop nPc,
        x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hds : ∀ x ∈ e.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length)
      (hdsw : ∀ x ∈ e.getAppArgs.take nPc, Expr.WScoped (ctx.hiAt prog.length) x)
      (hsc : ProgScoped ctx prog)
      (hnI : NestInstLit ctx (ctx.hiAt prog.length) ⟨c, us, e.getAppArgs.take nPc⟩ nI cty)
      (hact : ⟨c, us, e.getAppArgs.take nPc⟩ ∉ act)
      (hhead : (grp.headD default).1 = c)
      (hm : m < n)
      (hfr : LiteralWalkP P env ctx m
        (.frame act (nestWalkStack ctx prog (e.getAppArgs.take nPc)) us (e.getAppArgs.take nPc)
          grp)) :
      LiteralWalkP P env ctx n (.field act prog dep kb e (.nested (kb != 0)) e)
  | frame {n m : Nat} {act : List NestKey} {prog : List NestHole} {us : List Level}
      {ds : List Expr} {grp : List (Name × Expr)} {ctors : List (ConstantVal × Nat)}
      (hne : grp ≠ [])
      (hhd : ctx.names.contains (grp.headD default).1 = false ∧ (grp.headD default).1 ≠ quotName)
      (hhdC : ∃ L, nestContainer ctx (grp.headD default).1 = some (ds.length, L))
      (hnd : (grp.map (·.1)).Nodup)
      (hinst : ∀ p ∈ grp, ∃ nI, NestInstLit ctx (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ nI p.2)
      (hblk : ∀ p ∈ grp.tail, (nestBlockOf ctx (grp.headD default).1).contains p.1 = true)
      (hgrp : grp.map (·.1) = (grp.headD default).1 :: nestFrameMates ctx (grp.headD default).1)
      (hctors : groupCtors ctx ds.length (grp.map (·.1)) = some ctors)
      (hkty : ∀ p ∈ grp, FamilyKeyLit ctx env (ctx.hiAt prog.length) p.1 us ds)
      (hm : m ≤ n)
      (hwalk : LiteralWalkP P env ctx m
        (.ctors (grpKeys us ds grp ++ act)
          ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
          (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
          (grpHoles (ctx.hiAt prog.length) grp) ctors)) :
      LiteralWalkP P env ctx n (.frame act prog us ds grp)
  | ctorsNil {n : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat} {us : List Level}
      {ds : List Expr} {names : List Name} {holes : List Expr} :
      LiteralWalkP P env ctx n (.ctors act prog hi us ds names holes [])
  | ctorsCons {n m₁ m₂ : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat}
      {us : List Level} {ds : List Expr} {names : List Name} {holes : List Expr} {cv : ConstantVal}
      {nF : Nat} {cs : List (ConstantVal × Nat)} {crest : Expr} {sv : Level}
      {ks : List NestFieldKind} {nds : List Expr} {cur : Expr}
      (hnd : Name.nodup cv.levelParams = true)
      (hcrest : nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us)
        = some crest)
      (hinfer : LiteralInfer env hi crest (.sort sv))
      (hrow : P (nestCtorNf ctx prog hi us ds cv nds cur))
      (hm₁ : m₁ ≤ n)
      (htele : LiteralWalkP P env ctx m₁ (.tele act prog hi nF 0 crest ks nds cur))
      (hu4 : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
        structUsedLater (closeTelescope nds hi cur) 0 i) = false)
      (hres : nestResHead cur = true)
      (hidx : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true)
      (hm₂ : m₂ ≤ n)
      (hrest : LiteralWalkP P env ctx m₂ (.ctors act prog hi us ds names holes cs)) :
      LiteralWalkP P env ctx n (.ctors act prog hi us ds names holes ((cv, nF) :: cs))
  | teleNil {n : Nat} {act : List NestKey} {prog : List NestHole} {base j : Nat} {cur : Expr} :
      LiteralWalkP P env ctx n (.tele act prog base 0 j cur [] [] cur)
  | teleCons {n m₁ m₃ : Nat} {act : List NestKey} {prog : List NestHole} {base nF j : Nat}
      {a b : Expr} {k : NestFieldKind} {nd : Expr} {ks : List NestFieldKind}
      {nds : List Expr} {res : Expr}
      (hm₁ : m₁ ≤ n)
      (ha : LiteralWalkP P env ctx m₁ (.field act prog (base + j) 0 a k nd))
      (hm₃ : m₃ ≤ n)
      (hb : LiteralWalkP P env ctx m₃
        (.tele act prog base nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) ks nds res)) :
      LiteralWalkP P env ctx n
        (.tele act prog base (nF + 1) j (.forallE a b) (k :: ks) (nd :: nds) res)


/-- Forget the row premises. -/
theorem LiteralWalkP.forget {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx} {n : Nat} {J : PosJR}
    (h : LiteralWalkP P env ctx n J) : LiteralWalk env ctx n J := by
  induction h with
  | const hlit hocc => exact .const hlit hocc
  | pi hocc ha hm hb ihb => exact .pi hocc ha hm ihb
  | hole hlit hocc hfn hlo hhi hlen hfree => exact .hole hlit hocc hfn hlo hhi hlen hfree
  | frameHole hlit hocc hfn hlo hhi hk hfree har => exact .frameHole hlit hocc hfn hlo hhi hk hfree har
  | cont hlit hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm hfr ihfr =>
    exact .cont hlit hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm ihfr
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm hwalk ihwalk =>
    exact .frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm ihwalk
  | ctorsNil => exact .ctorsNil
  | ctorsCons hnd hcrest hinfer hrow hm₁ htele hu4 hres hidx hm₂ hrest ihtele ihrest =>
    exact .ctorsCons hnd hcrest hinfer hm₁ ihtele hu4 hres hidx hm₂ ihrest
  | teleNil => exact .teleNil
  | teleCons hm₁ ha hm₃ hb ihha ihhb => exact .teleCons hm₁ ihha hm₃ ihhb

/-! ## The run invariant with rows -/

/-- The run's state: the in-progress list is `act`, and every recorded row satisfies `P`. -/
def RInvP (P : NestCtorNf → Prop) (st : NestState) (act : List NestKey) : Prop :=
  st.active = act ∧ ∀ e ∈ st.ctorNfs.toList, P e

section Helpers

variable {P : NestCtorNf → Prop} {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}

/-- What a frame's run needs of its walk, with rows. -/
def FrameRunP (P : NestCtorNf → Prop) (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx)
    (rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState))
    (act : List NestKey) (prog : List NestHole) (us : List Level) (ds : List Expr)
    (grp : List (Name × Expr)) : Prop :=
  ∀ st, RInvP P st (grpKeys us ds grp ++ act) →
    ∃ st', nestFrame ctx ops env rec prog (ctx.hiAt prog.length) us ds ds.length grp st
      = .ok st' ∧ RInvP P st' (grpKeys us ds grp ++ act)

variable {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)}

theorem nestContNew_okP {prog : List NestHole} {kb : Nat} {c : Name} {us : List Level}
    {ds : List Expr} {nPc : Nat} {cty : Expr} {st : NestState} {act : List NestKey}
    {grp : List (Name × Expr)}
    (hI : RInvP P st act) (hnPc : ds.length = nPc)
    (hne : grp ≠ []) (hhead : grp.headD default = (c, cty))
    (hinst : ∀ p ∈ grp, ∃ nI, nestInstType (m := CheckM) ctx ops env
      (ctx.hiAt (nestWalkStack ctx prog ds).length) ⟨p.1, us, ds⟩ = .ok (nI, p.2))
    (hgrp : grp.map (·.1) = c :: nestFrameMates ctx c)
    (hfr : FrameRunP P ops env ctx rec act (nestWalkStack ctx prog ds) us ds grp) :
    ∃ k st', nestContNew ctx ops env rec prog kb c us ds nPc cty st = .ok (k, st') ∧
      k = .nested (kb != 0) ∧ RInvP P st' act := by
  subst hnPc
  obtain ⟨⟨c', cty'⟩, rest, rfl⟩ : ∃ p rest, grp = p :: rest := by
    cases grp with
    | nil => exact absurd rfl hne
    | cons p rest => exact ⟨p, rest, rfl⟩
  simp only [List.headD_cons, Prod.mk.injEq] at hhead
  obtain ⟨h1, h2⟩ := hhead
  subst h1
  subst cty'
  have hmap : rest.map (·.1) = nestFrameMates ctx c' := by
    simpa using hgrp
  have hgrow := nestGrowGroup_ok (ctx := ctx) (hi := ctx.hiAt (nestWalkStack ctx prog ds).length)
    (us := us) (ds := ds) rest [(c', cty)] (fun p hp => hinst p (List.mem_cons_of_mem _ hp))
  rw [hmap] at hgrow
  obtain ⟨st₁, hf₁, hI₁⟩ := hfr { st with active := grpKeys us ds ((c', cty) :: rest) ++ st.active }
    ⟨by show _ ++ st.active = _; rw [hI.1], hI.2⟩
  simp only [nestContNew, bind, Except.bind, hgrow, List.singleton_append]
  have hf₁' : nestFrame ctx ops env rec (nestWalkStack ctx prog ds)
      (ctx.hiAt (nestWalkStack ctx prog ds).length) us ds ds.length ((c', cty) :: rest)
      { st with active := (List.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey))
        ((c', cty) :: rest) ++ st.active) } = .ok st₁ := hf₁
  rw [hf₁']
  exact ⟨_, _, rfl, rfl, hI.1, hI₁.2⟩

/-- The preconditions of a frame walk at the walk stack, with rows. -/
def NewOkP (P : NestCtorNf → Prop) (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx)
    (rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState))
    (act : List NestKey) (prog : List NestHole) (c : Name) (us : List Level) (ds : List Expr) :
    Prop :=
  ∃ grp : List (Name × Expr), grp ≠ [] ∧ (grp.headD default).1 = c ∧
    (∀ p ∈ grp, ∃ nI, nestInstType (m := CheckM) ctx ops env
      (ctx.hiAt (nestWalkStack ctx prog ds).length) ⟨p.1, us, ds⟩ = .ok (nI, p.2)) ∧
    grp.map (·.1) = c :: nestFrameMates ctx c ∧
    FrameRunP P ops env ctx rec act (nestWalkStack ctx prog ds) us ds grp

theorem nestContNew_okP' {prog : List NestHole} {kb : Nat} {c : Name} {us : List Level}
    {ds : List Expr} {nPc nI : Nat} {cty : Expr} {st : NestState} {act : List NestKey}
    (hI : RInvP P st act) (hnPc : ds.length = nPc)
    (hnI : nestInstType (m := CheckM) ctx ops env (ctx.hiAt prog.length) ⟨c, us, ds⟩ = .ok (nI, cty))
    (hnew : NewOkP P ops env ctx rec act prog c us ds) :
    ∃ k st', nestContNew ctx ops env rec prog kb c us ds nPc cty st = .ok (k, st') ∧
      k = .nested (kb != 0) ∧ RInvP P st' act := by
  obtain ⟨grp, hne, hhead, hinst, hgrp, hfr⟩ := hnew
  have hmono := nestInstType_mono_hi (show ctx.hiAt (nestWalkStack ctx prog ds).length ≤
    ctx.hiAt prog.length by unfold nestWalkStack; split <;> simp [NestCtx.hiAt]) hnI
  have hhd : grp.headD default = (c, cty) := by
    cases grp with
    | nil => exact absurd rfl hne
    | cons p rest =>
      obtain ⟨nI', h'⟩ := hinst p List.mem_cons_self
      simp only [List.headD_cons] at hhead ⊢
      rw [hhead, hmono] at h'
      obtain ⟨-, h2⟩ : nI = nI' ∧ cty = p.2 := by simpa using h'
      rw [h2, ← hhead]
  exact nestContNew_okP hI hnPc hne hhd hinst hgrp hfr

theorem nestContKey_okP {prog : List NestHole} {kb : Nat} {c : Name} {us : List Level}
    {ds : List Expr} {nPc nI : Nat} {cty : Expr} {st : NestState} {act : List NestKey}
    (hI : RInvP P st act) (hnPc : ds.length = nPc)
    (hnI : nestInstType (m := CheckM) ctx ops env (ctx.hiAt prog.length) ⟨c, us, ds⟩ = .ok (nI, cty))
    (hact : (⟨c, us, ds⟩ : NestKey) ∉ act)
    (hnew : NewOkP P ops env ctx rec act prog c us ds) :
    ∃ k st', nestContKey ctx ops env rec prog kb c us ds nPc cty st = .ok (k, st') ∧
      k = .nested (kb != 0) ∧ RInvP P st' act := by
  unfold nestContKey
  have hactc : st.active.contains ⟨c, us, ds⟩ = false := by
    rw [show st.active = act from hI.1]; simpa using hact
  rw [ite_eq_right (by rw [hactc]; simp)]
  split
  · exact ⟨_, _, rfl, rfl, hI⟩
  · exact nestContNew_okP' hI hnPc hnI hnew

theorem nestCont_okP {prog : List NestHole} {kb : Nat} {c : Name} {us : List Level}
    {args : List Expr} {st : NestState} {act : List NestKey} {L : List (ConstantVal × Nat)}
    {nPc nI : Nat} {cty : Expr}
    (hI : RInvP P st act) (hC : nestContainer ctx c = some (nPc, L))
    (hlen : args.length = nPc + nI) (hquot : c ≠ quotName)
    (hidx : ∀ x ∈ args.drop nPc, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
    (hds : ∀ x ∈ args.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length)
    (hnI : nestInstType (m := CheckM) ctx ops env (ctx.hiAt prog.length) ⟨c, us, args.take nPc⟩
      = .ok (nI, cty))
    (hact : (⟨c, us, args.take nPc⟩ : NestKey) ∉ act)
    (hnew : NewOkP P ops env ctx rec act prog c us (args.take nPc)) :
    ∃ k st', nestCont ctx ops env rec prog kb c us args st = .ok (k, st') ∧
      k = .nested (kb != 0) ∧ RInvP P st' act := by
  unfold nestCont
  simp only [bind, Except.bind, hC, unwrapOr, pure, Except.pure]
  rw [ite_eq_right (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_false,
      not_or, not_exists, not_and, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact ⟨by omega, fun x hx => by simpa using hidx x hx⟩)]
  rw [ite_eq_right (by simpa using hquot)]
  rw [ite_eq_left (by
    rw [List.all_eq_true]
    intro x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact hds x hx)]
  simp only [hnI]
  rw [ite_eq_left (by simp [hlen])]
  exact nestContKey_okP hI (by simp; omega) hnI hact hnew

end Helpers

section Run

variable {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}

/-- **The claim of the run at a judgment**: from every state the judgment's in-progress list
describes whose rows satisfy `P`, the corresponding run, at every fuel at least the index,
succeeds with the judgment's kinds and normal forms, and its output state's rows satisfy `P`. -/
def RunOKP (P : NestCtorNf → Prop) (env : Env) (ctx : NestCtx) (n : Nat) : PosJR → Prop
  | .field act prog dep kb e k nf => ∀ fuel, n ≤ fuel → ∀ st, RInvP P st act →
      ∃ k' st', nestPos (pureOps .verified) env ctx fuel prog dep kb e st = .ok (k', nf, st') ∧
        k' = k ∧ RInvP P st' act
  | .tele act prog base nF j cur ks nds res => ∀ fuel, n ≤ fuel → ∀ st, RInvP P st act →
      ∃ ks' st', (∀ err, nestFields (nestPos (pureOps .verified) env ctx fuel) prog base
          err nF j cur st = .ok (ks', nds, res, st')) ∧ ks' = ks ∧ RInvP P st' act
  | .ctors act prog hi us ds names holes cs => ∀ fuelOf : Expr → Nat,
      (∀ x ∈ cs, ∀ crest, nestCrest names us ds holes
        (x.1.type.instantiateLevelParams x.1.levelParams us) = some crest →
        n ≤ fuelOf crest) → ∀ st, RInvP P st act →
      ∃ os st', nestCtors ctx (pureOps .verified) env
          (fun crest => nestPos (pureOps .verified) env ctx (fuelOf crest)) prog hi us
          ds names holes cs st = .ok (os, st') ∧ RInvP P st' act ∧ os.length = cs.length ∧
        ∀ (j : Nat) (ctor : ConstantVal × Nat) (o : List NestFieldKind × Expr), cs[j]? = some ctor →
          os[j]? = some o → ∃ crest m ks nds cur,
            nestCrest names us ds holes (ctor.1.type.instantiateLevelParams ctor.1.levelParams us)
              = some crest ∧
            LiteralWalkP P env ctx m (.tele act prog hi ctor.2 0 crest ks nds cur) ∧
            o.1 = ks ∧ o.2 = closeTelescope nds hi cur ∧
            P (nestCtorNf ctx prog hi us ds ctor.1 nds cur)
  | .frame act prog us ds grp => ∀ fuel, n ≤ fuel →
      FrameRunP P (pureOps .verified) env ctx (nestPos (pureOps .verified) env ctx fuel) act prog
        us ds grp

theorem newOkP_of {rec : List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)}
    {n : Nat} {act : List NestKey} {prog : List NestHole} {c : Name} {us : List Level}
    {ds : List Expr} {grp : List (Name × Expr)}
    (h : LiteralWalkP P env ctx n (.frame act (nestWalkStack ctx prog ds) us ds grp))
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
theorem literalWalkP_run {n : Nat} {J : PosJR} (h : LiteralWalkP P env ctx n J) :
    RunOKP P env ctx n J := by
  induction h with
  | @const n act prog dep kb e hlit hocc =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := hlit.run .verified dep
    refine ⟨.ordinary, st, ?_, rfl, hI⟩
    rw [nestPos]
    simp only [hw, bind, Except.bind]
    rw [ite_eq_left (by simpa using hocc)]
    simp only [ite_self]
    rfl
  | @pi n m act prog dep kb a b k nb hocc ha hm hb ih =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := WalkWhnf.run (env := env) (Or.inl (.forallE a b)) .verified dep
    obtain ⟨k', st', hr, hk, hI'⟩ := ih f (by omega) st hI
    refine ⟨k', st', ?_, hk, hI'⟩
    rw [nestPos]
    simp only [hw, bind, Except.bind]
    rw [ite_eq_right (by simpa using hocc)]
    simp only [ha, Bool.false_eq_true, ite_false, hr]
    rfl
  | @hole n act prog dep kb e i ty hlit hocc hfn hlo hhi hlen hfree =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := hlit.run .verified dep
    refine ⟨if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP), st, ?_, ?_, hI⟩
    · rw [nestPos]
      simp only [hw, bind, Except.bind]
      rw [ite_eq_right (by simpa using hocc)]
      simp only [hfn]
      split
      · simp [Expr.getAppFn] at hfn
      · rename_i hfn'
        simp only [nestHoleAt_of_root prog hlo hhi]
        have hc : ((e.getAppArgs.all fun x =>
              !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) &&
            (e.getAppArgs.length == ctx.nIdxs.getD (i - ctx.nP) 0))
            = true := by
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            Bool.not_eq_eq_eq_not, Bool.not_true]
          exact ⟨hfree, hlen⟩
        rw [ite_eq_left hc, ite_eq_left hhi]
        rfl
    · by_cases hkb : kb = 0 <;> simp [hkb]
  | @frameHole n act prog dep kb e i ty h hlit hocc hfn hlo hhi hk hfree har =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := hlit.run .verified dep
    refine ⟨.inProgress, st, ?_, rfl, hI⟩
    rw [nestPos]
    simp only [hw, bind, Except.bind]
    rw [ite_eq_right (by simpa using hocc)]
    simp only [hfn]
    split
    · simp [Expr.getAppFn] at hfn
    · rename_i hfn'
      simp only [nestHoleAt_of_frame hlo hk]
      have hc : ((e.getAppArgs.all fun x =>
            !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) &&
          (e.getAppArgs.length == h.nIdx)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true]
        exact ⟨hfree, har⟩
      rw [ite_eq_left hc, ite_eq_right (by omega)]
      rfl
  | @cont n m act prog dep kb e c us L nPc nI cty grp hlit hocc hfn hnm hC hlen hquot hidx hds
      hdsw hsc hnI hact hhead hm hfr ih =>
    intro fuel hf st hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hw := WalkWhnf.run (env := env) (Or.inl hlit) .verified dep
    obtain ⟨k', st', hr, hk, hI'⟩ := nestCont_okP (rec := nestPos (pureOps .verified) env ctx f)
      (kb := kb) (us := us) hI hC hlen hquot hidx hds (hnI.run _ env) hact
      (newOkP_of hfr hhead (ih f (by omega)))
    refine ⟨k', st', ?_, hk, hI'⟩
    rw [nestPos]
    simp only [hw, bind, Except.bind]
    rw [ite_eq_right (by simpa using hocc)]
    simp only [hfn]
    rw [ite_eq_right (by simpa using hnm)]
    rw [hr]
    split
    · simp [Expr.getAppFn] at hfn
    · rfl
  | @frame n m act prog us ds grp ctors hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm hwalk ih =>
    intro fuel hf st hI
    have h₁ := nestGroupCtors_ok (ctx := ctx) (nPc := ds.length) _ ctors hctors
    obtain ⟨os, st', h', hI', -, -⟩ := ih (fun _ => fuel) (fun _ _ _ _ => by omega) st hI
    replace h' := And.intro h' True.intro
    refine ⟨st', ?_, hI'⟩
    have hk : familyKeyChecks (pureOps .verified) env ctx.find? (ctx.hiAt prog.length) us ds
        (grp.map (·.1)) = .ok () := (familyKeyChecks_ok _).mpr fun c hc => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc; exact (hkty p hp).run .verified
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
      hinfer.run .verified false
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

variable {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}

/-- **The root frame's run, with rows**: every member's constructor list walked by a literal
derivation at the root key, within the constructors' fuel, from a state whose rows satisfy `P`.
Every constructor's kinds, normal form and recorded row are the derivation's. -/
theorem nestRoot_literalRows {holes : List Expr} :
    ∀ (css : List (List (ConstantVal × Nat))) (st : NestState), RInvP P st [] →
      (∀ cs ∈ css, ∃ n, (∀ x ∈ cs, ∀ crest, nestCrest ctx.names (ctx.lps.map .param) ctx.params
          holes (x.1.type.instantiateLevelParams x.1.levelParams (ctx.lps.map .param))
            = some crest → n ≤ whnfWalkFuel crest) ∧
        LiteralWalkP P env ctx n (.ctors [] [] (ctx.hiAt 0)
        (ctx.lps.map .param) ctx.params ctx.names holes cs)) →
      ∃ outs st', nestRoot (pureOps .verified) env ctx holes css st = .ok (outs, st') ∧
        RInvP P st' [] ∧ outs.length = css.length ∧
        (∀ (c : Nat) (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × Expr)),
          css[c]? = some cs → outs[c]? = some os → os.length = cs.length) ∧
        ∀ (c : Nat) (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × Expr)),
          css[c]? = some cs → outs[c]? = some os →
          ∀ (j : Nat) (ctor : ConstantVal × Nat) (o : List NestFieldKind × Expr),
            cs[j]? = some ctor → os[j]? = some o → ∃ crest m ks nds cur,
              nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                (ctor.1.type.instantiateLevelParams ctor.1.levelParams (ctx.lps.map .param))
                = some crest ∧
              LiteralWalkP P env ctx m (.tele [] [] (ctx.hiAt 0) ctor.2 0 crest ks nds cur) ∧
              o.1 = ks ∧ o.2 = closeTelescope nds (ctx.hiAt 0) cur ∧
              P (nestCtorNf ctx [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctor.1 nds cur)
  | [], st, hI, _ => ⟨[], st, rfl, hI, rfl, fun _ _ _ hc => by simp at hc, fun _ _ _ hc => by simp at hc⟩
  | cs :: css, st, hI, hall => by
    obtain ⟨n, hn, hd⟩ := hall cs List.mem_cons_self
    obtain ⟨os, st₁, h₁, hI₁, hosl, hos⟩ := literalWalkP_run hd whnfWalkFuel hn st hI
    obtain ⟨outs, st', h₂, hI', hol, hosls, houts⟩ := nestRoot_literalRows css st₁ hI₁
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
theorem nestedBlockPositivity_literalRows {holes : List Expr}
    (hh : nestHoles ctx = some holes) {ctorss : List (List (ConstantVal × Nat))}
    (hunif : ∀ cs ∈ ctorss, ∀ ctor ∈ cs, nestUniformOk ctx ctor.1 = true)
    (hall : ∀ cs ∈ ctorss, ∃ n, (∀ x ∈ cs, ∀ crest,
        nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
          (x.1.type.instantiateLevelParams x.1.levelParams (ctx.lps.map .param)) = some crest →
        n ≤ whnfWalkFuel crest) ∧
      LiteralWalkP P env ctx n (.ctors [] [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params
        ctx.names holes cs)) :
    ∃ r, nestedBlockPositivity (pureOps .verified) env ctx ctorss = .ok r ∧
      ∀ e ∈ r.ctorNfs.toList, P e := by
  obtain ⟨outs, st', h, hI, -, -, -⟩ := nestRoot_literalRows (P := P) (env := env) (ctx := ctx)
    (holes := holes) ctorss {} ⟨rfl, fun e he => by simp at he⟩ hall
  have hU : nestUniform (m := CheckM) ctx ctorss = .ok () := by
    unfold nestUniform
    rw [(List.findSome?_eq_none_iff).mpr fun cs hcs =>
      List.find?_eq_none.mpr fun ctor hctor => by simp [hunif cs hcs ctor hctor]]
    rfl
  refine ⟨⟨st'.keys, outs.map (·.map (·.1)), outs.map (·.map (·.2)), st'.ctorNfs⟩, ?_, hI.2⟩
  simp only [nestedBlockPositivity, bind, Except.bind, hh, unwrapOr, pure, Except.pure, hU, h]

end Root

end VLean.Families.NestedLiteralWalkRows
