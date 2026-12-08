import Proof.Families.NestedLiteralWhnf
import Proof.Families.NestedLiteralKeys
import ConLeche.Complete.PosDerivComplete
import Proof.Families.NestedLiteralRules

/-!
# A literal positivity walk, and its run

`ConLeche.PosDR` is the run-complete derivation of the positivity walk. Every constructor reads
the operations of the checker (`ops.whnf`, `ops.inferType`, `ops.ensureSort`, and the run results
of `nestInstType` and `familyKeyCheck`). `LiteralWalk` mirrors it with each of those run premises
replaced by a finite literal certificate:

* a field's weak-head normal form is itself, certified by `WalkWhnf` (`LiteralWhnf`, or an
  application spine of a free variable: an indexed hole);
* a constructor's instantiated type is typed by `LiteralInfer` at a sort;
* a container's instantiated type is `NestInstLit` (`nestInstType_literal`'s conditions);
* a frame's family key check is `FamilyKeyLit` (a stored family whose telescope shows, with
  `SpineTyped` arguments).

`LiteralWalk.toPosDR` shows each literal derivation is a `PosDR` at the pure operations.
-/

set_option autoImplicit false
namespace VLean.Families.NestedLiteralWalk
open ConLeche VLean.Families.NestedLiteralWhnf VLean.Families.NestedLiteralKeys
  VLean.FamilySoundness.NestedLiteralInference

/-! ## Free-variable spines are weak-head normal forms -/

/-- An application spine headed by a free variable (an indexed hole). -/
inductive FvarSpine : Expr → Prop
  | fvar (i : Nat) (ty : Expr) : FvarSpine (.fvar i ty)
  | app {f : Expr} (h : FvarSpine f) (a : Expr) : FvarSpine (.app f a)

theorem FvarSpine.head {e : Expr} (h : FvarSpine e) : ∃ i ty, e.getAppFn = .fvar i ty := by
  induction h with
  | fvar i ty => exact ⟨i, ty, rfl⟩
  | app _ a ih => simpa [Expr.getAppFn] using ih

theorem FvarSpine.whnfCore {mode : CheckMode} {eager : Bool} {env : Env} {e : Expr}
    (h : FvarSpine e) (d : Nat) : whnfCore mode eager env d e false = .ok e := by
  induction h with
  | fvar i ty => rw [whnfCore_unfold]; rfl
  | @app f hf a ih =>
    have hc : (pureFns mode eager env).whnfCore false d f = .ok f := by rw [whnfCore_def]; exact ih
    have hi : iotaRec mode (pureFns mode eager env) env d (.app f a) = .ok none := by
      rw [Cached.iotaRec_notconst (fun c us he => by
        obtain ⟨i, ty, h2⟩ := hf.head
        simp [Expr.getAppFn] at he h2; rw [h2] at he; cases he)]
      rfl
    have hnl : ∀ x y, f ≠ .lam x y := by
      intro x y e; subst e; cases hf
    rw [whnfCore_unfold]
    simp only [whnfCoreBody]
    rw [hc]
    simp only [bind, Except.bind]
    cases f with
    | lam x y => exact absurd rfl (hnl x y)
    | _ => rw [hi]; rfl

theorem FvarSpine.reduceNat {env : Env} {e : Expr} (h : FvarSpine e) (r : CoreFns) (d : Nat) :
    reduceNat r env d e = .ok none := by
  cases h with
  | fvar => rfl
  | app hf a =>
    cases hf with
    | fvar => simp [ConLeche.reduceNat, pure, Except.pure]
    | app hg b =>
      cases hg with
      | fvar => simp [ConLeche.reduceNat, pure, Except.pure]
      | app _ _ => simp [ConLeche.reduceNat, pure, Except.pure]

theorem FvarSpine.unfold {env : Env} {e : Expr} (h : FvarSpine e) : unfoldDefinition env e = none := by
  obtain ⟨i, ty, hh⟩ := h.head
  simp [unfoldDefinition, hh]

theorem FvarSpine.whnf {mode : CheckMode} {eager : Bool} {env : Env} {e : Expr}
    (h : FvarSpine e) (d : Nat) : ConLeche.whnf mode eager env d e = .ok e :=
  whnf_of_stuck (h.whnfCore d) (h.reduceNat _ d) h.unfold

/-- A literal weak-head normal form, or a free-variable spine. -/
def WalkWhnf (env : Env) (e : Expr) : Prop := LiteralWhnf env e ∨ FvarSpine e

theorem WalkWhnf.run {env : Env} {e : Expr} (h : WalkWhnf env e) (mode : CheckMode) (d : Nat) :
    (pureOps mode).whnf env d e = .ok e := by
  rcases h with h | h
  · exact pureOps_whnf_literal h
  · exact h.whnf d

/-! ## The literal certificates -/

/-- **A container's instantiated type, literally** (the conditions of `nestInstType_literal`). -/
def NestInstLit (ctx : NestCtx) (hi : Nat) (key : NestKey) (nI : Nat) (cty : Expr) : Prop :=
  ∃ (cvC : ConstantVal) (capsC : IndCaps) (s : Level),
    ctx.find? key.cname = some (.indInfo cvC capsC) ∧ key.lvls.length = cvC.levelParams.length ∧
    formerDefHeaded cvC = false ∧ (cvC.type.stripPis key.ds.length).isSome = true ∧
    instPisWith key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) = some cty ∧
    cty.piBinders.2 = .sort s ∧
    (cty.piBinders.1.any fun b => b.nestOcc ctx.names ctx.nP hi) = false ∧
    Level.isEquiv s ctx.sort = some true ∧ nI = cty.piBinders.1.length

theorem NestInstLit.run {ctx : NestCtx} {hi : Nat} {key : NestKey} {nI : Nat} {cty : Expr}
    (h : NestInstLit ctx hi key nI cty) (ops : CheckerOps CheckM) (env : Env) :
    nestInstType ctx ops env hi key = .ok (nI, cty) := by
  obtain ⟨cvC, capsC, s, found, arity, shows, binds, inst, sortEnd, noMember, same, rfl⟩ := h
  exact nestInstType_literal ctx ops env hi key found arity shows binds inst sortEnd noMember same

/-- **A family at a key, typed literally.** -/
def FamilyKeyLit (ctx : NestCtx) (env : Env) (d : Nat) (c : Name) (us : List Level)
    (ds : List Expr) : Prop :=
  ∃ (cv : ConstantVal) (caps : IndCaps), ctx.find? c = some (.indInfo cv caps) ∧
    us.length = cv.levelParams.length ∧ formerDefHeaded cv = false ∧
    SpineTyped env d (cv.type.instantiateLevelParams cv.levelParams us) ds

theorem FamilyKeyLit.run {ctx : NestCtx} {env : Env} {d : Nat} {c : Name} {us : List Level}
    {ds : List Expr} (h : FamilyKeyLit ctx env d c us ds) (mode : CheckMode) :
    familyKeyCheck (pureOps mode) env ctx.find? d c us ds = .ok () := by
  obtain ⟨cv, caps, found, arity, shows, typed⟩ := h
  exact familyKeyCheck_literal mode found arity shows typed

theorem ensureSort_sort (mode : CheckMode) (env : Env) (d : Nat) (u : Level) :
    (pureOps mode).ensureSort env d (.sort u) = .ok u := by
  show ensureSortCore mode false env d (.sort u) = .ok u
  rw [ensureSortCore_eq, whnf_sort]
  rfl

/-! ## The literal walk -/

/-- **The literal positivity walk**: `PosDR` with every run premise a literal certificate. -/
inductive LiteralWalk (env : Env) (ctx : NestCtx) : Nat → PosJR → Prop where
  | const {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr}
      (hlit : WalkWhnf env e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      LiteralWalk env ctx (n + 1) (.field act prog dep kb e .ordinary e)
  | pi {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {a b : Expr}
      {k : NestFieldKind} {nb : Expr}
      (hocc : (Expr.forallE a b).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hm : m < n)
      (hb : LiteralWalk env ctx m
        (.field act prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) k nb)) :
      LiteralWalk env ctx n (.field act prog dep kb (.forallE a b) k (.forallE a (nb.abstract1 dep)))
  | hole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr} {i : Nat}
      {ty : Expr}
      (hlit : WalkWhnf env e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .fvar i ty) (hlo : ctx.nP ≤ i) (hhi : i < ctx.hiAt 0)
      (hlen : e.getAppArgs.length = ctx.nIdxs.getD (i - ctx.nP) 0)
      (hfree : ∀ x ∈ e.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      LiteralWalk env ctx (n + 1)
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
      LiteralWalk env ctx (n + 1) (.field act prog dep kb e .inProgress e)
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
      (hfr : LiteralWalk env ctx m
        (.frame act (nestWalkStack ctx prog (e.getAppArgs.take nPc)) us (e.getAppArgs.take nPc)
          grp)) :
      LiteralWalk env ctx n (.field act prog dep kb e (.nested (kb != 0)) e)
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
      (hwalk : LiteralWalk env ctx m
        (.ctors (grpKeys us ds grp ++ act)
          ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
          (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
          (grpHoles (ctx.hiAt prog.length) grp) ctors)) :
      LiteralWalk env ctx n (.frame act prog us ds grp)
  | ctorsNil {n : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat} {us : List Level}
      {ds : List Expr} {names : List Name} {holes : List Expr} :
      LiteralWalk env ctx n (.ctors act prog hi us ds names holes [])
  | ctorsCons {n m₁ m₂ : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat}
      {us : List Level} {ds : List Expr} {names : List Name} {holes : List Expr} {cv : ConstantVal}
      {nF : Nat} {cs : List (ConstantVal × Nat)} {crest : Expr} {sv : Level}
      {ks : List NestFieldKind} {nds : List Expr} {cur : Expr}
      (hnd : Name.nodup cv.levelParams = true)
      (hcrest : nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us)
        = some crest)
      (hinfer : LiteralInfer env hi crest (.sort sv))
      (hm₁ : m₁ ≤ n)
      (htele : LiteralWalk env ctx m₁ (.tele act prog hi nF 0 crest ks nds cur))
      (hu4 : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
        structUsedLater (closeTelescope nds hi cur) 0 i) = false)
      (hres : nestResHead cur = true)
      (hidx : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true)
      (hm₂ : m₂ ≤ n)
      (hrest : LiteralWalk env ctx m₂ (.ctors act prog hi us ds names holes cs)) :
      LiteralWalk env ctx n (.ctors act prog hi us ds names holes ((cv, nF) :: cs))
  | teleNil {n : Nat} {act : List NestKey} {prog : List NestHole} {base j : Nat} {cur : Expr} :
      LiteralWalk env ctx n (.tele act prog base 0 j cur [] [] cur)
  | teleCons {n m₁ m₃ : Nat} {act : List NestKey} {prog : List NestHole} {base nF j : Nat}
      {a b : Expr} {k : NestFieldKind} {nd : Expr} {ks : List NestFieldKind}
      {nds : List Expr} {res : Expr}
      (hm₁ : m₁ ≤ n)
      (ha : LiteralWalk env ctx m₁ (.field act prog (base + j) 0 a k nd))
      (hm₃ : m₃ ≤ n)
      (hb : LiteralWalk env ctx m₃
        (.tele act prog base nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) ks nds res)) :
      LiteralWalk env ctx n
        (.tele act prog base (nF + 1) j (.forallE a b) (k :: ks) (nd :: nds) res)

/-! ## The bridge to the run-complete derivation -/

/-- **A literal derivation is a run-complete derivation at the pure operations.** -/
theorem LiteralWalk.toPosDR {env : Env} {ctx : NestCtx} {n : Nat} {J : PosJR}
    (h : LiteralWalk env ctx n J) : PosDR (pureOps .verified) env ctx n J := by
  induction h with
  | const hlit hocc =>
    simpa using PosDR.const (w := _) (hlit.run .verified _) hocc
  | pi hocc ha hm hb ihb =>
    exact PosDR.pi (WalkWhnf.run (Or.inl (.forallE _ _)) .verified _) hocc ha hm ihb
  | hole hlit hocc hfn hlo hhi hlen hfree =>
    exact PosDR.hole (hlit.run .verified _) hocc hfn hlo hhi hlen hfree
  | frameHole hlit hocc hfn hlo hhi hk hfree har =>
    exact PosDR.frameHole (hlit.run .verified _) hocc hfn hlo hhi hk hfree har
  | cont hlit hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm hfr ihfr =>
    exact PosDR.cont (WalkWhnf.run (Or.inl hlit) .verified _) hocc hfn hnm hC hlen hquot hidx hds
      hdsw hsc (hnI.run _ env) hact hhead hm ihfr
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm hwalk ihwalk =>
    exact PosDR.frame hne hhd hhdC hnd
      (fun p hp => by
        obtain ⟨nI, hI⟩ := hinst p hp
        exact ⟨nI, hI.run _ env⟩)
      hblk hgrp hctors (fun p hp => (hkty p hp).run .verified) hm ihwalk
  | ctorsNil => exact PosDR.ctorsNil
  | ctorsCons hnd hcrest hinfer hm₁ htele hu4 hres hidx hm₂ hrest ihtele ihrest =>
    exact PosDR.ctorsCons hnd hcrest (hinfer.run .verified false)
      (ensureSort_sort .verified env _ _) hm₁ ihtele hu4 hres hidx hm₂ ihrest
  | teleNil => exact PosDR.teleNil
  | teleCons hm₁ ha hm₃ hb ihha ihhb => exact PosDR.teleCons hm₁ ihha hm₃ ihhb

/-- **The nested positivity check succeeds on a root literal walk.** A literal derivation of each
member's constructor list at the root key, within the constructors' fuel (`whnfWalkFuel`), and
the uniform-occurrence check at every constructor make `nestedBlockPositivity` succeed at the
pure operations. -/
theorem nestedBlockPositivity_of_literalWalk {env : Env} {ctx : NestCtx} {holes : List Expr}
    (hh : nestHoles ctx = some holes) {ctorss : List (List (ConstantVal × Nat))}
    (hunif : ∀ cs ∈ ctorss, ∀ ctor ∈ cs, nestUniformOk ctx ctor.1 = true)
    (hall : ∀ cs ∈ ctorss, ∃ n, (∀ x ∈ cs, ∀ crest,
        nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
          (x.1.type.instantiateLevelParams x.1.levelParams (ctx.lps.map .param)) = some crest →
        n ≤ whnfWalkFuel crest) ∧
      LiteralWalk env ctx n (.ctors [] [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names
        holes cs)) :
    ∃ r, nestedBlockPositivity (pureOps .verified) env ctx ctorss = .ok r :=
  nestedBlockPositivity_complete hh hunif (fun cs hcs => by
    obtain ⟨n, hn, hw⟩ := hall cs hcs
    exact ⟨n, hn, hw.toPosDR⟩)

end VLean.Families.NestedLiteralWalk
