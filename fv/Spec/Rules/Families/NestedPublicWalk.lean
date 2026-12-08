/-
Planned public nested admission: literal typing and the positivity walk.
Rust has not implemented this replacement.

Every term here is a con-leche term obtained by `encode`, so a constant is
named by its slot index. Every environment is a finite view rebuilt from
public data (`Sources.environment` plus encoded block entries). It is never
the environment of a checker run. Weak-head normality is never assumed: a
walked field reads as `encode` of a raw term that is `Inert` at the stage.

`Infer` is literal inference: exact argument domains, plain level
instantiation and substitution, with no conversion. `Walk` is con-leche's
positivity derivation (`PosJR`) with every checker call replaced by `Infer`,
`Inert`, or a finite lookup in the view. Its fuel index is bounded by
con-leche's `whnfWalkFuel` in `RootCert` and `SeedCert`.
-/
import Spec.Rules.Families.NestedSources
import ConLeche.Complete.PosDerivComplete

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-! ## Finite views -/

/-- A block constant as a typed entry of a view. Only its type is read. -/
def typedEntry (ps : List ConLeche.Name) (c : Constant) : ConLeche.ConstantInfo :=
  .thmInfo ⟨indexNames.constant c.index, ps, encode ps c.type⟩

def extendView (view : ConLeche.Env) (ps : List ConLeche.Name) (cs : List Constant) : ConLeche.Env :=
  ⟨view.consts ++ cs.map (typedEntry ps), view.tables⟩

/-! ## Literal inference -/

inductive Infer (env : ConLeche.Env) : Nat → ConLeche.Expr → ConLeche.Expr → Prop where
  | sort (d : Nat) (u : ConLeche.Level) : Infer env d (.sort u) (.sort (.succ u))
  | fvar (d i : Nat) (ty : ConLeche.Expr) (scope : i < d) : Infer env d (.fvar i ty) ty
  | const (d : Nat) (n : ConLeche.Name) (us : List ConLeche.Level) (ci : ConLeche.ConstantInfo)
      (stored : env.find? n = some ci) (arity : us.length = ci.toConstantVal.levelParams.length) :
      Infer env d (.const n us)
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  | app (d : Nat) (f a dom body : ConLeche.Expr)
      (fn : Infer env d f (.forallE dom body)) (arg : Infer env d a dom) :
      Infer env d (.app f a) (body.instantiate1 a)
  | pi (d : Nat) (dom body : ConLeche.Expr) (u v : ConLeche.Level)
      (domain : Infer env d dom (.sort u))
      (range : Infer env (d+1) (body.instantiate1 (.fvar d dom)) (.sort v)) :
      Infer env d (.forallE dom body) (.sort (.imax u v))
  | lam (d : Nat) (dom body ty : ConLeche.Expr) (u : ConLeche.Level)
      (domain : Infer env d dom (.sort u))
      (range : Infer env (d+1) (body.instantiate1 (.fvar d dom)) ty) :
      Infer env d (.lam dom body) (.forallE dom (ty.abstract1 d))

/-- Arguments typed literally against a telescope, instantiated along the spine. -/
inductive SpineInfer (env : ConLeche.Env) (d : Nat) : ConLeche.Expr → List ConLeche.Expr → Prop where
  | nil (t : ConLeche.Expr) : SpineInfer env d t []
  | cons (ty body a : ConLeche.Expr) (as : List ConLeche.Expr) (arg : Infer env d a ty)
      (rest : SpineInfer env d (body.instantiate1 a) as) :
      SpineInfer env d (.forallE ty body) (a :: as)

/-- An encoded term whose raw form is inert at the stage. -/
def RawInert (stage : Context) (ps : List ConLeche.Name) (e : ConLeche.Expr) : Prop :=
  ∃ r, encode ps r = e ∧ Inert stage r

/-! ## Container readings (con-leche's `nestInstType` and `familyKeyCheck`, literally) -/

def InstLit (ctx : ConLeche.NestCtx) (hi : Nat) (key : ConLeche.NestKey) (nI : Nat)
    (cty : ConLeche.Expr) : Prop :=
  ∃ (cvC : ConLeche.ConstantVal) (capsC : ConLeche.IndCaps) (s : ConLeche.Level),
    ctx.find? key.cname = some (.indInfo cvC capsC) ∧ key.lvls.length = cvC.levelParams.length ∧
    ConLeche.formerDefHeaded cvC = false ∧ (cvC.type.stripPis key.ds.length).isSome = true ∧
    ConLeche.instPisWith key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) = some cty ∧
    cty.piBinders.2 = .sort s ∧
    (cty.piBinders.1.any fun b => b.nestOcc ctx.names ctx.nP hi) = false ∧
    ConLeche.Level.isEquiv s ctx.sort = some true ∧ nI = cty.piBinders.1.length

def FamilyKeyLit (ctx : ConLeche.NestCtx) (env : ConLeche.Env) (d : Nat) (c : ConLeche.Name)
    (us : List ConLeche.Level) (ds : List ConLeche.Expr) : Prop :=
  ∃ (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps), ctx.find? c = some (.indInfo cv caps) ∧
    us.length = cv.levelParams.length ∧ ConLeche.formerDefHeaded cv = false ∧
    SpineInfer env d (cv.type.instantiateLevelParams cv.levelParams us) ds

/-! ## The walk -/

open ConLeche (NestKey NestHole NestFieldKind NestCtorNf PosJR) in
/-- con-leche's positivity derivation at fuel `n`, recording only rows with `P`. `inert`
certifies each leaf's weak-head normal form, `env` types the constructors. -/
inductive Walk (inert : ConLeche.Expr → Prop) (P : NestCtorNf → Prop) (env : ConLeche.Env)
    (ctx : ConLeche.NestCtx) : Nat → PosJR → Prop where
  | const {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : ConLeche.Expr}
      (hlit : inert e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      Walk inert P env ctx (n + 1) (.field act prog dep kb e .ordinary e)
  | pi {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {a b : ConLeche.Expr}
      {k : NestFieldKind} {nb : ConLeche.Expr}
      (hocc : (ConLeche.Expr.forallE a b).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hm : m < n)
      (hb : Walk inert P env ctx m
        (.field act prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) k nb)) :
      Walk inert P env ctx n (.field act prog dep kb (.forallE a b) k (.forallE a (nb.abstract1 dep)))
  | hole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : ConLeche.Expr}
      {i : Nat} {ty : ConLeche.Expr}
      (hlit : inert e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .fvar i ty) (hlo : ctx.nP ≤ i) (hhi : i < ctx.hiAt 0)
      (hlen : e.getAppArgs.length = ctx.nIdxs.getD (i - ctx.nP) 0)
      (hfree : ∀ x ∈ e.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      Walk inert P env ctx (n + 1)
        (.field act prog dep kb e
          (if kb = 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP)) e)
  | frameHole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : ConLeche.Expr}
      {i : Nat} {ty : ConLeche.Expr} {h : NestHole}
      (hlit : inert e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .fvar i ty) (hlo : ctx.hiAt 0 ≤ i) (hhi : i < ctx.hiAt prog.length)
      (hk : prog.reverse[i - ctx.hiAt 0]? = some h)
      (hfree : ∀ x ∈ e.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (har : e.getAppArgs.length = h.nIdx) :
      Walk inert P env ctx (n + 1) (.field act prog dep kb e .inProgress e)
  | cont {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : ConLeche.Expr}
      {c : ConLeche.Name} {us : List ConLeche.Level} {L : List (ConLeche.ConstantVal × Nat)}
      {nPc nI : Nat} {cty : ConLeche.Expr} {grp : List (ConLeche.Name × ConLeche.Expr)}
      (hlit : inert e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .const c us) (hnm : ctx.names.contains c = false)
      (hC : ConLeche.nestContainer ctx c = some (nPc, L)) (hlen : e.getAppArgs.length = nPc + nI)
      (hquot : c ≠ ConLeche.quotName)
      (hidx : ∀ x ∈ e.getAppArgs.drop nPc,
        x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hds : ∀ x ∈ e.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length)
      (hdsw : ∀ x ∈ e.getAppArgs.take nPc, ConLeche.Expr.WScoped (ctx.hiAt prog.length) x)
      (hsc : ConLeche.ProgScoped ctx prog)
      (hnI : InstLit ctx (ctx.hiAt prog.length) ⟨c, us, e.getAppArgs.take nPc⟩ nI cty)
      (hact : ⟨c, us, e.getAppArgs.take nPc⟩ ∉ act)
      (hhead : (grp.headD default).1 = c)
      (hm : m < n)
      (hfr : Walk inert P env ctx m
        (.frame act (ConLeche.nestWalkStack ctx prog (e.getAppArgs.take nPc)) us
          (e.getAppArgs.take nPc) grp)) :
      Walk inert P env ctx n (.field act prog dep kb e (.nested (kb != 0)) e)
  | frame {n m : Nat} {act : List NestKey} {prog : List NestHole} {us : List ConLeche.Level}
      {ds : List ConLeche.Expr} {grp : List (ConLeche.Name × ConLeche.Expr)}
      {ctors : List (ConLeche.ConstantVal × Nat)}
      (hne : grp ≠ [])
      (hhd : ctx.names.contains (grp.headD default).1 = false ∧
        (grp.headD default).1 ≠ ConLeche.quotName)
      (hhdC : ∃ L, ConLeche.nestContainer ctx (grp.headD default).1 = some (ds.length, L))
      (hnd : (grp.map (·.1)).Nodup)
      (hinst : ∀ p ∈ grp, ∃ nI, InstLit ctx (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ nI p.2)
      (hblk : ∀ p ∈ grp.tail, (ConLeche.nestBlockOf ctx (grp.headD default).1).contains p.1 = true)
      (hgrp : grp.map (·.1) = (grp.headD default).1 :: ConLeche.nestFrameMates ctx (grp.headD default).1)
      (hctors : ConLeche.groupCtors ctx ds.length (grp.map (·.1)) = some ctors)
      (hkty : ∀ p ∈ grp, FamilyKeyLit ctx env (ctx.hiAt prog.length) p.1 us ds)
      (hm : m ≤ n)
      (hwalk : Walk inert P env ctx m
        (.ctors (ConLeche.grpKeys us ds grp ++ act)
          ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
          (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
          (ConLeche.grpHoles (ctx.hiAt prog.length) grp) ctors)) :
      Walk inert P env ctx n (.frame act prog us ds grp)
  | ctorsNil {n : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat}
      {us : List ConLeche.Level} {ds : List ConLeche.Expr} {names : List ConLeche.Name}
      {holes : List ConLeche.Expr} :
      Walk inert P env ctx n (.ctors act prog hi us ds names holes [])
  | ctorsCons {n m₁ m₂ : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat}
      {us : List ConLeche.Level} {ds : List ConLeche.Expr} {names : List ConLeche.Name}
      {holes : List ConLeche.Expr} {cv : ConLeche.ConstantVal} {nF : Nat}
      {cs : List (ConLeche.ConstantVal × Nat)} {crest : ConLeche.Expr} {sv : ConLeche.Level}
      {ks : List NestFieldKind} {nds : List ConLeche.Expr} {cur : ConLeche.Expr}
      (hnd : ConLeche.Name.nodup cv.levelParams = true)
      (hcrest : ConLeche.nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us)
        = some crest)
      (hinfer : Infer env hi crest (.sort sv))
      (hrow : P (ConLeche.nestCtorNf ctx prog hi us ds cv nds cur))
      (hm₁ : m₁ ≤ n)
      (htele : Walk inert P env ctx m₁ (.tele act prog hi nF 0 crest ks nds cur))
      (hu4 : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
        ConLeche.structUsedLater (ConLeche.closeTelescope nds hi cur) 0 i) = false)
      (hres : ConLeche.nestResHead cur = true)
      (hidx : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true)
      (hm₂ : m₂ ≤ n)
      (hrest : Walk inert P env ctx m₂ (.ctors act prog hi us ds names holes cs)) :
      Walk inert P env ctx n (.ctors act prog hi us ds names holes ((cv, nF) :: cs))
  | teleNil {n : Nat} {act : List NestKey} {prog : List NestHole} {base j : Nat} {cur : ConLeche.Expr} :
      Walk inert P env ctx n (.tele act prog base 0 j cur [] [] cur)
  | teleCons {n m₁ m₃ : Nat} {act : List NestKey} {prog : List NestHole} {base nF j : Nat}
      {a b : ConLeche.Expr} {k : NestFieldKind} {nd : ConLeche.Expr} {ks : List NestFieldKind}
      {nds : List ConLeche.Expr} {res : ConLeche.Expr}
      (hm₁ : m₁ ≤ n)
      (ha : Walk inert P env ctx m₁ (.field act prog (base + j) 0 a k nd))
      (hm₃ : m₃ ≤ n)
      (hb : Walk inert P env ctx m₃
        (.tele act prog base nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) ks nds res)) :
      Walk inert P env ctx n
        (.tele act prog base (nF + 1) j (.forallE a b) (k :: ks) (nd :: nds) res)

/-! ## Field sorts, the root frame and the seeds -/

def FieldSortOk (isProp large : Bool) (s : ConLeche.Level) (idxArgs : List ConLeche.Expr)
    (fv : ConLeche.Expr) (u : ConLeche.Level) : Prop :=
  (isProp = false → ConLeche.Level.leq u s = some true) ∧
  (isProp = true → large = true → (ConLeche.Level.isEquiv u .zero == some true || idxArgs.contains fv) = true)

def FieldsLiteral (env : ConLeche.Env) (isProp large : Bool) (s : ConLeche.Level) (nP : Nat)
    (fvs idxArgs : List ConLeche.Expr) : Prop :=
  ∀ k fv, fvs[k]? = some fv → ∃ u, Infer env (nP + k) fv.fvarTypeD (.sort u) ∧
    FieldSortOk isProp large s idxArgs fv u

def AbsCtorLiteral (env : ConLeche.Env) (ctx : ConLeche.NestCtx) (c : ConLeche.ConstantVal × Nat)
    (nf : ConLeche.Expr) : Prop :=
  nf.allLevelParamsDefined ctx.lps = true ∧ ∃ xs rest,
    ConLeche.openPisAtFvars c.2 nf (ctx.hiAt 0) = some (xs, rest) ∧
    FieldsLiteral env (ConLeche.Level.isEquiv ctx.sort .zero == some true) false ctx.sort (ctx.hiAt 0) xs []

def RootTele (inert : ConLeche.Expr → Prop) (P : ConLeche.NestCtorNf → Prop) (env : ConLeche.Env)
    (ctx : ConLeche.NestCtx) (holes : List ConLeche.Expr) (ctor : ConLeche.ConstantVal × Nat) : Prop :=
  ∃ crest m ks nds cur,
    ConLeche.nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams (ctx.lps.map .param)) = some crest ∧
    Walk inert P env ctx m (.tele [] [] (ctx.hiAt 0) ctor.2 0 crest ks nds cur) ∧
    AbsCtorLiteral env ctx ctor (ConLeche.closeTelescope nds (ctx.hiAt 0) cur)

/-- The root frame over the members' constructors, each walk within con-leche's fuel. -/
structure RootCert (inert : ConLeche.Expr → Prop) (P : ConLeche.NestCtorNf → Prop)
    (env : ConLeche.Env) (p : ConLeche.BlockShape) (ctx : ConLeche.NestCtx)
    (params holes : List ConLeche.Expr) : Prop where
  head : ∃ cv body, p.formers.head? = some cv ∧
    ConLeche.openPisAtFvars p.nP cv.type 0 = some (params, body)
  holesRead : ConLeche.nestHoles ctx = some holes
  uniform : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, ConLeche.nestUniformOk ctx ctor.1 = true
  walk : ∀ cs ∈ p.memberCtors, ∃ n,
    (∀ x ∈ cs, ∀ crest,
      ConLeche.nestCrest p.memberNames (p.lps.map .param) params holes
        (x.1.type.instantiateLevelParams x.1.levelParams (p.lps.map .param)) = some crest →
      n ≤ ConLeche.whnfWalkFuel crest) ∧
    Walk inert P env ctx n
      (.ctors [] [] (ctx.hiAt 0) (p.lps.map .param) params p.memberNames holes cs)
  fields : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, RootTele inert P env ctx holes ctor

/-- One outside class walked from its seed, within con-leche's fuel. -/
def SeedCert (inert : ConLeche.Expr → Prop) (P : ConLeche.NestCtorNf → Prop) (env : ConLeche.Env)
    (ctx : ConLeche.NestCtx) (s : ConLeche.NestKey × Nat) : Prop :=
  ∃ (nI : Nat) (cty : ConLeche.Expr) (n : Nat) (grp : List (ConLeche.Name × ConLeche.Expr)),
    InstLit ctx (ctx.hiAt 0) s.1 nI cty ∧ s.1.ds.length = s.2 ∧
    Walk inert P env ctx n (.frame [] [] s.1.lvls s.1.ds grp) ∧
    (grp.headD default).1 = s.1.cname ∧
    n ≤ s.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack

end VLean.Core.Families.Nested.PublicCheck
