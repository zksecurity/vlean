/-
Earlier literal forms of the public nested certificate's premises: literal typing (`Typing`, `Infer`,
`SpineInfer`), the literal positivity walk (`Walk`, `RootCert`, `SeedCert` and their field checks), the
generator input without walked data (`pubGen`) and the literal row predicate (`RowOK`), and the rule view (`ruleView`). The trusted rule
uses `InferAt`, `WalkAt`, `RootCertAt`, `SeedCertAt`, `pubGenWithData` and `RowSelectAt` instead. These
definitions are used only by proofs, so they live here rather than in Spec.
-/
import Spec.Rules.Families.NestedPublicGenerator
import Spec.Rules.Families.NestedLiteral
import Spec.Rules.Families.NestedPublicLayout

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

inductive Typing (source : Environment) : Nat → Expr → Expr → Prop where
  | sort (d : Nat) (u : Level) : Typing source d (.sort u) (.sort (.succ u))
  | fvar (d i : Nat) (ty : Expr) (scope : i < d) : Typing source d (.fvar i ty) ty
  | const (d c arity provider : Nat) (us : List Level) (template out : Expr)
      (stored : source.constType c arity template provider)
      (levels : us.length = arity) (subst : LInst template us out) :
      Typing source d (.const c us) out
  | app (d : Nat) (f a dom body result : Expr)
      (fn : Typing source d f (.pi dom body)) (arg : Typing source d a dom)
      (subst : Inst body [a] 0 result) : Typing source d (.app f a) result
  | pi (d : Nat) (dom body opened : Expr) (u v : Level)
      (domain : Typing source d dom (.sort u))
      (subst : Inst body [.fvar d dom] 0 opened)
      (range : Typing source (d+1) opened (.sort v)) :
      Typing source d (.pi dom body) (.sort (.imax u v))
  | lam (d : Nat) (dom body opened ty closed : Expr) (u : Level)
      (domain : Typing source d dom (.sort u))
      (subst : Inst body [.fvar d dom] 0 opened)
      (range : Typing source (d+1) opened ty)
      (abstract : Abs ty [.fvar d dom] d 0 closed) (scope : closed.fvb ≤ d) :
      Typing source d (.lam dom body) (.pi dom closed)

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

def FamilyKeyLit (ctx : ConLeche.NestCtx) (env : ConLeche.Env) (d : Nat) (c : ConLeche.Name)
    (us : List ConLeche.Level) (ds : List ConLeche.Expr) : Prop :=
  ∃ (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps), ctx.find? c = some (.indInfo cv caps) ∧
    us.length = cv.levelParams.length ∧ ConLeche.formerDefHeaded cv = false ∧
    SpineInfer env d (cv.type.instantiateLevelParams cv.levelParams us) ds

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

/-- A class's constructor: its literal specialization, and the field kinds read at the
constructor's unique minor premise. -/
def pubCtor (p : ConLeche.BlockShape) (rd : ConLeche.ClassRead) (M : ConLeche.TargetMajor) (c : Nat)
    (ctor : ConLeche.ConstantVal × Nat) : Option ConLeche.ClassCtor := do
  let tyD ← ConLeche.instPisWith M.ds (ConLeche.targetCtorAt M ctor.1)
  let (_, ihs) ← (ConLeche.classMinorSlot (m := Except ConLeche.CheckError) rd c ctor.1.name).toOption
  let (fvs, _) ← ConLeche.openPisAtFvars ctor.2 tyD (p.nP + p.k)
  let kinds ← (ConLeche.classFieldsOf (m := Except ConLeche.CheckError) p ctor.1.name ihs 0 fvs).toOption
  pure ⟨ctor.1, ctor.2, kinds, tyD, tyD⟩

def pubCtors (p : ConLeche.BlockShape) (rd : ConLeche.ClassRead) (Ms : List ConLeche.TargetMajor) :
    Option (List (List ConLeche.ClassCtor)) :=
  (List.range Ms.length).mapM fun c =>
    (Ms.getD c default).ctors.mapM (pubCtor p rd (Ms.getD c default) c)

/-- **The generator input**, a function of the encoded block, its canonical parameters, the
outside view and the class reading. -/
def pubGen (fe : ConLeche.FEnv) (p : ConLeche.BlockShape) (params : List ConLeche.Expr)
    (rd : ConLeche.ClassRead) : Option ConLeche.ClassGen := do
  let Ms ← pubMajors fe p params rd
  let ctors ← pubCtors p rd Ms
  let formerTys ← Ms.mapM (pubFormerTy fe p)
  let g0 : ConLeche.ClassGen := ⟨p.nP, params, Ms, formerTys, rd.slots, ctors,
    ConLeche.structElimLevel p.elim p.large, []⟩
  let pre ← g0.prefixBinders
  pure { g0 with pre := pre }

/-- An outside class's parameters are literally typed against its family, at `env`. -/
def PinsLiteral (fe : ConLeche.FEnv) (env : ConLeche.Env) (d : Nat) (M : ConLeche.TargetMajor) : Prop :=
  M.member = none →
    (∀ a ∈ M.ds, ∃ ty, Infer env d a ty) ∧
    ∃ cv caps, fe.find? M.ind = some (.indInfo cv caps) ∧
      M.lvls.length = cv.levelParams.length ∧ ConLeche.formerDefHeaded cv = false ∧
      SpineInfer env d (cv.type.instantiateLevelParams cv.levelParams M.lvls) M.ds

/-- A recorded row `e` is a public row of class `c`'s generated constructor `x`. -/
structure RowP (p : ConLeche.BlockShape) (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) (c : Nat)
    (x : ConLeche.ClassCtor) (e : ConLeche.NestCtorNf) : Prop where
  ctor : e.ctor = x.cv.name
  tele : teleRelB (specsOf g x) x.tyD.eraseFVarTys e.ty.eraseFVarTys = true
  kinds : ∀ s ihs, ConLeche.classMinorSlot (m := ConLeche.CheckM) rd c x.cv.name = .ok (s, ihs) →
    ∃ fvs r, ConLeche.openPisAtFvars x.nF e.ty (p.nP + p.k) = some (fvs, r) ∧
      ConLeche.classFieldsOf (m := ConLeche.CheckM) p x.cv.name ihs 0 fvs = .ok x.kinds
  leaf : ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
    ∃ bs l us, canonLeaf (p.nP + p.k) x.nF e.ty i tele = some (bs, l) ∧
      l.getAppFn = .const (g.cls.getD t default).ind us ∧
      (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
        (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 = true

/-- **The row predicate.** -/
def RowOK (env : ConLeche.Env) (p : ConLeche.BlockShape) (g : ConLeche.ClassGen)
    (rd : ConLeche.ClassRead) (Ms : List ConLeche.TargetMajor) (e : ConLeche.NestCtorNf) : Prop :=
  (∀ M ∈ Ms, M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatch env p (p.formers.map (·.type)) M e.lvls e.ds) ∧
  ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ g.ctors.getD c [] → e.ctor = x.cv.name →
    RowP p g rd c x e ∧ RowMatch env p (p.formers.map (·.type)) g x e

def ruleView {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) : ConLeche.Env :=
  extendView (ctorView src p) (recursorFormals p.original) (p.recursors.map (·.constant))

end VLean.Core.Families.Nested.PublicCheck
