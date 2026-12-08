/-
The positive positivity walk of the planned public nested rule, over the final inference and
normalization.

`WalkAt` is con-leche's positivity derivation (`PosJR`) with every checker call replaced by a positive
finite judgment over an explicit stage and view, as in `NestedPublicWalk.Walk` except for the three
leaves of a field and the frame's family key:

* a field that is not a recursive occurrence (`const`) is normalized by `NormalAt`, which may unfold
  stored definitions along a bounded chain ending in a rigid term; the field is recorded as its normal
  form `w` when it mentions a block member and unchanged otherwise;
* a field that is a `∀`, a recursive or in-progress occurrence, or a container (`pi`, `hole`,
  `frameHole`, `cont`) is normalized by `HeadNormalAt` only (head beta and let reduction to an inert
  stage term): a definition is never unfolded where recursion must be read. A container field must
  have a literal container head, except that a root constructor's field (`act = []`: every frame,
  seed or copied, walks its constructors under its nonempty key list) may be the identity `let`
  whose value is the literal container, as the kernel's closed-value discovery reads it;
* a constructor's remainder is typed by `InferAt`; a frame's family key (`KeyAt`) is the stored family
  at its declared level count, with the spine typed by `SpineAt` and compared up to `CompareAt`;
* the container reading `InstLit` is the existing literal one.

`FieldsAt`, `AbsCtorAt`, `RootTeleAt`, `RootCertAt` and `SeedCertAt` are the root and the seeds of
`NestedPublicWalk`, with `InferAt` for `Infer` and `WalkAt` for `Walk`. The fuel of each walk is
bounded by con-leche's `whnfWalkFuel`, exactly as the checker's, not by the unfolding limit. Nothing
here runs a checker, and no definition of `NestedPublicWalk` or `NestedPublicCertificate` is changed.
-/
import Spec.Rules.Families.NestedPublicInference

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-- **A family at a key**: a stored family at its declared level count, not definition-headed, whose
instantiated type's telescope types the key's arguments. -/
def KeyAt (source : Environment) (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env)
    (ctx : ConLeche.NestCtx) (d : Nat) (c : ConLeche.Name) (us : List ConLeche.Level)
    (ds : List ConLeche.Expr) : Prop :=
  ∃ (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps), ctx.find? c = some (.indInfo cv caps) ∧
    us.length = cv.levelParams.length ∧ ConLeche.formerDefHeaded cv = false ∧
    SpineAt source stage ps view d (cv.type.instantiateLevelParams cv.levelParams us) ds

open ConLeche (NestKey NestHole NestFieldKind NestCtorNf PosJR) in
/-- con-leche's positivity derivation at fuel `n`, recording only rows with `P`, over the positive
inference and normalization. -/
inductive WalkAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (P : NestCtorNf → Prop) (ctx : ConLeche.NestCtx) : Nat → PosJR → Prop where
  | const {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
      {e w : ConLeche.Expr}
      (hw : NormalAt stage ps view e w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      WalkAt source stage ps view P ctx (n + 1)
        (.field act prog dep kb e .ordinary
          (if e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) then w else e))
  | pi {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
      {e a b : ConLeche.Expr} {k : NestFieldKind} {nb : ConLeche.Expr}
      (literal : e = .forallE a b)
      (hw : HeadNormalAt stage ps e (.forallE a b))
      (hocc : (ConLeche.Expr.forallE a b).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hm : m < n)
      (hb : WalkAt source stage ps view P ctx m
        (.field act prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) k nb)) :
      WalkAt source stage ps view P ctx n
        (.field act prog dep kb e k (.forallE a (nb.abstract1 dep)))
  | hole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
      {e w : ConLeche.Expr} {i : Nat} {ty : ConLeche.Expr}
      (hw : HeadNormalAt stage ps e w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : w.getAppFn = .fvar i ty) (hlo : ctx.nP ≤ i) (hhi : i < ctx.hiAt 0)
      (hlen : w.getAppArgs.length = ctx.nIdxs.getD (i - ctx.nP) 0)
      (hfree : ∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      WalkAt source stage ps view P ctx (n + 1)
        (.field act prog dep kb e
          (if kb = 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP)) w)
  | frameHole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
      {e w : ConLeche.Expr} {i : Nat} {ty : ConLeche.Expr} {h : NestHole}
      (hw : HeadNormalAt stage ps e w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : w.getAppFn = .fvar i ty) (hlo : ctx.hiAt 0 ≤ i) (hhi : i < ctx.hiAt prog.length)
      (hk : prog.reverse[i - ctx.hiAt 0]? = some h)
      (hfree : ∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (har : w.getAppArgs.length = h.nIdx) :
      WalkAt source stage ps view P ctx (n + 1) (.field act prog dep kb e .inProgress w)
  | cont {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
      {e w : ConLeche.Expr} {c : ConLeche.Name} {us : List ConLeche.Level}
      {L : List (ConLeche.ConstantVal × Nat)} {nPc nI : Nat} {cty : ConLeche.Expr}
      {grp : List (ConLeche.Name × ConLeche.Expr)}
      (literal : e.getAppFn = .const c us ∨
        (act = [] ∧ ∃ ty v, e = .letE ty v (.bvar 0) ∧ v.getAppFn = .const c us))
      (hw : HeadNormalAt stage ps e w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : w.getAppFn = .const c us) (hnm : ctx.names.contains c = false)
      (hC : ConLeche.nestContainer ctx c = some (nPc, L)) (hlen : w.getAppArgs.length = nPc + nI)
      (hquot : c ≠ ConLeche.quotName)
      (hidx : ∀ x ∈ w.getAppArgs.drop nPc,
        x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hds : ∀ x ∈ w.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length)
      (hdsw : ∀ x ∈ w.getAppArgs.take nPc, ConLeche.Expr.WScoped (ctx.hiAt prog.length) x)
      (hsc : ConLeche.ProgScoped ctx prog)
      (hnI : InstLit ctx (ctx.hiAt prog.length) ⟨c, us, w.getAppArgs.take nPc⟩ nI cty)
      (hact : ⟨c, us, w.getAppArgs.take nPc⟩ ∉ act)
      (hhead : (grp.headD default).1 = c)
      (hm : m < n)
      (hfr : WalkAt source stage ps view P ctx m
        (.frame act (ConLeche.nestWalkStack ctx prog (w.getAppArgs.take nPc)) us
          (w.getAppArgs.take nPc) grp)) :
      WalkAt source stage ps view P ctx n (.field act prog dep kb e (.nested (kb != 0)) w)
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
      (hgrp : grp.map (·.1) = (grp.headD default).1 ::
        ConLeche.nestFrameMates ctx (grp.headD default).1)
      (hctors : ConLeche.groupCtors ctx ds.length (grp.map (·.1)) = some ctors)
      (hkty : ∀ p ∈ grp, KeyAt source stage ps view ctx (ctx.hiAt prog.length) p.1 us ds)
      (hm : m ≤ n)
      (hwalk : WalkAt source stage ps view P ctx m
        (.ctors (ConLeche.grpKeys us ds grp ++ act)
          ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
          (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
          (ConLeche.grpHoles (ctx.hiAt prog.length) grp) ctors)) :
      WalkAt source stage ps view P ctx n (.frame act prog us ds grp)
  | ctorsNil {n : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat}
      {us : List ConLeche.Level} {ds : List ConLeche.Expr} {names : List ConLeche.Name}
      {holes : List ConLeche.Expr} :
      WalkAt source stage ps view P ctx n (.ctors act prog hi us ds names holes [])
  | ctorsCons {n m₁ m₂ : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat}
      {us : List ConLeche.Level} {ds : List ConLeche.Expr} {names : List ConLeche.Name}
      {holes : List ConLeche.Expr} {cv : ConLeche.ConstantVal} {nF : Nat}
      {cs : List (ConLeche.ConstantVal × Nat)} {crest : ConLeche.Expr} {sv : ConLeche.Level}
      {ks : List NestFieldKind} {nds : List ConLeche.Expr} {cur : ConLeche.Expr}
      (hnd : ConLeche.Name.nodup cv.levelParams = true)
      (hcrest : ConLeche.nestCrest names us ds holes
        (cv.type.instantiateLevelParams cv.levelParams us) = some crest)
      (hty : InferAt source stage ps view hi crest (.sort sv))
      (hrow : P (ConLeche.nestCtorNf ctx prog hi us ds cv nds cur))
      (hm₁ : m₁ ≤ n)
      (htele : WalkAt source stage ps view P ctx m₁ (.tele act prog hi nF 0 crest ks nds cur))
      (hu4 : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
        ConLeche.structUsedLater (ConLeche.closeTelescope nds hi cur) 0 i) = false)
      (hres : ConLeche.nestResHead cur = true)
      (hidx : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true)
      (hm₂ : m₂ ≤ n)
      (hrest : WalkAt source stage ps view P ctx m₂ (.ctors act prog hi us ds names holes cs)) :
      WalkAt source stage ps view P ctx n (.ctors act prog hi us ds names holes ((cv, nF) :: cs))
  | teleNil {n : Nat} {act : List NestKey} {prog : List NestHole} {base j : Nat}
      {cur : ConLeche.Expr} :
      WalkAt source stage ps view P ctx n (.tele act prog base 0 j cur [] [] cur)
  | teleCons {n m₁ m₃ : Nat} {act : List NestKey} {prog : List NestHole} {base nF j : Nat}
      {a b : ConLeche.Expr} {k : NestFieldKind} {nd : ConLeche.Expr} {ks : List NestFieldKind}
      {nds : List ConLeche.Expr} {res : ConLeche.Expr}
      (hm₁ : m₁ ≤ n)
      (ha : WalkAt source stage ps view P ctx m₁ (.field act prog (base + j) 0 a k nd))
      (hm₃ : m₃ ≤ n)
      (hb : WalkAt source stage ps view P ctx m₃
        (.tele act prog base nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) ks nds res)) :
      WalkAt source stage ps view P ctx n
        (.tele act prog base (nF + 1) j (.forallE a b) (k :: ks) (nd :: nds) res)

/-! ## Field sorts, the root frame and the seeds -/

def FieldsAt (source : Environment) (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env)
    (isProp large : Bool) (s : ConLeche.Level) (nP : Nat) (fvs idxArgs : List ConLeche.Expr) : Prop :=
  ∀ k fv, fvs[k]? = some fv → ∃ u, InferAt source stage ps view (nP + k) fv.fvarTypeD (.sort u) ∧
    FieldSortOk isProp large s idxArgs fv u

def AbsCtorAt (source : Environment) (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env)
    (ctx : ConLeche.NestCtx) (c : ConLeche.ConstantVal × Nat) (nf : ConLeche.Expr) : Prop :=
  nf.allLevelParamsDefined ctx.lps = true ∧ ∃ xs rest,
    ConLeche.openPisAtFvars c.2 nf (ctx.hiAt 0) = some (xs, rest) ∧
    FieldsAt source stage ps view (ConLeche.Level.isEquiv ctx.sort .zero == some true) false ctx.sort
      (ctx.hiAt 0) xs []

def RootTeleAt (source : Environment) (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env)
    (P : ConLeche.NestCtorNf → Prop) (ctx : ConLeche.NestCtx) (holes : List ConLeche.Expr)
    (ctor : ConLeche.ConstantVal × Nat) : Prop :=
  ∃ crest m ks nds cur,
    ConLeche.nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams (ctx.lps.map .param)) = some crest ∧
    WalkAt source stage ps view P ctx m (.tele [] [] (ctx.hiAt 0) ctor.2 0 crest ks nds cur) ∧
    AbsCtorAt source stage ps view ctx ctor (ConLeche.closeTelescope nds (ctx.hiAt 0) cur)

/-- The root frame over the members' constructors, each walk within con-leche's fuel. -/
structure RootCertAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (P : ConLeche.NestCtorNf → Prop) (p : ConLeche.BlockShape)
    (ctx : ConLeche.NestCtx) (params holes : List ConLeche.Expr) : Prop where
  head : ∃ cv body, p.formers.head? = some cv ∧
    ConLeche.openPisAtFvars p.nP cv.type 0 = some (params, body)
  holesRead : ConLeche.nestHoles ctx = some holes
  uniform : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, ConLeche.nestUniformOk ctx ctor.1 = true
  walk : ∀ cs ∈ p.memberCtors, ∃ n,
    (∀ x ∈ cs, ∀ crest,
      ConLeche.nestCrest p.memberNames (p.lps.map .param) params holes
        (x.1.type.instantiateLevelParams x.1.levelParams (p.lps.map .param)) = some crest →
      n ≤ ConLeche.whnfWalkFuel crest) ∧
    WalkAt source stage ps view P ctx n
      (.ctors [] [] (ctx.hiAt 0) (p.lps.map .param) params p.memberNames holes cs)
  fields : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, RootTeleAt source stage ps view P ctx holes ctor

/-- One outside class walked from its seed, within con-leche's fuel. -/
def SeedCertAt (source : Environment) (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env)
    (P : ConLeche.NestCtorNf → Prop) (ctx : ConLeche.NestCtx) (s : ConLeche.NestKey × Nat) : Prop :=
  ∃ (nI : Nat) (cty : ConLeche.Expr) (n : Nat) (grp : List (ConLeche.Name × ConLeche.Expr)),
    InstLit ctx (ctx.hiAt 0) s.1 nI cty ∧ s.1.ds.length = s.2 ∧
    WalkAt source stage ps view P ctx n (.frame [] [] s.1.lvls s.1.ds grp) ∧
    (grp.headD default).1 = s.1.cname ∧
    n ≤ s.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack

end VLean.Core.Families.Nested.PublicCheck
