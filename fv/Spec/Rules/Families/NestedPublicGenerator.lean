/-
Planned public nested admission: the generator input and the row checks.
Rust has not implemented this replacement.

`pubGen` computes con-leche's recursor-generator input (`ClassGen`) from the
encoded block, its canonical parameters, the class reading and a finite view
`fe` of the outside families. It runs no checker operation: the outside
lookups are finite reads of the view, the rest is con-leche's pure syntax
functions. The certificate fixes `g` as its result, so `g` is never chosen.

A recorded row satisfies `RowOK`: its key matches, literally or through a
transparent nullary alias, every class whose constructors share its
constructor, and it is a public row of every generated constructor of that
name. This is conservative: two classes of one outside family with keys
that do not match literally are rejected (no negative conversion is used).
-/
import Spec.Rules.Families.NestedPublicWalk

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-! ## The generator input -/

def pubOutsideFormer (fe : ConLeche.FEnv) (I : ConLeche.Name) (us : List ConLeche.Level) :
    Option (ConLeche.ConstantVal × ConLeche.Expr) :=
  match fe.find? I with
  | some (.indInfo cv _) =>
    if ConLeche.formerDefHeaded cv then none
    else some (cv, cv.type.instantiateLevelParams cv.levelParams us)
  | _ => none

def pubOutsideIdx (fe : ConLeche.FEnv) (I : ConLeche.Name) (us : List ConLeche.Level)
    (ds : List ConLeche.Expr) : Option Nat := do
  let (_, ty) ← pubOutsideFormer fe I us
  let inst ← ConLeche.instPisWith ds ty
  match inst.piBinders with
  | (ibs, .sort _) => pure ibs.length
  | _ => none

/-- A class key resolved without checker operations: a member at the block's levels and
parameters, or a stored outside family at parameters over the block's that mention a member. -/
def pubMajor (fe : ConLeche.FEnv) (p : ConLeche.BlockShape) (pfvs : List ConLeche.Expr)
    (key : ConLeche.ClassKey) : Option ConLeche.TargetMajor :=
  match p.memberNames.findIdx? (· == key.ind) with
  | some t => do
    let ms ← p.members[t]?
    if key.lvls == p.lps.map .param && key.ds.take p.nP == pfvs.take p.nP then
      pure { ind := key.ind, lvls := key.lvls, ds := pfvs.take p.nP, nPc := p.nP,
             nIdx := ms.nIdx, ctors := ms.ctors, member := some t, pfvs := pfvs }
    else none
  | none => do
    if key.ind == ConLeche.quotName then none else
    let (nPc, ctors) ← ConLeche.targetCtorsOf fe key.ind
    let ds := key.ds.take nPc
    if ds.length == nPc && ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) &&
        ds.any (fun x => x.nestOcc p.memberNames 0 0) then
      let nIdx ← pubOutsideIdx fe key.ind key.lvls ds
      pure { ind := key.ind, lvls := key.lvls, ds := ds, nPc := nPc, nIdx := nIdx,
             ctors := ctors, member := none, pfvs := pfvs }
    else none

def pubFormerTy (fe : ConLeche.FEnv) (p : ConLeche.BlockShape) (M : ConLeche.TargetMajor) :
    Option ConLeche.Expr :=
  match M.member with
  | some t => some (p.formers.getD t default).type
  | none => (pubOutsideFormer fe M.ind M.lvls).map (·.2)

/-- A class's constructor: its literal specialization, and the field kinds read at the
constructor's unique minor premise. -/
def pubCtor (p : ConLeche.BlockShape) (rd : ConLeche.ClassRead) (M : ConLeche.TargetMajor) (c : Nat)
    (ctor : ConLeche.ConstantVal × Nat) : Option ConLeche.ClassCtor := do
  let tyD ← ConLeche.instPisWith M.ds (ConLeche.targetCtorAt M ctor.1)
  let (_, ihs) ← (ConLeche.classMinorSlot (m := Except ConLeche.CheckError) rd c ctor.1.name).toOption
  let (fvs, _) ← ConLeche.openPisAtFvars ctor.2 tyD (p.nP + p.k)
  let kinds ← (ConLeche.classFieldsOf (m := Except ConLeche.CheckError) p ctor.1.name ihs 0 fvs).toOption
  pure ⟨ctor.1, ctor.2, kinds, tyD, tyD⟩

def pubMajors (fe : ConLeche.FEnv) (p : ConLeche.BlockShape) (params : List ConLeche.Expr)
    (rd : ConLeche.ClassRead) : Option (List ConLeche.TargetMajor) :=
  rd.classes.mapM fun k => do
    let key ← (ConLeche.classKeyOf (m := Except ConLeche.CheckError) p.nP params k).toOption
    pubMajor fe p params key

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

/-! ## The classes -/

/-- A class key read as a member or a stored outside family (con-leche's `targetMajorOf`). -/
inductive MajorLiteral (fe : ConLeche.FEnv) (p : ConLeche.BlockShape) (params : List ConLeche.Expr) :
    ConLeche.ClassKey → ConLeche.TargetMajor → Prop where
  | member (I : ConLeche.Name) (us : List ConLeche.Level) (args : List ConLeche.Expr) (t : Nat)
      (m : ConLeche.MemberShape)
      (member : p.memberNames.findIdx? (· == I) = some t)
      (atMember : p.members[t]? = some m)
      (levels : us = p.lps.map .param) (parameters : args.take p.nP = params.take p.nP) :
      MajorLiteral fe p params ⟨I,us,args⟩
        { ind := I, lvls := us, ds := params.take p.nP, nPc := p.nP,
          nIdx := m.nIdx, ctors := m.ctors, member := some t, pfvs := params }
  | outside (I : ConLeche.Name) (us : List ConLeche.Level) (args : List ConLeche.Expr) (np : Nat)
      (ctors : List (ConLeche.ConstantVal × Nat)) (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps)
      (ty : ConLeche.Expr) (s : ConLeche.Level)
      (notMember : p.memberNames.findIdx? (· == I) = none) (notQuot : I ≠ ConLeche.quotName)
      (constructors : ConLeche.targetCtorsOf fe I = some (np,ctors))
      (arity : (args.take np).length = np)
      (scope : (args.take np).all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
      (nested : (args.take np).any (fun x => x.nestOcc p.memberNames 0 0) = true)
      (stored : fe.find? I = some (.indInfo cv caps))
      (literal : ConLeche.formerDefHeaded cv = false)
      (inst : ConLeche.instPisWith (args.take np) (cv.type.instantiateLevelParams cv.levelParams us) = some ty)
      (sort : ty.piBinders.2 = .sort s)
      (sameLevel : ConLeche.Level.isEquiv s p.resSort = some true) :
      MajorLiteral fe p params ⟨I,us,args⟩
        { ind := I, lvls := us, ds := args.take np, nPc := np,
          nIdx := ty.piBinders.1.length, ctors := ctors, member := none, pfvs := params }

/-- An outside class's parameters are literally typed against its family, at `env`. -/
def PinsLiteral (fe : ConLeche.FEnv) (env : ConLeche.Env) (d : Nat) (M : ConLeche.TargetMajor) : Prop :=
  M.member = none →
    (∀ a ∈ M.ds, ∃ ty, Infer env d a ty) ∧
    ∃ cv caps, fe.find? M.ind = some (.indInfo cv caps) ∧
      M.lvls.length = cv.levelParams.length ∧ ConLeche.formerDefHeaded cv = false ∧
      SpineInfer env d (cv.type.instantiateLevelParams cv.levelParams M.lvls) M.ds

def stripM (M : ConLeche.TargetMajor) : ConLeche.TargetMajor := { M with nfs := [] }

/-! ## Key matching -/

/-- A transparent nullary alias `N := C` of a nullary family `C` of the same sort, in the view. -/
structure AliasPair (env : ConLeche.Env) (N C : ConLeche.Name) : Prop where
  ne : N ≠ C
  notZero : C ≠ ConLeche.natZeroName
  alias : ∃ (cvN : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint) (s : ConLeche.Level),
    env.find? N = some (.defnInfo cvN (.const C []) hint) ∧ cvN.levelParams = [] ∧ cvN.type = .sort s
  family : ∃ (cvC : ConLeche.ConstantVal) (caps : ConLeche.IndCaps) (s : ConLeche.Level),
    env.find? C = some (.indInfo cvC caps) ∧ cvC.levelParams = [] ∧ cvC.type = .sort s
  sameSort : ∀ (cvN cvC : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint)
    (caps : ConLeche.IndCaps) (s t : ConLeche.Level),
    env.find? N = some (.defnInfo cvN (.const C []) hint) → cvN.type = .sort s →
    env.find? C = some (.indInfo cvC caps) → cvC.type = .sort t → s = t

def ParamPairLit (env : ConLeche.Env) (absM : ConLeche.Expr → ConLeche.Expr)
    (pfvs : List ConLeche.Expr) (a b : ConLeche.Expr) : Prop :=
  a.bvarB = 0 ∧ b.bvarB = 0 ∧ a.fvarB ≤ pfvs.length ∧ b.fvarB ≤ pfvs.length ∧
    (absM (ConLeche.targetCanonParams pfvs a) = absM (ConLeche.targetCanonParams pfvs b) ∨
     ∃ N C, AliasPair env N C ∧
      ((absM (ConLeche.targetCanonParams pfvs a) = .const N [] ∧
          absM (ConLeche.targetCanonParams pfvs b) = .const C []) ∨
       (absM (ConLeche.targetCanonParams pfvs a) = .const C [] ∧
          absM (ConLeche.targetCanonParams pfvs b) = .const N [])))

def PairsLit (env : ConLeche.Env) (absM : ConLeche.Expr → ConLeche.Expr) (pfvs : List ConLeche.Expr)
    (as bs : List ConLeche.Expr) : Prop :=
  as.length = bs.length ∧ ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → ParamPairLit env absM pfvs a b

/-- A key at levels `us` and parameters `ds` matches class `M` literally. -/
def KeyMatch (env : ConLeche.Env) (p : ConLeche.BlockShape) (formerTys : List ConLeche.Expr)
    (M : ConLeche.TargetMajor) (us : List ConLeche.Level) (ds : List ConLeche.Expr) : Prop :=
  ConLeche.Level.isEquivList M.lvls us = some true ∧
    PairsLit env (ConLeche.targetAbs p.memberNames (p.lps.map .param)
      (ConLeche.targetHoles formerTys M.pfvs.length)) M.pfvs M.ds ds

/-! ## Public rows -/

/-- Field `n` of a telescope agrees after its first `n` leaf arguments, at `k` binders. -/
def fieldRelB (n : Nat) : Nat → ConLeche.Expr → ConLeche.Expr → Bool
  | 0, a, b => a.getAppFn == b.getAppFn && a.getAppArgs.length == b.getAppArgs.length &&
      a.getAppArgs.drop n == b.getAppArgs.drop n
  | k + 1, .forallE A B, .forallE A' B' => A == A' && fieldRelB n k B B'
  | _ + 1, _, _ => false

def teleRelB : List (Option (Nat × Nat)) → ConLeche.Expr → ConLeche.Expr → Bool
  | [], _, _ => true
  | s :: ss, .forallE A B, .forallE A' B' =>
    (match s with
     | none => true
     | some (n, k) => fieldRelB n k A A') && teleRelB ss B B'
  | _ :: _, _, _ => false

/-- Per field: none for an ordinary field, the callee class's parameter count and the
recursive telescope's length for a recursive one. -/
def specsOf (g : ConLeche.ClassGen) (x : ConLeche.ClassCtor) : List (Option (Nat × Nat)) :=
  (List.range x.nF).map fun i => match x.kinds.getD i .ordinary with
    | .ordinary => none
    | .recursive t tele => some ((g.cls.getD t default).nPc, tele)

def cfvs (d k : Nat) : List ConLeche.Expr := (List.range k).map fun j => .fvar (d + j) (.sort .zero)

/-- Field `i`'s recursive telescope and leaf at canonical erased variables. -/
def canonLeaf (d nF : Nat) (T : ConLeche.Expr) (i tele : Nat) :
    Option (List ConLeche.Expr × ConLeche.Expr) := do
  let ws ← ConLeche.targetPiDomsWith (cfvs d nF) T.eraseFVarTys
  (ws.getD i default).stripPis tele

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

/-- Each recursive field's leaf matches its callee class literally. -/
def RowMatch (env : ConLeche.Env) (p : ConLeche.BlockShape) (formerTys : List ConLeche.Expr)
    (g : ConLeche.ClassGen) (x : ConLeche.ClassCtor) (e : ConLeche.NestCtorNf) : Prop :=
  ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
    ∃ bs l us, canonLeaf (p.nP + p.k) x.nF e.ty i tele = some (bs, l) ∧
      l.getAppFn = .const (g.cls.getD t default).ind us ∧
      KeyMatch env p formerTys (g.cls.getD t default) us (l.getAppArgs.take (g.cls.getD t default).nPc)

/-- **The row predicate.** -/
def RowOK (env : ConLeche.Env) (p : ConLeche.BlockShape) (g : ConLeche.ClassGen)
    (rd : ConLeche.ClassRead) (Ms : List ConLeche.TargetMajor) (e : ConLeche.NestCtorNf) : Prop :=
  (∀ M ∈ Ms, M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatch env p (p.formers.map (·.type)) M e.lvls e.ds) ∧
  ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ g.ctors.getD c [] → e.ctor = x.cv.name →
    RowP p g rd c x e ∧ RowMatch env p (p.formers.map (·.type)) g x e

end VLean.Core.Families.Nested.PublicCheck
