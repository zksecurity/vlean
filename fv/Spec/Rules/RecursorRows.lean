/-
Iota reductions, their firing data and the three stuck-recursor guards.
Rust: rule.rs Rule::iota and Rule::iota_k; rule/guard.rs Rule::stuck_recursor,
Rule::stuck_opaque and Rule::successor_major; rule/string.rs Rule::string_major.
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Assume validated slots and prefix-ordered arrays. recItem uses the constructor slot
for the address in the authenticated item; this assumes unique addresses for validated
slots. isInd stands for Slot.kind = IND independently of env.kind. exprPrivate is
observed on terms where ExprPrivate is keyed by identifier. In stuck-rec-one the
unindexed test uses 1 - recursive; IndData producers supply a Boolean flag.
RecData is in Environment for the partial-recursor guard. K and the opaque guard
query recK in Declarations. RecursiveRecursor puts all five iota rows on Red.
The three guards supply Stuck to Normal and NatSafe. Their role in soundness is as
premises of typing, conversion and reduction. They carry no irreducibility claim.
-/
import Spec.Rules.ProjectionRows

set_option autoImplicit false
namespace VLean.Core.RecursorRows
open ProjectionRows

structure Declarations extends ProjectionRows.Declarations where
  isInd : Nat → Bool
  exprPrivate : Expr → Bool
  recK : Nat → Nat → Nat → Prop
  recItem : Nat → Nat → Nat → Nat → Expr → Prop

def emptyDeclarations : Declarations where
  universeCount _ := 0
  ctorOf _ _ _ := False
  indData _ _ _ _ _ := False
  ctorData _ _ _ _ := False
  isInd _ := false
  exprPrivate _ := false
  recK _ _ _ := False
  recItem _ _ _ _ _ := False


structure Buses where
  red : Expr → Expr → Prop
  infer : Expr → Expr → Prop
  eq : Expr → Expr → Bool → Prop
  stuck : Expr → Bool → Prop
  natSafe : Expr → Expr → Prop
  etaMajor : Expr → Expr → Prop
  stringExpansion : String → Expr → Prop

-- Shared inputs are kept in one record so the constructor and recursor sides
-- can refer to the same prefix, major, recursor-row provider and constructor levels.
structure Row where
  recSlot : Nat
  ctorSlot : Nat
  provider : Nat
  item : Nat
  levels : List Level
  ctorLevels : List Level
  «prefix» : List Expr
  indices : List Expr
  tail : List Expr
  major : Expr
  reduced : Expr
  ctorPrefix : List Expr
  fields : List Expr
  rhs : Expr
  shifted : Expr

def Prefix (env : Environment) (ds : Declarations) (e : Expr) (w : Row) : Prop :=
  env.kind w.recSlot = .recursorSlot ∧ w.levels.length = ds.universeCount w.recSlot ∧
  Spine e (.const w.recSlot w.levels) (((w.prefix ++ w.indices) ++ [w.major]) ++ w.tail) ∧
  env.recData w.recSlot w.prefix.length w.indices.length w.provider

def Public (env : Environment) (ds : Declarations) (w : Row) : Prop :=
  env.kind w.ctorSlot = .ctorSlot ∧ env.slotPrivate w.recSlot = false ∧
  env.slotPrivate w.ctorSlot = false ∧ ds.exprPrivate w.rhs = false

def CtorSpine (w : Row) : Prop :=
  Spine w.reduced (.const w.ctorSlot w.ctorLevels) (w.ctorPrefix ++ w.fields)

def Fire (ds : Declarations) (w : Row) (out : Expr) : Prop :=
  w.rhs.lbr = 0 ∧ w.rhs.fvb = 0 ∧ exprLpb w.rhs ≤ ds.universeCount w.recSlot ∧
  ds.recItem w.recSlot w.item w.fields.length w.ctorSlot w.rhs ∧ LInstS w.rhs w.levels w.shifted ∧
  out = w.tail.foldl Expr.app (w.fields.foldl Expr.app (w.prefix.foldl Expr.app w.shifted))

inductive IotaKind where
  | ordinary | succ | string | eta | k

inductive ReductionWith (firing : Row → Prop) (kCheck : Row → Expr → Prop)
    (s : Environment) (ds : Declarations) (buses : Buses) :
    IotaKind → Expr → Expr → Prop where
  -- rule.rs Rule::iota("iota"), rule/guard.rs Rule::successor_major(no evidence)
  | red_iota (e out : Expr) (w : Row) (pre : Prefix s ds e w)
      (step : w.major = w.reduced ∨ buses.red w.major w.reduced) (pub : Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15 → ∃ n, w.major = .natLit n)
      (ctor : CtorSpine w) (fire : Fire ds w out)
      (data : firing w) (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .ordinary e out
  -- rule.rs Rule::iota("iota-succ"), rule/guard.rs Rule::successor_major(with evidence)
  | red_iota_succ (e out safe : Expr) (w : Row) (pre : Prefix s ds e w)
      (step : w.major = w.reduced ∨ buses.red w.major w.reduced) (pub : Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15) (safety : buses.natSafe w.reduced safe)
      (ctor : CtorSpine w) (fire : Fire ds w out)
      (data : firing w) (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .succ e out
  -- rule.rs Rule::iota("iota-string"), rule/string.rs Rule::string_major
  | red_iota_string (e out expanded : Expr) (str : String) (w : Row)
      (pre : Prefix s ds e w) (literal : w.major = .strLit str ∨ buses.red w.major (.strLit str))
      (expansion : buses.stringExpansion str expanded) (step : expanded = w.reduced ∨ buses.red expanded w.reduced)
      (pub : Public s ds w) (ctor : CtorSpine w) (fire : Fire ds w out)
      (data : firing w) (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .string e out

  -- rule.rs Rule::iota("iota-eta")
  | red_iota_eta (e out eta : Expr) (w : Row) (pre : Prefix s ds e w)
      (step : w.major = eta ∨ buses.red w.major eta) (expansion : buses.etaMajor eta w.reduced)
      (neutral : buses.stuck eta true) (pub : Public s ds w) (ctor : CtorSpine w)
      (fire : Fire ds w out)
      (data : firing w) (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .eta e out

  -- rule.rs Rule::iota("iota-k"), iota_k
  | red_iota_k (e out : Expr) (w : Row) (pre : Prefix s ds e w)
      (pub : Public s ds w) (ctor : CtorSpine w)
      (recK : ds.recK w.recSlot (w.ctorPrefix ++ w.fields).length w.provider) (first : w.item = 0)
      (ty family : Expr) (c : Nat) (is : List Expr) (type : buses.infer w.major ty)
      (step : ty = family ∨ buses.red ty family) (eq : w.major ≠ w.reduced → buses.eq w.major w.reduced true)
      (ind : ds.isInd c = true) (ord : ds.ctorOf w.ctorSlot c 0)
      (head : Spine family (.const c w.ctorLevels) ((w.ctorPrefix ++ w.fields) ++ is))
      (indices : is.length = w.indices.length) (noFields : w.fields.length = 0)
      (fire : Fire ds w out)
      (checked : kCheck w ty)
      (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .k e out

abbrev ReductionAt := ReductionWith (fun _ => True) (fun _ _ => True)

def Reduction (env : Environment) (ds : Declarations) (b : Buses) (e t : Expr) : Prop :=
  ∃ k, ReductionAt env ds b k e t

-- rule/guard.rs Rule::stuck_recursor / stuck_opaque, through the optional major reduction.
def Major (env : Environment) (j : Buses) (w m major : Expr) (r : Nat) : Prop :=
  w.lbr = 0 ∧ ∃ (us : List Level) (args preArgs indices tail : List Expr) (p : Nat),
  Spine w (.const r us) args ∧ env.kind r = .recursorSlot ∧ env.slotPrivate r = false ∧
  env.recData r preArgs.length indices.length p ∧ args = (((preArgs ++ indices) ++ [major]) ++ tail) ∧
  (major = m ∨ j.red major m)

def Family (env : Environment) (ds : Declarations) (j : Buses) (major family : Expr) (ind np ni nc : Nat) (recFlag : Nat) : Prop :=
  ∃ (ty : Expr) (us : List Level) (args : List Expr), j.infer major ty ∧ (ty = family ∨ j.red ty family) ∧
  Spine family (.const ind us) args ∧ ds.isInd ind = true ∧ env.slotPrivate ind = false ∧
  ds.indData ind np ni nc recFlag

inductive GuardKind where
  | many | one | opaqueHead

inductive GuardAt (env : Environment) (ds : Declarations) (j : Buses) : GuardKind → Expr → Bool → Prop where
  -- rule/guard.rs Rule::stuck_recursor(false)
  | stuck_rec (w m major family : Expr) (r ind np ni nc : Nat) (recFlag : Nat)
      (pre : Major env j w m major r) (stuck : j.stuck m true) (type : Family env ds j major family ind np ni nc recFlag)
      (many : nc ≠ 1) : GuardAt env ds j .many w true
  -- rule/guard.rs Rule::stuck_recursor(true)
  | stuck_rec_one (w m major family sort sortL : Expr) (r ind np ni k nf q : Nat) (recFlag : Nat)
      (pre : Major env j w m major r) (stuck : j.stuck m true) (type : Family env ds j major family ind np ni 1 recFlag)
      (ctor : ds.ctorOf k ind 0) (pub : env.slotPrivate k = false) (data : ds.ctorData k np nf q)
      (fields : 0 < nf) (sortType : ni = 0 ∧ recFlag = 0 → j.infer family sort)
      (unused : ¬(ni = 0 ∧ recFlag = 0) → sort = sortL) (step : sort = sortL ∨ j.red sort sortL)
      (prop : ni = 0 ∧ recFlag = 0 → sortL = .sort .zero) : GuardAt env ds j .one w true
  -- rule/guard.rs Rule::stuck_opaque
  | stuck_rec_opaque (w m major head : Expr) (r np p : Nat) (args : List Expr) (k thm : Bool)
      (pre : Major env j w m major r) (stuck : thm = false → j.stuck m true)
      (isK : k = true → ds.recK r np p) (isThm : k = false → thm = true) (spine : Spine m head args)
      (theoremHead : thm = true → ∃ c us, head = .const c us ∧ env.kind c = .theoremSlot) : GuardAt env ds j .opaqueHead w true

def Guard (env : Environment) (ds : Declarations) (j : Buses) (e : Expr) (flag : Bool) : Prop :=
  ∃ k, GuardAt env ds j k e flag

end VLean.Core.RecursorRows
