/-
Standalone iota reductions, their firing data and the three stuck-recursor guards.
Rust: rule.rs Rule::iota and Rule::iota_k; rule/guard.rs Rule::stuck_recursor,
Rule::stuck_opaque and Rule::successor_major; rule/string.rs Rule::string_major.
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Assume validated slots and prefix-ordered arrays. recItem uses the constructor slot
for the address in the authenticated item; this assumes unique addresses for validated
slots. isInd stands for Slot.kind = IND independently of env.kind. exprPrivate is
observed on terms where ExprPrivate is keyed by identifier. In stuck-rec-one the
unindexed test uses 1 - recursive; IndData producers supply a Boolean flag.
RecData is in Environment for the closed partial-recursor guard. Only the standalone
K and stuck-recursor rows query recK, so it lives in Declarations.
Reduction contains the partial-recursor guard. CoreSoundness includes all five strengthened iota reductions recursively. All three guards can supply Stuck to recursive
Normal and NatSafe rows. The theorem claims soundness for typing, conversion and reduction
that consume them. It does not assert that a guarded term has no reduction.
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

-- iota_k reads RecK at the RecData rank and uses the constructor's full argument array.
def KMajor (ds : Declarations) (j : Buses) (w : Row) : Prop :=
  ds.recK w.recSlot (w.ctorPrefix ++ w.fields).length w.provider ∧ w.item = 0 ∧
  ∃ (ty family : Expr) (ind : Nat) (is : List Expr), j.infer w.major ty ∧
    (ty = family ∨ j.red ty family) ∧ (w.major ≠ w.reduced → j.eq w.major w.reduced true) ∧
    ds.isInd ind = true ∧ ds.ctorOf w.ctorSlot ind 0 ∧
    Spine family (.const ind w.ctorLevels) ((w.ctorPrefix ++ w.fields) ++ is) ∧ is.length = w.indices.length

inductive Reduction (env : Environment) (ds : Declarations) (j : Buses) : Expr → Expr → Prop where
  -- rule.rs Rule::iota("iota"), rule/guard.rs Rule::successor_major(no evidence)
  | red_iota (e out : Expr) (w : Row) (pre : Prefix env ds e w)
      (step : w.major = w.reduced ∨ j.red w.major w.reduced) (pub : Public env ds w)
      (succ : env.natOpClass w.ctorSlot = 15 → ∃ n, w.major = .natLit n)
      (ctor : CtorSpine w) (fire : Fire ds w out) (closed : closedPair e out) : Reduction env ds j e out
  -- rule.rs Rule::iota("iota-succ"), rule/guard.rs Rule::successor_major(with evidence)
  | red_iota_succ (e out safe : Expr) (w : Row) (pre : Prefix env ds e w)
      (step : w.major = w.reduced ∨ j.red w.major w.reduced) (pub : Public env ds w)
      (succ : env.natOpClass w.ctorSlot = 15) (safety : j.natSafe w.reduced safe)
      (ctor : CtorSpine w) (fire : Fire ds w out) (closed : closedPair e out) : Reduction env ds j e out
  -- rule.rs Rule::iota("iota-k"), iota_k
  -- KMajor alone constrains w.reduced before the shared firing premises.
  | red_iota_k (e out : Expr) (w : Row) (pre : Prefix env ds e w) (pub : Public env ds w)
      (ctor : CtorSpine w) (major : KMajor ds j w) (noFields : w.fields.length = 0)
      (fire : Fire ds w out) (closed : closedPair e out) : Reduction env ds j e out
  -- rule.rs Rule::iota("iota-eta")
  | red_iota_eta (e out eta : Expr) (w : Row) (pre : Prefix env ds e w)
      (step : w.major = eta ∨ j.red w.major eta) (expansion : j.etaMajor eta w.reduced)
      (neutral : j.stuck eta true) (pub : Public env ds w) (ctor : CtorSpine w)
      (fire : Fire ds w out) (closed : closedPair e out) : Reduction env ds j e out
  -- rule.rs Rule::iota("iota-string"), rule/string.rs Rule::string_major
  | red_iota_string (e out expanded : Expr) (s : String) (w : Row) (pre : Prefix env ds e w)
      (literal : w.major = .strLit s ∨ j.red w.major (.strLit s))
      (expansion : j.stringExpansion s expanded) (step : expanded = w.reduced ∨ j.red expanded w.reduced)
      (pub : Public env ds w) (ctor : CtorSpine w) (fire : Fire ds w out) (closed : closedPair e out) :
      Reduction env ds j e out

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
