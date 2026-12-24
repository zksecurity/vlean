/- Object and term preimages from docs/hashing.md §§2–4.
   The builder assigns each emitted object a position in a forward hash schedule. -/
import Spec.EndToEnd.Oracle
import ConLeche.Kernel.Env

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

abbrev Ref := Nat

inductive Payload where
  | immediate (block : Digest)
  | ref (position : Ref)

structure Preimage where
  header : Digest
  payload : List Payload

structure Schedule where
  size : Nat := 0
  reversed : List Preimage := []

abbrev Build := StateT Schedule Option

def require (condition : Bool) : Build Unit :=
  if condition then pure () else failure

def liftOption {α : Type} (x : Option α) : Build α :=
  fun steps => x.map fun a => (a, steps)

private def limbs (xs : List Nat) : Digest :=
  Vector.ofFn fun i => Swirl.ofNat (xs[i.val]?.getD 0)

def small (n : Nat) : Bool := n < 2 ^ 30

private def preimage (tag : Nat) (fields : List Nat) (payload : List Payload) : Build Preimage := do
  let steps ← get
  require (small tag && fields.length ≤ 7 && fields.all small)
  require (payload.all fun
    | .immediate _ => true
    | .ref i => i < steps.size)
  return ⟨limbs (tag :: fields), payload⟩

def appendObject (step : Preimage) : Build Ref := do
  let steps ← get
  set (Schedule.mk (steps.size + 1) (step :: steps.reversed))
  return steps.size

def objectPreimage (tag : Nat) (fields : List Nat) (refs : List Ref) : Build Preimage :=
  preimage tag fields (refs.map .ref)

def object (tag : Nat) (fields : List Nat := []) (refs : List Ref := []) : Build Ref := do
  appendObject (← objectPreimage tag fields refs)

/-- Every reference checked by preimage points to a step already in the
schedule. The executor receives the outputs of those steps in order. -/
def executeObject (digests : Array Digest) (step : Preimage) : OracleComp forwardSpec Digest := do
  let x ← compress zero step.header
  step.payload.foldlM (fun acc p => compress acc (match p with
    | .immediate block => block
    | .ref i => digests[i]?.getD zero)) x

def execute (schedule : Schedule) : OracleComp forwardSpec (Array Digest) :=
  schedule.reversed.reverse.foldlM (fun digests step => do
    return digests.push (← executeObject digests step)) #[]

private def digits (n : Nat) : List Nat :=
  if h : n = 0 then []
  else n % 2 ^ 24 :: digits (n / 2 ^ 24)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private def chunks : Nat → List Nat → List Payload
  | 0, _ | _, [] => []
  | fuel + 1, xs => .immediate (limbs (xs.take 8)) :: chunks fuel (xs.drop 8)

private def packed (tag : Nat) (xs : List Nat) (initial : List Ref := []) : Build Ref := do
  let trailing := xs.drop 6
  let item ← preimage tag (xs.length :: xs.take 6)
    (initial.map .ref ++ chunks ((trailing.length + 7) / 8) trailing)
  appendObject item

private def codePoints (s : String) : List Nat := s.toList.map Char.toNat

def nameHash : Name → Build Ref
  | .anonymous => object 32
  | .str p s => do packed 33 (codePoints s) [← nameHash p]
  | .num p n => do packed 34 (digits n) [← nameHash p]

def levelHash (params : List Name) : Level → Build Ref
  | .zero => object 1
  | .succ u => do object 2 [] [← levelHash params u]
  | .max u v => do object 3 [] [← levelHash params u, ← levelHash params v]
  | .imax u v => do object 4 [] [← levelHash params u, ← levelHash params v]
  | .param n => do object 5 [← liftOption (params.idxOf? n)]

def levelList (params : List Name) (levels : List Level) : Build Ref := do
  object 6 [levels.length] (← levels.mapM (levelHash params))

/-- A reference records the declaration's arity and the projection fields, if
the declaration is an inductive with a single constructor. -/
structure Address where
  digest : Ref
  universes : Nat
  projectionFields : Option Nat := none
  constructor : Option (Name × Nat) := none

abbrev Addresses := List (Name × Address)

structure TermMode where
  addresses : Addresses
  selfTypes : List (Name × (Nat × Nat)) := []

def exprHash (mode : TermMode) (params : List Name) (depth : Nat) : Expr → Build Ref
  | .bvar i => do
    require (i < depth)
    object 16 [i]
  | .fvar .. => failure
  | .sort u => do object 17 [] [← levelHash params u]
  | .const n us => do
    let levels ← levelList params us
    if let some (i, arity) := mode.selfTypes.lookup n then
      require (us.length == arity)
      object 26 [i] [levels]
    else
      let a ← liftOption (mode.addresses.lookup n)
      require (us.length == a.universes)
      object 18 [] [a.digest, levels]
  | .app f x => do object 19 [] [← exprHash mode params depth f, ← exprHash mode params depth x]
  | .lam t b => do
    object 20 [] [← exprHash mode params depth t, ← exprHash mode params (depth + 1) b]
  | .forallE t b => do
    object 21 [] [← exprHash mode params depth t, ← exprHash mode params (depth + 1) b]
  | .letE t v b => do
    object 22 [] [← exprHash mode params depth t, ← exprHash mode params depth v,
      ← exprHash mode params (depth + 1) b]
  | .proj n i e => do
    require ((mode.selfTypes.lookup n).isNone)
    let a ← liftOption (mode.addresses.lookup n)
    let fields ← liftOption a.projectionFields
    require (i < fields)
    object 23 [i] [a.digest, ← exprHash mode params depth e]
  | .lit (.natVal n) => packed 24 (digits n)
  | .lit (.strVal s) => packed 25 (codePoints s)

def termHash (mode : TermMode) (cv : ConstantVal) : Build Ref := do
  require (decide cv.levelParams.Nodup)
  exprHash mode cv.levelParams 0 cv.type

end VLean.EndToEnd.Encoder
