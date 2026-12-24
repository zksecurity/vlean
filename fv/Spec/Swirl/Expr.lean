/-
Row semantics of the single-common-main AIRs exported from the Swirl verifier key.
The circuit witness includes the height and public-value shape of the whole key.
Only the modeled AIRs have local traces here. The layer adapter supplies the
boundary events of the abstracted AIRs on the buses shared with these traces.
The exporter rejects keys with preprocessed traces. Shape and stacking follow
stark-backend v2.1.0 (a6b4761), verifier/proof_shape.rs, verifier/mod.rs
and StackedLayout::new. Selectors follow verifier/evaluator.rs. Field
balance as in the backend's docs/interactions.md
is the extraction assumption. This model does not verify a LogUp transcript.
-/
import Init

set_option autoImplicit false
namespace VLean.Swirl

abbrev F := Fin 2013265921

def ofNat (n : Nat) : F := Fin.ofNat 2013265921 n

abbrev Key := Nat × List F
abbrev Event := Key × F
abbrev Trace := Array (Array F)

inductive Expr where
  | lit (value : F)
  | param (index : Nat)
  | cur (col : Nat)
  | next (col : Nat)
  | pv (col : Nat)
  | first
  | last
  | transition
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  deriving DecidableEq

structure Interaction where
  bus : Nat
  message : List Expr
  count : Expr
  /-- Keygen's per-bus height weight. Only the surviving inequalities in
  Circuit.limits are checked. The count expression already includes the sign. -/
  weight : Nat
  deriving DecidableEq

structure Air where
  id : Nat
  zeros : List Expr
  interactions : List Interaction

/-- Width of each main commitment partition and the public input arity. -/
structure AirShape where
  required : Bool
  commonWidth : Nat
  cachedWidths : List Nat
  arity : Nat
  rotates : Bool

structure HeightLimit where
  coefficients : List Nat
  threshold : Nat

structure Circuit where
  /-- Every AIR, indexed in the order of the VK. -/
  shapes : List AirShape
  /-- The AIRs interpreted by this slice, identified by their index in `shapes`. -/
  airs : List Air
  skipLog : Nat
  maxLog : Nat
  maxStackWidth : Nat
  limits : List HeightLimit

structure Frame where
  cur : Array F
  next : Array F
  pv : Array F
  first : Bool
  last : Bool

/-- The array of setup values comes from the layer adapter. -/
def eval (params : Array F) (r : Frame) : Expr → Option F
  | .lit x => some x
  | .param i => params[i]?
  | .cur i => r.cur[i]?
  | .next i => r.next[i]?
  | .pv i => r.pv[i]?
  | .first => some (if r.first then 1 else 0)
  | .last => some (if r.last then 1 else 0)
  | .transition => some (if r.last then 0 else 1)
  | .add a b => return (← eval params r a) + (← eval params r b)
  | .sub a b => return (← eval params r a) - (← eval params r b)
  | .mul a b => return (← eval params r a) * (← eval params r b)
  | .neg a => return -(← eval params r a)

def row (a : Air) (params : Array F) (r : Frame) : Option (List Event) := do
  guard (a.zeros.all (fun e => eval params r e == some 0))
  a.interactions.mapM fun i => do
    let message ← i.message.mapM (eval params r)
    let count ← eval params r i.count
    return ((i.bus, message), count)

/-- The backend rotates cyclically. The transition selector is zero on the last row. -/
def table (a : Air) (s : AirShape) (params pvs : Array F)
    (logHeight : Option Nat) (trace : Option Trace) : Option (List Event) := do
  guard s.cachedWidths.isEmpty
  match logHeight, trace with
  | none, none =>
    guard (!s.required && pvs.isEmpty)
    return []
  | some logHeight, some rows =>
    let h := 2 ^ logHeight
    guard (rows.size == h && pvs.size == s.arity)
    guard (rows.all (fun r => r.size == s.commonWidth))
    let events ← (List.range h).mapM fun i => do
      let cur ← rows[i]?
      let next ← rows[(i + 1) % h]?
      row a params ⟨cur, next, pvs, i == 0, i + 1 == h⟩
    return events.flatten
  | _, _ => none

/-- Logs in `heights` are in VK order. Absent traces contribute zero cells. -/
def paddedHeight (skipLog : Nat) (logHeight : Option Nat) : Nat :=
  match logHeight with
  | none => 0
  | some h => 2 ^ max skipLog h

def stackedWidth (maxHeight : Nat) (cells : Nat) : Nat :=
  (cells + maxHeight - 1) / maxHeight

def checkShape (c : Circuit) (pvs : List (Array F)) (heights : List (Option Nat)) : Bool :=
  let entries := c.shapes.zip (heights.zip pvs)
  c.skipLog ≤ c.maxLog &&
  c.shapes.length == heights.length && heights.length == pvs.length && heights.any Option.isSome &&
  entries.all (fun (s, h, p) => match h with
    | none => !s.required && p.isEmpty
    | some logHeight => logHeight ≤ c.maxLog && p.size == s.arity) &&
  (let padded := heights.map (paddedHeight c.skipLog)
   let maxHeight := 2 ^ c.maxLog
   let commonCells := (List.zipWith (fun s h => s.commonWidth * h) c.shapes padded).sum
   -- Common columns are sorted by descending power-of-two height and fill a shared
   -- commitment. Each cached partition starts a separate commitment.
   let cachedWidth := (List.zipWith (fun s h =>
     (s.cachedWidths.map (fun w => stackedWidth maxHeight (w * h))).sum) c.shapes padded).sum
   stackedWidth maxHeight commonCells + cachedWidth ≤ c.maxStackWidth &&
   c.limits.all (fun limit => limit.coefficients.length == padded.length &&
     (List.zipWith (· * ·) limit.coefficients padded).sum < limit.threshold))

/-- The local traces follow `c.airs`. Heights and public values follow `c.shapes`. -/
def evaluate (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (witness : List (Option Trace)) : Option (List Event) := do
  guard (checkShape c pvs heights && c.airs.length == witness.length)
  let events ← (c.airs.zip witness).mapM fun (a, t) => do
    table a (← c.shapes[a.id]?) params (← pvs[a.id]?) (← heights[a.id]?) t
  return events.flatten

def net (events : List Event) (key : Key) : F :=
  (events.map (fun e => if e.1 = key then e.2 else 0)).sum

def Balanced (events : List Event) : Prop := ∀ key, net events key = 0

def Sat (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (witness : List (Option Trace)) (boundary : List Event) : Prop :=
  ∃ events, evaluate c params pvs heights witness = some events ∧ Balanced (events ++ boundary)

end VLean.Swirl
