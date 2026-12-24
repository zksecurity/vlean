import Proof.K.Expressions
import Proof.K.AxiomSets.Union

/-! The AXSET column (16) of the expression AIRs 48 and 49, as exported from
`expression_air`, `composite` and `attributes` in
`crates/vlean-circuit/src/store.rs`. A leaf constructor, a free variable, a
constant and a projection copy a set by comparing the digests of two store
records. A binary constructor and a let request the union of their children.
Only the constructors with a child or a slot are listed. The projection reads
its owner slot and fixes its kind, and no register relates the owner's set to
the row. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Expression

open Swirl Stores Expressions

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `Spec::record(Bus::AxiomSet, id, gate)`. The length, the open flag and
the digest occupy ten consecutive columns. -/
def setRecord (gate id : Swirl.Expr) (base : Nat) : Interaction :=
  ⟨34, id :: c base :: c (base + 1) :: words (base + 2), gate, 1⟩

/-- `attributes`: under the gate, the record of the row's own set at `own`
and the record of `set` at `other` carry the same digest. -/
structure Equation where
  gate : Swirl.Expr
  own : Nat
  set : Swirl.Expr
  other : Nat

def Equation.requests (e : Equation) : List Interaction :=
  [setRecord e.gate (c 16) e.own, setRecord e.gate e.set e.other]

def Equation.zeros (e : Equation) : List Swirl.Expr :=
  equalWords e.gate (e.own + 2) (fun i => c (e.other + 2 + i))

/-- A free variable copies the set of its type record, columns 30–37. -/
def fvarSet : Equation := ⟨c 25, 40, c 37, 50⟩

/-- A constant copies the AXSET field of its slot record, columns 63–85. -/
def constSet : Equation := ⟨c 62, 91, c 68, 101⟩

/-- A projection copies the set of its target record, columns 112–119. -/
def projSet : Equation := ⟨c 84, 120, c 119, 130⟩

/-- `slot(s, g, x)`: the 23 fields of the slot named by column 10. -/
def slotRecord (gate : Swirl.Expr) (base : Nat) : Interaction :=
  ⟨7, c 10 :: (List.range' base 23).map c, gate, 1⟩

/-- `composite`: the row's set is the union of its children's sets. -/
def union (gate a b d : Swirl.Expr) : Interaction :=
  ⟨38, [c 16, a, b, d], gate, 1⟩

/-- `s.eq(g, owner.kind, c(IND))` on a projection row. -/
def ownerKind : Swirl.Expr := c 84 *ₑ (c 85 -ₑ k 4)

structure Sites where
  zeros : List Swirl.Expr
  requests : List Interaction

def sites (arity : Fin 4) : Sites :=
  match arity.val with
  | 2 => ⟨fvarSet.zeros ++ constSet.zeros,
      fvarSet.requests ++ constSet.requests ++
        [slotRecord (c 62) 63, union binaryGate (c 131) (c 139) (k 0)]⟩
  | 3 => ⟨ownerKind :: projSet.zeros,
      projSet.requests ++ [slotRecord (c 84) 85, union (c 25) (c 37) (c 45) (c 55)]⟩
  | _ => ⟨[], []⟩

def Sites.matches (s : Sites) (a : Air) : Bool :=
  s.zeros.all a.zeros.contains && s.requests.all a.interactions.contains

/-- Every listed constraint and unit request is present in its expression AIR. -/
def checkInventory (key : OracleCircuit) : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all fun arity =>
    (key.circuit.airs[(Store.expr arity).air]?).any (sites arity).matches

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkInventory

def Sites.current (s : Sites) : Bool :=
  s.zeros.all currentOnly &&
    s.requests.all fun it => it.message.all currentOnly && currentOnly it.count

theorem sites_current (arity : Fin 4) : (sites arity).current = true := by
  fin_cases arity <;> decide

/-- The listed constraints and requests on one evaluated expression row. -/
structure Row (events : List Event) (arity : Fin 4) (r : Frame) : Prop where
  zero : ∀ poly ∈ (sites arity).zeros, total #[] r poly = 0
  send : ∀ it ∈ (sites arity).requests, emit #[] r it ∈ events

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- The store row that answers an Expr lookup satisfies the listed sites.
All of them read literals and current-row columns only. -/
theorem row_of_read {arity : Fin 4} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events)
    (inventory : Expression.checkInventory key = true)
    (found : ReadAt traces (.expr arity) trace j id fields) :
    Row events arity (frameAt trace #[] j) := by
  have inv := List.all_eq_true.mp inventory arity (by fin_cases arity <;> decide)
  have current := sites_current arity
  simp only [Sites.current, Bool.and_eq_true] at current
  cases airAt : key.circuit.airs[(Store.expr arity).air]? with
  | none => simp [airAt] at inv
  | some a =>
    have listed : (sites arity).matches a = true := by
      simpa only [airAt, Option.any_some] using inv
    simp only [Sites.matches, Bool.and_eq_true] at listed
    have entry : (key.circuit.airs.zip traces)[(Store.expr arity).air]? = some (a, some trace) := by
      simp [List.zip_eq_zipWith, List.getElem?_zipWith, airAt, found.traceAt]
    obtain ⟨_, _, tables⟩ := evaluate_table_facts _ _ _ _ _ _ batch.evaluation
    obtain ⟨_, _, pv, _, _, _, pvAt, _, _⟩ := tables _ _ _ entry
    obtain ⟨out, accepted, included⟩ :=
      Range.evaluated_row batch.evaluation airAt found.traceAt pvAt found.inBounds
    have same (e : Swirl.Expr) (h : currentOnly e = true) :
        total #[] (frameAt trace #[] j) e = total params (frameAt trace pv j) e :=
      currentOnly_total h _ _ _ _ rfl
    refine ⟨?_, ?_⟩
    · intro poly mem
      rw [same poly (List.all_eq_true.mp current.1 poly mem)]
      exact (row_total accepted).1 _
        (List.contains_iff_mem.mp (List.all_eq_true.mp listed.1 poly mem))
    · intro it mem
      have cur := List.all_eq_true.mp current.2 it mem
      simp only [Bool.and_eq_true] at cur
      have sent := included _ (L.row_emit accepted
        (List.contains_iff_mem.mp (List.all_eq_true.mp listed.2 it mem)))
      have message : it.message.map (total #[] (frameAt trace #[] j)) =
          it.message.map (total params (frameAt trace pv j)) :=
        List.map_congr_left fun e he => same e (List.all_eq_true.mp cur.1 e he)
      simpa only [emit, message, same it.count cur.2] using sent

end VLean.K.AxiomSets.Expression
