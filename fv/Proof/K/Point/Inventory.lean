import Proof.J0.AddressHeader
import Proof.K.ExportCore

/-! Register and constraint inventory for point declaration providers. -/

set_option autoImplicit false
namespace VLean.K.Point

open Swirl ExportCore

/-- The header of a declaration interface absorbs the universe arity in its second limb. -/
def headerStep (tag : F) (arity result : Nat) : Interaction :=
  ⟨2, List.replicate 8 (.lit 0) ++ [.lit tag, .cur arity] ++ List.replicate 6 (.lit 0) ++
    (Limbs.row result).exprs, .cur 0, 1⟩

/-- The header of a declaration address has the scope and version before the arity. -/
def addressStep (tag : F) (arity result : Nat) : Interaction :=
  ⟨2, List.replicate 8 (.lit 0) ++ addressExpr![.lit tag, .cur arity, .lit 0, .lit 0] ++
    (Limbs.row result).exprs, .cur 0, 1⟩

def rowStep (state payload : Nat) : Interaction :=
  ⟨2, (Limbs.row state).exprs ++ (Limbs.row payload).exprs ++
    (List.range 8).map (fun i => .add (.cur (state + 8 + i)) (.mul (.cur (state + i)) (.lit (-1)))),
    .cur 0, 1⟩

def guardedZero (gate : Nat) (e : Swirl.Expr) : Swirl.Expr := .mul (.cur gate) e

def record (bus start width : Nat) : Interaction :=
  ⟨bus, (List.range' start width).map .cur, .cur 0, 1⟩

def interactions (id : Nat) : List (Nat × Interaction) :=
  match id with
  | 201 => [(24, headerStep 64 23 127), (25, rowStep 127 95)]
  | 202 => [(28, headerStep 65 32 161), (29, rowStep 161 113), (30, rowStep 169 121)]
  | 203 => [
      (3, record 7 30 24),
      (4, record 4 54 7),
      (5, record 3 61 9),
      (9, record 3 82 9),
      (17, ⟨18, [.cur 33, .cur 1, .cur 96], .cur 0, 1⟩),
      (20, ⟨20, [.cur 1, .cur 61, .cur 102], .cur 101, 1⟩),
      (22, ⟨29, .cur 33 :: (Limbs.row 113).exprs, .cur 0, 1⟩),
      (23, addressStep 50 32 121), (24, rowStep 121 38), (25, rowStep 129 113),
      (26, headerStep 66 32 145), (27, rowStep 145 113),
      (30, ⟨18, [.cur 34, .cur 10, .cur 161], .cur 0, 1⟩),
      (33, ⟨21, [.cur 10, .cur 33, .lit 0, .cur 167], .cur 166, 1⟩)]
  | 204 => [(28, headerStep 67 32 161), (29, rowStep 161 38), (30, rowStep 169 113)]
  | _ => []

/-- The gate for optional Red or DefEq equals the row gate times one minus
the equality indicator. These are the corresponding polynomials in AIR 203. -/
def optionalZeros (left right indicator inverse gate : Nat) : List Swirl.Expr :=
  let difference := Swirl.Expr.add (.cur left) (.mul (.cur right) (.lit (-1)))
  let different := Swirl.Expr.add (.lit 1) (.mul (.cur indicator) (.lit (-1)))
  [guardedZero 0 (.mul difference (.cur indicator)),
   guardedZero 0 (.sub (.mul difference (.cur inverse)) different),
   .sub (.mul (.cur 0) different) (.cur gate)]

def zeros (id : Nat) : List Swirl.Expr :=
  if id = 203 then
    optionalZeros 1 61 99 100 101 ++ (optionalZeros 10 33 164 165 166 ++ (
    [guardedZero 0 (.sub (.cur 31) (.lit 2)),
      guardedZero 0 (.sub (.cur 35) (.lit 1)),
      guardedZero 0 (.sub (.cur 37) (.cur 91)),
      guardedZero 0 (.sub (.cur 59) (.lit 1)),
      guardedZero 0 (.sub (.cur 62) (.lit 2)),
      guardedZero 0 (.sub (.cur 63) (.cur 54)),
      guardedZero 0 (.sub (.cur 34) (.cur 82))] ++
    (List.range 8).map (fun i => guardedZero 0 (.sub (.cur (137 + i)) (.cur (46 + i))))))
  else []

/-- Check the registers and polynomials on every actual AIR with a point id. -/
def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    (interactions a.id).all (fun (i, request) => decide (a.interactions[i]? = some request)) &&
    (zeros a.id).all a.zeros.contains

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

theorem interaction_at {key : OracleCircuit} {a : Air} {i : Nat} {request : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (required : (i, request) ∈ interactions a.id) :
    a.interactions[i]? = some request :=
  of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked a airMem)).1 _ required)

theorem zero_mem {key : OracleCircuit} {a : Air} {e : Swirl.Expr}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (required : e ∈ zeros a.id) : e ∈ a.zeros :=
  List.contains_iff_mem.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked a airMem)).2 _ required)

end VLean.K.Point
