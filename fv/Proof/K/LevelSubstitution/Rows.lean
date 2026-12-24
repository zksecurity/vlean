import Proof.K.Abstraction.Rows

/-! The simplifying substitution providers in the production K key.
The bus numbers follow `Bus` in `air.rs`. Expression providers are emitted
by `rule.rs` and the level and array providers by `rule/simplify.rs`. -/

set_option autoImplicit false
namespace VLean.K.LevelSubstitution
open Swirl Expressions Abstraction
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

def layout (air gate mult src args dst : Nat) (reqs : List Requirement)
    (sends : List Interaction) : Layout :=
  ⟨⟨air, mult, [src, args, dst], reqs⟩, gate, sends⟩

def exprSkip : Layout :=
  layout 92 0 16 1 10 1 [equalWhen 0 7 (k 0), equalWhen 0 8 (k 0)]
    [record 3 0 1 9]

def exprSort : Layout :=
  layout 93 0 39 1 33 10
    [equalWhen 0 7 (k 0), equalWhen 0 2 (k 2), equalWhen 0 3 (c 19),
      equalWhen 0 11 (k 2), equalWhen 0 12 (c 26)]
    [record 3 0 1 9, record 3 0 10 9, request 110 0 [c 19, c 33, c 26]]

def exprConst : Layout :=
  layout 94 0 61 25 43 34
    [equalWhen 0 31 (k 0), equalWhen 0 26 (k 3), equalWhen 0 27 (c 1),
      equalWhen 0 28 (c 49), equalWhen 0 35 (k 3), equalWhen 0 36 (c 1),
      equalWhen 0 37 (c 55)]
    [record 3 0 25 9, record 3 0 34 9, request 111 0 [c 49, c 43, c 55]]

inductive Binary where
  | app | lam | pi

def Binary.air : Binary → Nat
  | .app => 95
  | .lam => 96
  | .pi => 97

def Binary.tag : Binary → F
  | .app => 4
  | .lam => 5
  | .pi => 6

def Binary.source : Binary → Nat
  | .app => 19
  | .lam | .pi => 37

def Binary.left : Binary → Nat
  | .app => 37
  | .lam | .pi => 1

def Binary.right : Binary → Nat
  | .app => 1
  | .lam | .pi => 19

def Binary.layout (form : Binary) : Layout :=
  let s := form.source
  let t := s + 9
  let x := form.left
  let y := form.right
  LevelSubstitution.layout form.air 0 61 s 55 t
    [equalWhen 0 (s + 6) (k 0), equalWhen 0 (s + 1) (k form.tag),
      equalWhen 0 (s + 2) (c x), equalWhen 0 (s + 3) (c y),
      equalWhen 0 (t + 1) (k form.tag), equalWhen 0 (t + 2) (c (x + 9)),
      equalWhen 0 (t + 3) (c (y + 9))]
    [record 3 0 s 9, record 3 0 t 9, request 109 0 [c x, c 55, c (x + 9)],
      request 109 0 [c y, c 55, c (y + 9)]]

def exprProj : Layout :=
  layout 209 2 81 27 48 36
    [equalWhen 2 33 (k 0), equalWhen 2 28 (k 8), equalWhen 2 29 (c 3),
      equalWhen 2 30 (c 45), equalWhen 2 31 (c 54), equalWhen 2 37 (k 8),
      equalWhen 2 38 (c 3), equalWhen 2 39 (c 45), equalWhen 2 40 (c 63)]
    [record 3 2 27 9, record 3 2 36 9, request 109 2 [c 54, c 48, c 63]]

def exprLet : Layout :=
  layout 210 2 90 39 57 48
    [equalWhen 2 45 (k 0), equalWhen 2 40 (k 7), equalWhen 2 41 (c 3),
      equalWhen 2 42 (c 63), equalWhen 2 43 (c 21), equalWhen 2 49 (k 7),
      equalWhen 2 50 (c 12), equalWhen 2 51 (c 72), equalWhen 2 52 (c 30)]
    [record 3 2 39 9, record 3 2 48 9, request 109 2 [c 3, c 57, c 12],
      request 109 2 [c 63, c 57, c 72], request 109 2 [c 21, c 57, c 30]]

def exprLayouts : List Layout :=
  [exprSkip, exprSort, exprConst, Binary.layout .app, Binary.layout .lam, Binary.layout .pi,
    exprProj, exprLet]

def levelSkip : Layout :=
  layout 98 0 14 1 8 1 [equalWhen 0 5 (k 0)] [record 4 0 1 7]

def levelParam : Layout :=
  layout 99 0 24 4 18 11 [equalWhen 0 5 (k 1), equalWhen 0 6 (c 1)]
    [record 4 0 4 7, request 9 0 [c 18, c 1, c 11]]

def levelSucc : Layout :=
  layout 100 0 35 15 29 22
    [equalWhen 0 16 (k 2), equalWhen 0 17 (c 1), equalWhen 0 23 (k 2), equalWhen 0 24 (c 8)]
    [record 4 0 15 7, record 4 0 22 7, request 110 0 [c 1, c 29, c 8]]

def levelJoin (imax : Bool) : Layout :=
  layout (if imax then 102 else 101) 0 51 29 43 36
    [equalWhen 0 30 (k (if imax then 4 else 3)), equalWhen 0 31 (c 1),
      equalWhen 0 32 (c 15), .split (c 0) (k (-1) +ₑ c 33) 49 50]
    [record 4 0 29 7, request 110 0 [c 1, c 43, c 8], request 110 0 [c 15, c 43, c 22],
      request (if imax then 114 else 113) 0 [c 8, c 22, c 36]]

def levelLayouts : List Layout := [levelSkip, levelParam, levelSucc, levelJoin false, levelJoin true]

def arrayNil : Layout :=
  layout 103 0 19 7 1 13 [equalWhen 0 8 (k 0), equalWhen 0 14 (k 0)]
    [record 6 0 7 6, record 6 0 13 6]

def arraySnoc : Layout :=
  layout 104 0 45 33 27 39
    [equalWhen 0 34 (k 1), equalWhen 0 35 (c 1), equalWhen 0 36 (c 13),
      equalWhen 0 40 (k 1), equalWhen 0 41 (c 7), equalWhen 0 42 (c 20)]
    [record 6 0 33 6, record 6 0 39 6, request 111 0 [c 1, c 27, c 7],
      request 110 0 [c 13, c 27, c 20]]

def arrayLayouts : List Layout := [arrayNil, arraySnoc]

def checkInventory (key : OracleCircuit) : Bool :=
  checkBus key 109 exprLayouts && checkBus key 110 levelLayouts &&
    checkBus key 111 arrayLayouts && Arrays.checkGet key && Levels.checkAir key

#guard Generated.candidateCircuit.any checkInventory

end VLean.K.LevelSubstitution
