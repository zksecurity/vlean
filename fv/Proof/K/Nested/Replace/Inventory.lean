import Proof.K.Nested.Shift

/-! The 36 remaining `apps.rs` providers in AIR 239 (`group-np-replace`).
The inventory records the constraints and requests used by their interpretations. -/

set_option autoImplicit false
namespace VLean.K.Nested.Replace
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (tagTests)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def member (sel bus e : Nat) (args : List Swirl.Expr)
    (zeros : List Swirl.Expr := []) (reads : List Interaction := [])
    (splits : List Split := []) : Member :=
  { selector := sel, bus, message := c e :: args, zeros,
    reads := exprRecord sel e :: reads, splits, air := 239, mult := 384 + sel }

def reject (sel bit : Nat) (value : Swirl.Expr) : List Swirl.Expr :=
  tagTests sel value bit (bit+1) ++ [on sel (c bit)]

def phBase : Member :=
  member 21 178 110 [c 83, k 0, k 1, c 86, c 119]
    [eq 21 111 (k 3), eq 21 112 (c 86), eq 21 113 (c 119)]

def phStep : Member :=
  member 22 178 89 [c 83, k 1 +ₑ c 107, c 110, c 86, c 113]
    [eq 22 90 (k 4), eq 22 91 (c 98), eq 22 92 (c 116),
      eq 22 117 (k 1), eq 22 118 (c 83 +ₑ c 107)]
    [exprRecord 22 116, need 22 178 [c 98, c 83, c 107, c 110, c 86, c 113]]
    [natural 22 83, natural 22 107]

def phBadIndex : Member :=
  member 23 178 86 [c 83, k 1 +ₑ c 107, k 0, k 0, k 0]
    ([eq 23 87 (k 4), eq 23 88 (c 95), eq 23 89 (c 110),
      eq 23 111 (k 1), eq 23 112 (c 104)] ++
      reject 23 119 (c 83 *ₑ k (-1) +ₑ c 104 +ₑ c 107 *ₑ k (-1)))
    [exprRecord 23 110] [natural 23 107]

def phBadKind : Member :=
  member 24 178 86 [c 83, k 1 +ₑ c 104, k 0, k 0, k 0]
    ([eq 24 87 (k 4), eq 24 88 (c 95), eq 24 89 (c 107)] ++
      reject 24 116 (k (-1) +ₑ c 108))
    [exprRecord 24 107] [natural 24 104]

def phZero : Member :=
  member 25 178 86 [c 83, k 0, k 0, k 0, k 0] [eq 25 87 (k 4)]

def phConstSucc : Member :=
  member 26 178 86 [c 83, k 1 +ₑ c 95, k 0, k 0, k 0] [eq 26 87 (k 3)] [] [natural 26 95]

def phOther : Member :=
  member 27 178 86 [c 83, c 95, k 0, k 0, k 0]
    (reject 27 98 (k (-3) +ₑ c 87) ++ reject 27 100 (k (-4) +ₑ c 87))

inductive Operation where
  | const (names levels holes : Nat)
  | apps (names levels base count : Nat)

def Operation.bus : Operation → Nat
  | .const .. => 180
  | .apps .. => 179

def Operation.args (op : Operation) (out : Nat) : List Swirl.Expr :=
  match op with
  | .const names us holes => [c names, c us, c holes, c out]
  | .apps names us b n => [c names, c us, c b, c n, c out]

def node (sel start : Nat) (tag : F) (fields : List Swirl.Expr := []) : List Swirl.Expr :=
  (if tag == 0 then on sel (c (start+1)) else eq sel (start+1) (k tag)) :: (fields.zipIdx (start+2)).map fun (v, i) => eq sel i v

def compound (op : Operation) (sel e out : Nat) (tag : F)
    (children : List (Nat × Nat)) (extra : List Interaction := []) : Member :=
  let proj := tag == 8
  let src := if proj then eq sel (e+1) (k tag) ::
    ((children.map (fun p => c p.1)).zipIdx (e+4)).map (fun (v, i) => eq sel i v)
    else node sel e tag (children.map (fun p => c p.1))
  let dst := if proj then [c (e+2), c (e+3)] else []
  member sel op.bus e (op.args out)
    (src ++ node sel out tag (dst ++ children.map (fun p => c p.2)))
    (exprRecord sel out :: (children.map (fun (old, new) =>
      need sel op.bus (c old :: op.args new)) ++ extra))

def leaf (op : Operation) (sel e : Nat) (tag : F) : Member :=
  member sel op.bus e (op.args e) (node sel e tag)

def literal (op : Operation) (sel e result : Nat) : Member :=
  member sel op.bus e (op.args e) (Apps.leafTests sel (e+1) result)

def findReads (sel slot names index entry pre : Nat) : List Interaction :=
  [exprRecord sel entry, need sel 8 [c names, c index, c entry],
    need sel 197 [c names, c index, c pre], need sel 46 [c slot, c pre, k 0]]

def appsHit (sel : Nat) (tag : F) : Member :=
  member sel 179 110 ((Operation.apps 141 173 83 138).args 148)
    (node sel 110 tag ++ node sel 119 3 [c 86] ++
      node sel 148 1 [c 135 +ₑ c 138, c 164] ++ node sel 164 2 [c 128] ++
      [on sel (c 129)])
    ([need sel 178 [c 110, c 83, c 138, k 1, c 86, c 173]] ++
      findReads sel 86 141 135 119 157 ++ [exprRecord sel 148, exprRecord sel 164,
        LevelNorm.level sel 128])
    [natural sel 135, natural sel 138]

def appNoPh := compound (.apps 134 150 101 131) 29 104 141 4 [(113,122), (83,92)]
  [need 29 178 [c 104, c 101, c 131, k 0, k 0, k 0]]
def appLevels := compound (.apps 158 174 101 155) 30 128 165 4 [(137,146), (83,92)]
  [need 30 178 [c 128, c 101, c 155, k 1, c 104, c 180], need 30 218 [c 180, c 174]]
def appMember := compound (.apps 158 174 101 155) 31 128 165 4 [(137,146), (83,92)]
  [need 31 178 [c 128, c 101, c 155, k 1, c 104, c 174], need 31 46 [c 104, c 158, k 0]]
def constNoPh : Member := member 33 179 86 ((Operation.apps 98 105 83 95).args 86)
  (node 33 86 3) [need 33 178 [c 86, c 83, c 95, k 0, k 0, k 0]]
def constLevels : Member := member 34 179 110 ((Operation.apps 122 129 83 119).args 110)
  (node 34 110 3) [need 34 178 [c 110, c 83, c 119, k 1, c 86, c 135], need 34 218 [c 135, c 129]]
def constMember : Member := member 35 179 110 ((Operation.apps 122 129 83 119).args 110)
  (node 35 110 3) [need 35 178 [c 110, c 83, c 119, k 1, c 86, c 129], need 35 46 [c 86, c 122, k 0]]

def absHit : Member :=
  member 48 180 107 ((Operation.const 132 158 125).args 139)
    (node 48 107 3 [c 83, c 158] ++ node 48 116 3 [c 83])
    (findReads 48 83 132 155 116 148 ++ [arrayRecord 48 125, need 48 8 [c 125, c 155, c 139]])
    [⟨c 48, k (-1) +ₑ c 129 +ₑ c 155 *ₑ k (-1), 164, 165⟩, natural 48 155]

def absRange : Member :=
  member 49 180 107 ((Operation.const 132 149 125).args 107)
    (node 49 107 3 [c 83, c 149] ++ node 49 116 3 [c 83])
    (findReads 49 83 132 146 116 139 ++ [arrayRecord 49 125])
    [⟨c 49, c 129 *ₑ k (-1) +ₑ c 146, 155, 156⟩]

def absMember : Member :=
  member 50 180 107 ((Operation.const 123 130 116).args 107)
    (node 50 107 3 [c 83, c 130]) [need 50 46 [c 83, c 123, k 0]]

def absLevels : Member :=
  member 51 180 83 ((Operation.const 99 106 92).args 83)
    (node 51 83 3 ++ [eq 51 86 (c 112)]) [need 51 218 [c 112, c 106]]

def phMembers : List Member :=
  [phBase, phStep, phBadIndex, phBadKind, phZero, phConstSucc, phOther]
def appsMembers : List Member :=
  [appsHit 28 4, appNoPh, appLevels, appMember, appsHit 32 3, constNoPh, constLevels, constMember,
    compound (.apps 116 150 83 113) 36 104 123 5 [(132,141), (86,95)],
    compound (.apps 116 150 83 113) 37 104 123 6 [(132,141), (86,95)],
    compound (.apps 116 150 83 113) 38 104 123 7 [(132,141), (156,165), (86,95)],
    compound (.apps 98 132 83 95) 39 86 105 8 [(114,123)],
    leaf (.apps 98 105 83 95) 40 86 0, leaf (.apps 98 105 83 95) 41 86 1,
    leaf (.apps 98 105 83 95) 42 86 2, literal (.apps 98 105 83 95) 43 86 111]
def constMembers : List Member :=
  [leaf (.const 99 106 92) 44 83 0, leaf (.const 99 106 92) 45 83 1,
    leaf (.const 99 106 92) 46 83 2, literal (.const 99 106 92) 47 83 112,
    absHit, absRange, absMember, absLevels,
    compound (.const 135 151 128) 52 101 142 4 [(110,119), (83,92)],
    compound (.const 117 151 110) 53 101 124 5 [(133,142), (83,92)],
    compound (.const 117 151 110) 54 101 124 6 [(133,142), (83,92)],
    compound (.const 117 151 110) 55 101 124 7 [(133,142), (157,166), (83,92)],
    compound (.const 99 133 92) 56 83 106 8 [(115,124)]]

def checkPh (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 178 phMembers
def checkApps (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 179 appsMembers
def checkConst (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 180 constMembers

end VLean.K.Nested.Replace
