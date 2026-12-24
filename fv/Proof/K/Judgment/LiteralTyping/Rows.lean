import Proof.K.Judgment.Constants.DeclarationRanks

/-! The four standalone literal typing AIRs from `Rule::typing` with the forms
`"nat"` and `"string"`, including `Rule::implicit_pin` and `Rule::literal_member`
in vlean-circuit. Each pinned declaration has a slot record, an Address request
for one signed setup digest and a ConstType premise at a smaller rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.LiteralTyping
open Swirl Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The positive limbs of the signed setup digest starting at a parameter. -/
def pinned (start : Nat) : List Swirl.Expr :=
  (List.range 8).map fun i => .param (start + 2 * i)

/-- One pinned declaration of a literal row: the first column of its slot
record, the first parameter of its address, and the arity, type column and
rank column of its ConstType premise. -/
structure Member where
  slot : Nat
  pin : Nat
  arity : F
  ty : Nat
  rank : Nat
  deriving DecidableEq

def Member.address (m : Member) : Interaction :=
  ⟨28, c m.slot :: pinned m.pin, c 0, 1⟩

def Member.premise (m : Member) : Interaction :=
  ⟨24, [c m.slot, k m.arity, c m.ty, c m.rank], c 0, 1⟩

def Member.reads (m : Member) (parent : Nat) : List Requirement :=
  [.request 7 (List.range' m.slot 24) (c 0), Rule.smaller parent m.rank]

def Member.inst (m : Member) : List Interaction := [m.address, m.premise]

/-- The columns of a literal typing AIR. The subject is the literal with the
given constructor. The result in column 1 is the first pinned constant applied
to the nil level array. Each row lists its further unit requests. -/
structure Shape where
  subject : Nat
  kind : F
  levels : Nat
  rank : Nat
  extra : List Requirement
  constant : Member
  support : List Member

def Shape.members (s : Shape) : List Member := s.constant :: s.support

def Shape.layout (s : Shape) (air : Nat) : Rule.Layout where
  air := air
  left := s.subject
  right := 1
  rank := s.rank
  reads := [equalWhen 0 (s.subject + 1) (k s.kind), equalWhen 0 2 (k 3),
    equalWhen 0 3 (c s.constant.slot), equalWhen 0 4 (c s.levels),
    .request 6 (List.range' s.levels 6) (c 0), equalWhen 0 (s.levels + 1) (k 0)] ++
    s.extra ++ s.members.flatMap (·.reads s.rank)
  inst := s.members.flatMap Member.inst

def natType : Member := ⟨10, 528, 0, 91, 121⟩
def natZero : Member := ⟨67, 560, 0, 70, 134⟩
def natSucc : Member := ⟨43, 592, 0, 46, 147⟩

/-- AIRs 135 and 145. The NatBounded request is on bus 102. -/
def natShape : Shape :=
  ⟨34, 9, 100, 106, [.request 102 [34] (c 0)], natType, [natZero, natSucc]⟩

def stringType : Member := ⟨10, 688, 0, 187, 217⟩
def stringZero : Member := ⟨139, 560, 0, 142, 230⟩
def stringSucc : Member := ⟨115, 592, 0, 118, 243⟩
def stringOfList : Member := ⟨163, 720, 0, 166, 256⟩
def stringListNil : Member := ⟨91, 816, 1, 94, 269⟩
def stringListCons : Member := ⟨67, 848, 1, 70, 282⟩
def stringCharOfNat : Member := ⟨34, 784, 0, 37, 295⟩

/-- AIRs 134 and 144. The LiteralValid request is on bus 94. The Lean rule
has no premise for it. -/
def stringShape : Shape :=
  ⟨58, 10, 196, 202, [.request 94 [58] (c 0)], stringType,
    [stringZero, stringSucc, stringOfList, stringListNil, stringListCons, stringCharOfNat]⟩

def Shape.route (s : Shape) (air register bus multiplicity : Nat) : Route :=
  ⟨air, register, bus, [c s.subject, c 1, c s.rank], multiplicity, .standalone 0⟩

def Shape.matches (s : Shape) (key : OracleCircuit) (air register bus multiplicity : Nat) : Bool :=
  (s.layout air).matches key &&
  (key.circuit.airs[air]?).any fun a =>
    decide (a.interactions[register]? = some (s.route air register bus multiplicity).provider)

def checkInventory (key : OracleCircuit) : Bool :=
  stringShape.matches key 134 51 18 298 && natShape.matches key 135 27 18 150 &&
  stringShape.matches key 144 51 19 298 && natShape.matches key 145 27 19 150

#guard Generated.candidateCircuit.any checkInventory

-- The generated labels of the candidate digests at the eight pins.
#guard [528, 560, 592, 688, 720, 784, 816, 848].map
    (fun start => (Generated.candidateDigests[start / 16]?).map Prod.fst) =
  ["reserved address Nat", "reserved address Nat.zero", "reserved address Nat.succ",
    "reserved address String", "reserved address String.ofList", "reserved address Char.ofNat",
    "reserved address List.nil", "reserved address List.cons"].map some

end VLean.K.Judgment.LiteralTyping
