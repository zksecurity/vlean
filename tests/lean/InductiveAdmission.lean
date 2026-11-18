mutual
  inductive LeftTree where
    | leaf : LeftTree
    | branch : (Nat → RightTree) → LeftTree
  inductive RightTree where
    | branch : LeftTree → RightTree
end

inductive SmallChoice : Prop where
  | left : SmallChoice
  | right : SmallChoice

def eliminateEmpty : (motive : Empty → Sort u) → (x : Empty) → motive x := @Empty.rec

inductive Chain : Type u where
  | start : Chain
  | left : Chain → Chain
  | right : Chain → Chain

inductive PropCycle : Prop where
  | step : PropCycle → PropCycle

structure NatBox where
  value : Nat

structure UniverseBox : Type (u + 1) where
  carrier : Type u

inductive IndexedField (A : Type u) : A → Prop where
  | intro (a : A) : IndexedField A a

inductive BranchPair (A : Type u) where
  | node (tag : A) (left : BranchPair A) (right : A → BranchPair A) : BranchPair A

inductive FamilyEmpty (A : Type u) : A → Type u

inductive VecLike (A : Type u) : Nat → Type u where
  | nil : VecLike A Nat.zero
  | cons (n : Nat) : A → VecLike A n → VecLike A (Nat.succ n)

mutual
  inductive LeftIndex (A : Type u) : A → Type u where
    | start (a : A) : LeftIndex A a
    | step (a : A) : RightIndex A → LeftIndex A a
  inductive RightIndex (A : Type u) : Type u where
    | step (a : A) : LeftIndex A a → RightIndex A
end

mutual
  inductive LeftProp : Prop where
    | step : RightProp → LeftProp
  inductive RightProp : Prop where
    | step : LeftProp → RightProp
end

mutual
  inductive MaxLeft (A : Type u) (B : Type v) : Type (max u v) where
    | turn : MaxRight A B → MaxLeft A B
  inductive MaxRight (A : Type u) (B : Type v) : Type (max v u) where
    | turn : MaxLeft A B → MaxRight A B
end

def UniverseAlias.{v} : Type (v + 1) := Type v

section
set_option genSizeOf false
mutual
  inductive ConvLeft (A : Type u) : Type u where
    | turn : ConvRight A → ConvLeft A
  inductive ConvRight (A : UniverseAlias.{u}) : Type u where
    | turn : ConvLeft A → ConvRight A
end
end

def Shape (A : Type u) := A → Type u

inductive ReducedShape (A : Type u) : Shape A where
  | mk (a : A) : ReducedShape A a

def Returns (A : Type u) (B : Type v) := A → B

set_option genSizeOf false in
inductive ReducedField (A : Type u) where
  | next : Returns A (ReducedField A) → ReducedField A

def Ignores (_ : Type u) := Nat

set_option genSizeOf false in
inductive ErasedField where
  | mk : Ignores ErasedField → ErasedField

axiom LeftDependency : Type
axiom RightDependency : Type

section
set_option genSizeOf false
mutual
  inductive AxiomLeft where
    | step : LeftDependency → AxiomRight → AxiomLeft
  inductive AxiomRight where
    | step : RightDependency → AxiomLeft → AxiomRight
end
end
set_option genSizeOf false in
inductive AnnotatedField (A : Type u) where
  | mk (a : A) (b : A := a) : AnnotatedField A

set_option genSizeOf false in
inductive AnnotatedRec (A : Type u) where
  | step (a : A) (f : optParam A a → AnnotatedRec A) : AnnotatedRec A

def AnnotationShape (A : Type u) (a : A) := optParam A a → Type u
set_option genSizeOf false in
inductive AnnotatedIndex (A : Type u) (a : A) : AnnotationShape A a where
  | mk (b : A) : AnnotatedIndex A a b

def ComputedType (b : Bool) : Type :=
  Bool.rec (motive := fun _ => Type) Nat (Nat → Nat) b

def computedValue : ComputedType (let b := Bool.false; b) := Nat.zero

def ComputedFamily (A : Type u) : Type (u + 1) :=
  Bool.rec (motive := fun _ => Type (u + 1)) (A → Type u) (A → Type u) Bool.false

set_option genSizeOf false in
inductive ComputedIndex (A : Type u) : ComputedFamily A where
  | mk (a : A) : ComputedIndex A a

def ComputedList (xs : List Nat) : Type :=
  List.rec (motive := fun _ => Nat → Type) (fun _ => Nat) (fun _ _ _ _ => Nat → Nat) xs Nat.zero

def computedListValue : ComputedList (List.cons Nat.zero List.nil) := fun n => n

def TruthType (h : True) : Type :=
  True.rec (motive := fun _ => Type) Nat h

def computedTruth (h : True) : TruthType h := Nat.zero

def IdentityType (n : Nat) (h : n = n) : Type :=
  @Eq.rec Nat n (fun _ _ => Type) Nat n h

def computedIdentity (n : Nat) (h : n = n) : IdentityType n h := Nat.zero

set_option genSizeOf false in
inductive Ticket (A : Type u) where
  | issue : Ticket A

axiom TicketType (t : Ticket Nat) : Type
axiom ticketValue (t : Ticket Nat) : TicketType t

noncomputable def convertedTicketValue (t : Ticket Nat) : TicketType Ticket.issue := ticketValue t

set_option genSizeOf false in
structure Package where
  carrier : Type
  value : carrier

def packageValue (p : Package) : p.carrier := p.value

def packagedNat : Package := Package.mk Nat Nat.zero

def computedProjection : packagedNat.carrier := Nat.zero

structure ProofPackage : Prop where
  witness : True
  identity : witness = True.intro

axiom PackageType (p : Package) : Type
axiom packageWitness (p : Package) : PackageType p

noncomputable def packageEta (p : Package) : PackageType (Package.mk p.carrier p.value) :=
  packageWitness p

def FromPackage (p : Package) : Type :=
  Package.rec (motive := fun _ => Type) (fun carrier _ => carrier) p

def computedFromPackage (p : Package) : FromPackage p := p.value

set_option genSizeOf false in
inductive LiteralIndex : Nat → Type where
  | zero : LiteralIndex 0
  | large : LiteralIndex 1054321843756729394871090564765412538967380996238473162361022334156671911823450908310108273645553481556657944481829290684475583677994281592141555644828194564059

set_option genSizeOf false in
inductive StringIndex : String → Type where
  | empty : StringIndex ""
  | international : StringIndex "Lean Δ λ 漢字 😀 0123456789"
