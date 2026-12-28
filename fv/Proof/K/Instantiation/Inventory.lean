import Proof.K.Stores.Inventory

/-! The Inst providers of the exported K circuit, on bus 10.
Rust: `crates/vlean-circuit/src/air.rs` numbers `Bus` in declaration order,
so `Bus::Inst` is 10, `Bus::Get` is 8, `Bus::ExprArray` is 5 and `Bus::Expr`
is 3. The rows are `Rule::expr_substitution("inst", form)` in
`crates/vlean-circuit/src/rule.rs`. Nine forms have standalone AIRs. The
projection and let forms are member 0 of the grouped AIRs 209 and 210, whose
selector is also column 0. Each layout lists one row of
`Spec/Rules/Substitution.lean`. -/

set_option autoImplicit false
namespace VLean.K.Instantiation
open Swirl
local notation "c" => Swirl.Expr.cur
local notation "num" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- One field of the constructor opened on a recursive row. -/
inductive Arg where
  /-- An Inst premise from `input` to `output`, at the successor cutoff under a binder. -/
  | recurse (input output : Nat) (binder : Bool)
  /-- The same expression in both openings. Its own record starts at `start`,
  and the two columns after that record split `k - lbr`. -/
  | kept (col start : Nat)
  /-- The same scalar in both openings. -/
  | fixed (col : Nat)
  /-- The constructor has no such field. -/
  | none
  deriving DecidableEq

/-- Both parent openings of a recursive row. The records of the source and
of the result start at `source` and `target`, each with the tag first. -/
structure Node where
  tag : Nat
  source : Nat
  target : Nat
  x : Arg
  y : Arg
  z : Arg
  deriving DecidableEq

inductive Body where
  /-- inst-skip. The record of the expression starts at `start` and the
  array record at `array`. The two columns after the array record split `k - lbr`. -/
  | skip (start array : Nat)
  /-- inst-var. The variable index is `index`. The columns at `limbs` split
  `i - k`, and the next two split `len - 1 - (i - k)`. -/
  | var (start index array limbs : Nat)
  | node (n : Node)
  deriving DecidableEq

/-- A provider with message `[e, s, k, out]` and multiplicity column `mult`.
The cutoff column is followed by its two range limbs. -/
structure Rule where
  air : Nat
  grouped : Bool
  mult : Nat
  e : Nat
  s : Nat
  k : Nat
  out : Nat
  body : Body
  deriving DecidableEq

/-- In VK order: skip, var, app, lam, pi, app-skip-fn, app-skip-arg,
lam-skip-domain, pi-skip-domain, proj and let. -/
def rules : List Rule := [
  ⟨107, false, 22, 1, 13, 10, 1, .skip 2 14⟩,
  ⟨108, false, 36, 1, 16, 13, 23, .var 2 10 17 32⟩,
  ⟨112, false, 27, 3, 10, 7, 4, .node ⟨4, 11, 19, .recurse 5 6 false, .recurse 1 2 false, .none⟩⟩,
  ⟨113, false, 27, 5, 10, 7, 6, .node ⟨5, 11, 19, .recurse 1 2 false, .recurse 3 4 true, .none⟩⟩,
  ⟨114, false, 27, 5, 10, 7, 6, .node ⟨6, 11, 19, .recurse 1 2 false, .recurse 3 4 true, .none⟩⟩,
  ⟨115, false, 36, 3, 9, 6, 4, .node ⟨4, 20, 28, .kept 5 10, .recurse 1 2 false, .none⟩⟩,
  ⟨116, false, 36, 2, 9, 6, 3, .node ⟨4, 20, 28, .recurse 4 5 false, .kept 1 10, .none⟩⟩,
  ⟨117, false, 36, 4, 9, 6, 5, .node ⟨5, 20, 28, .kept 1 10, .recurse 2 3 true, .none⟩⟩,
  ⟨118, false, 36, 4, 9, 6, 5, .node ⟨6, 20, 28, .kept 1 10, .recurse 2 3 true, .none⟩⟩,
  ⟨209, true, 79, 27, 35, 32, 28,
    .node ⟨8, 38, 46, .fixed 3, .fixed 29, .recurse 36 37 false⟩⟩,
  ⟨210, true, 88, 7, 12, 9, 8,
    .node ⟨7, 15, 23, .recurse 3 4 false, .recurse 13 14 false, .recurse 5 6 true⟩⟩]

/-- A constraint or request of a row, with the selector in column 0.
Only these enter the proof. -/
inductive Need where
  /-- The polynomial is zero on a live row. -/
  | zero (poly : Swirl.Expr)
  /-- A 28-bit split into the range limbs at `limbs` and `limbs + 1`. -/
  | split (value : Swirl.Expr) (limbs : Nat)
  /-- A weight-one request with count column 0. -/
  | request (bus : Nat) (message : List Swirl.Expr)
  deriving DecidableEq

def Need.matches (a : Air) : Need → Bool
  | .zero poly => a.zeros.contains (c 0 *ₑ poly)
  | .split value limbs => Range.splitMatches a (c 0) value (c limbs) (c (limbs + 1))
  | .request bus message => a.interactions.contains ⟨bus, message, c 0, 1⟩

/-- The Expr record of the identifier in column `id`: tag, three fields, lbr, fvb, lpb and the axiom set. -/
def record (id start : Nat) : Need :=
  .request 3 [c id, c start, c (start + 1), c (start + 2), c (start + 3), c (start + 4),
    c (start + 5), c (start + 6), c (start + 7)]

/-- The ExprArray record of the identifier in column `id`: snoc, prefix, entry, length, lbr and fvb. -/
def arrayRecord (id start : Nat) : Need :=
  .request 5 [c id, c start, c (start + 1), c (start + 2), c (start + 3), c (start + 4),
    c (start + 5)]

/-- The checks of one field, read at columns `source` and `target` of the two openings. -/
def Arg.needs (rule : Rule) (source target : Nat) : Arg → List Need
  | .recurse input output binder =>
    [.zero (c source -ₑ c input), .zero (c target -ₑ c output),
     .request 10 [c input, c rule.s, if binder then num 1 +ₑ c rule.k else c rule.k, c output]]
  | .kept col start =>
    [.zero (c source -ₑ c col), .zero (c target -ₑ c col), record col start,
     .split (c rule.k +ₑ c (start + 4) *ₑ num (-1)) (start + 8)]
  | .fixed col => [.zero (c source -ₑ c col), .zero (c target -ₑ c col)]
  | .none => []

def Node.needs (rule : Rule) (n : Node) : List Need :=
  [record rule.e n.source, record rule.out n.target,
   .zero (c n.source -ₑ num (ofNat n.tag)), .zero (c n.target -ₑ num (ofNat n.tag))] ++
  n.x.needs rule (n.source + 1) (n.target + 1) ++
  n.y.needs rule (n.source + 2) (n.target + 2) ++
  n.z.needs rule (n.source + 3) (n.target + 3)

def Rule.needs (rule : Rule) : List Need :=
  .split (c rule.k) (rule.k + 1) ::
  match rule.body with
  | .skip start array =>
    [record rule.e start, arrayRecord rule.s array, .zero (c (array + 4)),
     .split (c rule.k +ₑ c (start + 4) *ₑ num (-1)) (array + 6)]
  | .var start index array limbs =>
    [record rule.e start, .zero (c start), .zero (c (start + 1) -ₑ c index),
     arrayRecord rule.s array, .zero (c (array + 4)),
     .split (c index +ₑ c rule.k *ₑ num (-1)) limbs,
     .split (num (-1) +ₑ c (array + 3) +ₑ c index *ₑ num (-1) +ₑ c rule.k) (limbs + 2),
     .request 8 [c rule.s, c index +ₑ c rule.k *ₑ num (-1), c rule.out]]
  | .node n => n.needs rule

def Rule.provider (rule : Rule) : Interaction :=
  ⟨10, [c rule.e, c rule.s, c rule.k, c rule.out], .neg (c rule.mult), 0⟩

/-- `Spec::provide` forces a zero multiplicity off the selector. A group
writes the complement of its member selector as a subtraction. -/
def Rule.off (rule : Rule) : Swirl.Expr :=
  if rule.grouped then (num 1 -ₑ c 0) *ₑ c rule.mult else Stores.off rule.mult

def Rule.checkRow (rule : Rule) (a : Air) : Bool :=
  a.interactions.contains rule.provider && a.zeros.contains rule.off &&
  rule.needs.all (Need.matches a)

/-- Each interaction on bus 10 is a weight-one request with a bit count or
one of the eleven providers at its AIR. Each provider AIR has its listed row. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a =>
    a.interactions.all fun i => i.bus != 10 ||
      (if i.weight == 1 then Range.requestCountBit a.zeros i.count
       else rules.any fun rule => a.id == rule.air && i == rule.provider)) &&
  rules.all fun rule => (key.circuit.airs[rule.air]?).any rule.checkRow

theorem inventory_at {key : OracleCircuit} {a : Air} {i : Interaction}
    (checked : checkInventory key = true)
    (airMem : a ∈ key.circuit.airs) (registered : i ∈ a.interactions) (bus : i.bus = 10) :
    Range.requestCountBit a.zeros i.count = true ∨
      ∃ rule ∈ rules, a.id = rule.air ∧ i = rule.provider := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem)
    i registered
  simp only [bus, bne_self_eq_false, Bool.false_or] at h
  split at h
  · exact .inl h
  · obtain ⟨rule, listed, hr⟩ := List.any_eq_true.mp h
    exact .inr ⟨rule, listed, by simpa only [Bool.and_eq_true, beq_iff_eq] using hr⟩

theorem row_inventory {key : OracleCircuit} {rule : Rule} {a : Air}
    (checked : checkInventory key = true) (listed : rule ∈ rules)
    (airAt : key.circuit.airs[rule.air]? = some a) :
    rule.provider ∈ a.interactions ∧ rule.off ∈ a.zeros ∧
      ∀ need ∈ rule.needs, need.matches a = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 rule listed
  simp only [airAt, Option.any_some, Rule.checkRow, Bool.and_eq_true, List.contains_iff_mem,
    List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end VLean.K.Instantiation
