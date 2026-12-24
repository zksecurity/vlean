import Proof.K.Expressions.Rows

/-! Exact polynomial and interaction checks for the expression AIRs. The
column numbers and expression association are those of the generated K key. -/

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Only the message, bus and count affect the emitted event. -/
inductive Requirement where
  | zero (polynomial : Swirl.Expr)
  | split (gate value : Swirl.Expr) (lo hi : Nat)
  | request (bus : Nat) (cols : List Nat) (gate : Swirl.Expr)
  deriving DecidableEq

def Requirement.matches (a : Air) : Requirement → Bool
  | .zero poly => decide (poly ∈ a.zeros)
  | .split gate value lo hi => Range.splitMatches a gate value (c lo) (c hi)
  | .request bus cols gate =>
    a.interactions.any fun it => it.bus == bus && it.message == cols.map c && it.count == gate

def kindDifference (kind : F) : Swirl.Expr :=
  if kind = 0 then c 9 else k (-kind) +ₑ c 9

/-- The gate column is the product of the live flag and the tested bit. -/
def selector (kind : F) (bit inverse gate : Nat) : List Requirement :=
  let d := kindDifference kind
  [.zero (c 0 *ₑ (d *ₑ c bit)),
   .zero (c 0 *ₑ (d *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1)))),
   .zero (c 0 *ₑ c bit -ₑ c gate)]

def common (arity : Fin 4) : List Requirement :=
  [.split (c 0) (Store.expr arity).indexExpr 7 8,
   .split (c 0) (c 13) 17 18, .split (c 0) (c 14) 19 20, .split (c 0) (c 15) 21 22]

def equalWhen (gate column : Nat) (rhs : Swirl.Expr) : Requirement :=
  .zero (c gate *ₑ if rhs = k 0 then c column else c column -ₑ rhs)

/-- The exporter folds the minus one into the arity offset. -/
def childDifference (arity child : Nat) : Swirl.Expr :=
  (k (ofNat (arity - 1)) +ₑ c 1 *ₑ k 4) +ₑ c child *ₑ k (-1)

def child (arity : Nat) (gate : Swirl.Expr) (col start lo hi : Nat) : List Requirement :=
  [.split gate (childDifference arity col) lo hi,
   .request 3 (col :: List.range' start 8) gate]

def zeroTest (gate value : Swirl.Expr) (bit inverse : Nat) : List Requirement :=
  [.zero (gate *ₑ (value *ₑ c bit)),
   .zero (gate *ₑ (value *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1))))]

/-- A maximum uses a bit, its product with the operand difference, and a
28-bit split of twice that product minus the difference. -/
def maximum (gate : Swirl.Expr) (bit product lo hi : Nat)
    (difference distance : Swirl.Expr) : List Requirement :=
  [.zero (gate *ₑ (c bit *ₑ (k (-1) +ₑ c bit))),
   .zero (c bit *ₑ difference -ₑ c product),
   .split gate distance lo hi]

/-- The two simple columns case of the maximum gadget. -/
def maximumCols (gate : Swirl.Expr) (left right bit product lo hi : Nat) : List Requirement :=
  maximum gate bit product lo hi (c left +ₑ c right *ₑ k (-1))
    (c product *ₑ k 2 +ₑ c left *ₑ k (-1) +ₑ c right)

def nullary : List Requirement :=
  selector 0 23 24 25 ++
  [.zero (c 25 -ₑ c 0), .split (c 25) (c 10) 26 27,
   equalWhen 25 13 (k 1 +ₑ c 10), equalWhen 25 14 (k 0), equalWhen 25 15 (k 0)]

def unary : List Requirement :=
  selector 2 23 24 25 ++ selector 9 52 53 54 ++ selector 10 77 78 79 ++
  [.zero ((c 25 +ₑ c 54 +ₑ c 79) -ₑ c 0),
   equalWhen 25 13 (k 0), equalWhen 25 14 (k 0), equalWhen 25 15 (c 29),
   .request 4 [10, 26, 27, 28, 29, 30, 31] (c 25),
   equalWhen 54 13 (k 0), equalWhen 54 14 (k 0), equalWhen 54 15 (k 0),
   equalWhen 79 13 (k 0), equalWhen 79 14 (k 0), equalWhen 79 15 (k 0)]

def binaryGate : Swirl.Expr := c 113 +ₑ c 116 +ₑ c 119
def binderGate : Swirl.Expr := c 116 +ₑ c 119

def binary : List Requirement :=
  selector 1 23 24 25 ++ selector 3 60 61 62 ++
  selector 4 111 112 113 ++ selector 5 114 115 116 ++ selector 6 117 118 119 ++
  child 2 (c 25) 11 30 28 29 ++ child 2 binaryGate 10 124 120 121 ++
  child 2 binaryGate 11 132 122 123 ++ zeroTest binderGate (c 136) 140 141 ++
  maximum binaryGate 143 144 145 146
    (c 128 +ₑ c 136 *ₑ k (-1) +ₑ c 142)
    (c 144 *ₑ k 2 +ₑ c 128 *ₑ k (-1) +ₑ c 136 +ₑ c 142 *ₑ k (-1)) ++
  maximumCols binaryGate 129 137 147 148 149 150 ++
  maximumCols binaryGate 130 138 151 152 153 154 ++
  [.zero ((c 25 +ₑ c 62 +ₑ c 113 +ₑ c 116 +ₑ c 119) -ₑ c 0),
   .split (c 25) (c 10) 26 27, .split (c 25) (c 10 +ₑ c 35 *ₑ k (-1)) 38 39,
   equalWhen 25 34 (k 0), equalWhen 25 13 (k 0),
   equalWhen 25 14 (k 1 +ₑ c 10), equalWhen 25 15 (c 36),
   .request 6 (11 :: List.range' 86 5) (c 62),
   equalWhen 62 13 (k 0), equalWhen 62 14 (k 0), equalWhen 62 15 (c 90),
   .zero (binderGate *ₑ (k 1 +ₑ c 140 *ₑ k (-1)) -ₑ c 142),
   .zero (binaryGate *ₑ (c 13 -ₑ (c 136 +ₑ c 142 *ₑ k (-1) +ₑ c 144))),
   .zero (binaryGate *ₑ (c 14 -ₑ (c 137 +ₑ c 148))),
   .zero (binaryGate *ₑ (c 15 -ₑ (c 138 +ₑ c 152)))]

def ternary : List Requirement :=
  selector 7 23 24 25 ++ selector 8 82 83 84 ++
  child 3 (c 25) 10 30 26 27 ++ child 3 (c 25) 11 38 28 29 ++
  child 3 (c 25) 12 48 46 47 ++ child 3 (c 84) 12 112 110 111 ++
  zeroTest (c 25) (c 52) 56 57 ++
  maximum (c 25) 58 59 60 61
    (k 1 +ₑ c 42 +ₑ c 52 *ₑ k (-1) +ₑ c 56 *ₑ k (-1))
    (k (-1) +ₑ c 59 *ₑ k 2 +ₑ c 42 *ₑ k (-1) +ₑ c 52 +ₑ c 56) ++
  maximumCols (c 25) 43 53 62 63 64 65 ++ maximumCols (c 25) 44 54 66 67 68 69 ++
  maximum (c 25) 70 71 72 73
    (k 1 +ₑ c 34 +ₑ c 52 *ₑ k (-1) +ₑ c 56 *ₑ k (-1) +ₑ c 59 *ₑ k (-1))
    (k (-1) +ₑ c 71 *ₑ k 2 +ₑ c 34 *ₑ k (-1) +ₑ c 52 +ₑ c 56 +ₑ c 59) ++
  maximum (c 25) 74 75 76 77
    (c 35 +ₑ c 53 *ₑ k (-1) +ₑ c 63 *ₑ k (-1))
    (c 75 *ₑ k 2 +ₑ c 35 *ₑ k (-1) +ₑ c 53 +ₑ c 63) ++
  maximum (c 25) 78 79 80 81
    (c 36 +ₑ c 54 *ₑ k (-1) +ₑ c 67 *ₑ k (-1))
    (c 79 *ₑ k 2 +ₑ c 36 *ₑ k (-1) +ₑ c 54 +ₑ c 67) ++
  [.zero ((c 25 +ₑ c 84) -ₑ c 0),
   equalWhen 84 13 (c 116), equalWhen 84 14 (c 117), equalWhen 84 15 (c 118),
   .zero (c 25 *ₑ (c 13 -ₑ (k (-1) +ₑ c 52 +ₑ c 56 +ₑ c 59 +ₑ c 71))),
   .zero (c 25 *ₑ (c 14 -ₑ (c 53 +ₑ c 63 +ₑ c 75))),
   .zero (c 25 *ₑ (c 15 -ₑ (c 54 +ₑ c 67 +ₑ c 79)))]

def requirements (arity : Fin 4) : List Requirement :=
  common arity ++
    match arity.val with
    | 0 => nullary
    | 1 => unary
    | 2 => binary
    | _ => ternary

def checkInventory (key : OracleCircuit) : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all fun arity =>
    (key.circuit.airs[(Store.expr arity).air]?).any fun a =>
      (requirements arity).all (Requirement.matches a)

/-- Guarded facts about one evaluated row. -/
structure Checked (events : List Event) (reqs : List Requirement) (r : Frame) : Prop where
  live : cell r.cur 0 = 1
  zero : ∀ poly, .zero poly ∈ reqs → ∀ params : Array F,
    total params r poly = 0
  split : ∀ gate value lo hi, .split gate value lo hi ∈ reqs →
    ∀ params : Array F, total params r gate = 1 → (total params r value).val < 2 ^ 28
  request : ∀ bus cols gate, .request bus cols gate ∈ reqs →
    ∀ params : Array F, total params r gate = 1 →
      ((bus, cols.map (cell r.cur)), (1 : F)) ∈ events

abbrev CheckedRow (events : List Event) (arity : Fin 4) (r : Frame) :=
  Checked events (requirements arity) r

/-- The checked expressions used here are all in literal and current-row columns. -/
def currentOnly : Swirl.Expr → Bool
  | .lit _ | .cur _ => true
  | .add a b | .sub a b | .mul a b => currentOnly a && currentOnly b
  | .neg a => currentOnly a
  | _ => false

theorem currentOnly_total {poly : Swirl.Expr} (h : currentOnly poly = true)
    (a b : Array F) (r s : Frame) (eq : r.cur = s.cur) : total a r poly = total b s poly := by
  induction poly <;> simp_all [currentOnly, total, Bool.and_eq_true]

def Requirement.current : Requirement → Bool
  | .zero poly => currentOnly poly
  | .split gate value .. => currentOnly gate && currentOnly value
  | .request _ _ gate => currentOnly gate

private theorem requirements_current (arity : Fin 4) :
    (requirements arity).all Requirement.current = true := by
  fin_cases arity <;> decide

theorem Checked.of_row {a : Air} {params : Array F} {r target : Frame}
    {out events : List Event} {reqs : List Requirement}
    (bounds : Range.LookupBounds events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur 0 = 1)
    (currentRows : reqs.all Requirement.current = true)
    (sites : reqs.all (Requirement.matches a) = true) (same : target.cur = r.cur) :
    Checked events reqs target := by
  have current {req : Requirement} (h : req ∈ reqs) :=
    List.all_eq_true.mp currentRows req h
  refine ⟨same.symm ▸ live, ?_, ?_, ?_⟩
  · intro poly mem p
    rw [currentOnly_total (current mem) p params target r same]
    exact (row_total accepted).1 _ (of_decide_eq_true (List.all_eq_true.mp sites _ mem))
  · intro gate value lo hi mem p active
    have cur := current mem
    simp only [Requirement.current, Bool.and_eq_true] at cur
    rw [currentOnly_total cur.2 p params target r same]
    rw [currentOnly_total cur.1 p params target r same] at active
    exact (Range.split_of_row bounds accepted included
      (List.all_eq_true.mp sites _ mem) active).2
  · intro bus cols gate mem p active
    have matchOK := List.all_eq_true.mp sites _ mem
    obtain ⟨it, registered, hit⟩ := List.any_eq_true.mp matchOK
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    rw [currentOnly_total (current mem) p params target r same] at active
    have sent := included _ (L.row_emit accepted registered)
    simp only [emit, hit.1.1, hit.1.2, hit.2, active, List.map_map,
      Function.comp_def, total] at sent
    rw [← same] at sent
    exact sent

theorem Batch.checkedStore {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {store : Store} {reqs : List Requirement} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events)
    (currentRows : reqs.all Requirement.current = true)
    (inv : (key.circuit.airs[store.air]?).any (fun a => reqs.all (Requirement.matches a)) = true)
    (found : ReadAt traces store trace j id fields) :
    Checked events reqs (frameAt trace #[] j) := by
  cases airAt : key.circuit.airs[store.air]? with
  | none => simp [airAt] at inv
  | some a =>
    have sites : reqs.all (Requirement.matches a) = true := by
      simpa only [airAt, Option.any_some] using inv
    have entry : (key.circuit.airs.zip traces)[store.air]? = some (a, some trace) := by
      simp [List.zip_eq_zipWith, List.getElem?_zipWith, airAt, found.traceAt]
    obtain ⟨_, _, tables⟩ := evaluate_table_facts _ _ _ _ _ _ batch.evaluation
    obtain ⟨_, _, pv, _, _, _, pvAt, _, _⟩ := tables _ _ _ entry
    obtain ⟨out, accepted, included⟩ :=
      Range.evaluated_row batch.evaluation airAt found.traceAt pvAt found.inBounds
    exact .of_row batch.bounds accepted included found.live currentRows sites rfl

theorem Batch.checkedRow {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arity : Fin 4} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (found : ReadAt traces (.expr arity) trace j id fields) :
    CheckedRow events arity (frameAt trace #[] j) := by
  have inv := List.all_eq_true.mp checked arity (by fin_cases arity <;> decide)
  exact batch.checkedStore (requirements_current arity) inv found

theorem Checked.zeroAt {events : List Event} {reqs : List Requirement} {r : Frame}
    (h : Checked events reqs r) {poly : Swirl.Expr}
    (mem : .zero poly ∈ reqs) : total #[] r poly = 0 := h.zero poly mem #[]

theorem Checked.splitAt {events : List Event} {reqs : List Requirement} {r : Frame}
    (h : Checked events reqs r) {gate value : Swirl.Expr} {lo hi : Nat}
    (mem : .split gate value lo hi ∈ reqs) (active : total #[] r gate = 1) :
    (total #[] r value).val < 2 ^ 28 := h.split gate value lo hi mem #[] active

theorem Checked.requestAt {events : List Event} {reqs : List Requirement} {r : Frame}
    (h : Checked events reqs r) {bus : Nat} {cols : List Nat} {gate : Swirl.Expr}
    (mem : .request bus cols gate ∈ reqs) (active : total #[] r gate = 1) :
    ((bus, cols.map (cell r.cur)), (1 : F)) ∈ events := h.request bus cols gate mem #[] active

theorem CheckedRow.selectorAt {events : List Event} {arity : Fin 4} {r : Frame}
    (h : CheckedRow events arity r) {kind : F} {bit inverse gate : Nat}
    (mem : ∀ req ∈ selector kind bit inverse gate, req ∈ requirements arity) :
    (cell r.cur 9 = kind → cell r.cur gate = 1) ∧
    (cell r.cur 9 ≠ kind → cell r.cur gate = 0) := by
  let d := kindDifference kind
  have test := h.zeroAt (mem (.zero (c 0 *ₑ (d *ₑ c bit))) (by simp [selector, d]))
  have inv := h.zeroAt (mem (.zero (c 0 *ₑ (d *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1)))))
    (by simp [selector, d]))
  have gated := h.zeroAt (mem (.zero (c 0 *ₑ c bit -ₑ c gate)) (by simp [selector]))
  simp only [total, h.live, Fin.one_mul] at test inv gated
  have equal : total #[] r d = -kind + cell r.cur 9 := by
    by_cases zero : kind = 0 <;> simp [d, kindDifference, zero, total]
  rw [equal] at test inv
  constructor
  · intro eq
    rw [eq] at inv
    grind
  · intro ne
    have nz : -kind + cell r.cur 9 ≠ 0 := by grind
    have zb := (babyBear_mul_eq_zero _ _).mp test |>.resolve_left nz
    grind

theorem CheckedRow.attributesBound {events : List Event} {arity : Fin 4} {r : Frame}
    (h : CheckedRow events arity r) :
    (cell r.cur 13).val < 2 ^ 28 ∧ (cell r.cur 14).val < 2 ^ 28 ∧
    (cell r.cur 15).val < 2 ^ 28 := by
  exact ⟨h.splitAt (gate := c 0) (value := c 13) (lo := 17) (hi := 18)
      (by simp [requirements, common]) h.live,
    h.splitAt (gate := c 0) (value := c 14) (lo := 19) (hi := 20)
      (by simp [requirements, common]) h.live,
    h.splitAt (gate := c 0) (value := c 15) (lo := 21) (hi := 22)
      (by simp [requirements, common]) h.live⟩

end VLean.K.Expressions
