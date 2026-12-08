/-
Sixteen arithmetic rows for little-endian lists of 24-bit limbs, with prefix lengths and carries.
Rust: rule/natural.rs Rule::natural_addition and Rule::natural_logic; rule/product.rs
Rule::natural_product and Rule::multiply_limb; rule/power.rs Rule::natural_power;
rule/shift.rs Rule::natural_shift; literal.rs digit lookups.
Inspected at commit e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845.
Each limb is in range. Missing limbs read as zero and flags are Boolean. The helper
equations work even with leading zero limbs. Lean leaves indices and literal sizes
unbounded where the circuit range-checks natural fields and the literal word count.
All limb-helper rows are here. NatLiteral handles canonical operands. JudgmentRules
contains their consuming rules. The internal core soundness proof uses their decoded
arithmetic laws. Literal successor and packing use NatAdd in covered histories.
Binary primitive reductions and their delta fallbacks use authenticated
definitions. The unconditional covered fragment includes the six structural
Nat operations and shift-left. The separate arithmetic acceptance theorem
also includes the seven remaining operations.
-/
set_option autoImplicit false

namespace VLean.Core.Arithmetic

abbrev base : Nat := 16777216

abbrev Digits := List (Fin base)

def digit (xs : Digits) (i : Nat) : Nat := (xs[i]?.getD 0).val

def decode : Digits → Nat
  | [] => 0
  | x :: xs => x.val + base * decode xs

-- rule/natural.rs Rule::natural_addition
inductive NatAdd (a b sum : Digits) : Nat → Bool → Prop where
  -- rule/natural.rs Rule::natural_addition(nil = true)
  | nat_add_nil : NatAdd a b sum 0 false
  -- rule/natural.rs Rule::natural_addition(nil = false)
  | nat_add_snoc (i : Nat) (carry next : Bool) (prior : NatAdd a b sum i carry)
      (step : digit a i + digit b i + carry.toNat = digit sum i + next.toNat * base) :
      NatAdd a b sum (i + 1) next

-- rule/product.rs Rule::multiply_limb: the split product avoids a 48-bit field equation.
def MultiplyLimb (da db dv u carry next : Nat) : Prop :=
  ∃ (al ah bl bh lo hi bridge : Nat),
    al < 4096 ∧ ah < 4096 ∧ bl < 4096 ∧ bh < 4096 ∧ lo < 4096 ∧
    hi < 8192 ∧ bridge < 4 ∧ carry < base ∧ next < base ∧
    da = al + ah * 4096 ∧ db = bl + bh * 4096 ∧
    al * bh + ah * bl = lo + hi * 4096 ∧
    u + carry + al * bl + lo * 4096 = dv + bridge * base ∧ next = ah * bh + hi + bridge

inductive NatProductInner (b u v : Digits) (da : Nat) : Nat → Nat → Prop where
  -- rule/product.rs Rule::natural_product("product-inner-start")
  | nat_product_inner_start (bounded : da < base) : NatProductInner b u v da 0 0
  -- rule/product.rs Rule::natural_product("product-inner-step")
  | nat_product_inner_step (j carry next : Nat) (bounded : da < base)
      (prior : NatProductInner b u v da j carry)
      (limb : MultiplyLimb da (digit b j) (digit v j)
        (if j = 0 then 0 else digit u (j - 1)) carry next) :
      NatProductInner b u v da (j + 1) next

inductive NatProductPrefix (a b : Digits) : Nat → Digits → Prop where
  -- rule/product.rs Rule::natural_product("product-start")
  | nat_product_start (v : Digits) (i : Nat) (atEnd : i = a.length) (empty : v.length = 0) :
      NatProductPrefix a b i v
  -- rule/product.rs Rule::natural_product("product-step")
  | nat_product_step (u v : Digits) (i : Nat) (present : i < a.length)
      (prior : NatProductPrefix a b (i + 1) u)
      (inner : NatProductInner b u v (digit a i) (max (max (u.length + 1) b.length) v.length) 0) :
      NatProductPrefix a b i v

inductive NatProduct (a b v : Digits) : Prop where
  -- rule/product.rs Rule::natural_product("product-small")
  | nat_product_small (oneA : a.length ≤ 1) (oneB : b.length ≤ 1) (oneV : v.length ≤ 1)
      (limb : MultiplyLimb (digit a 0) (digit b 0) (digit v 0) 0 0 0) : NatProduct a b v
  -- rule/product.rs Rule::natural_product("product-complete")
  | nat_product_complete (swap : Bool)
      (forward : swap = false → NatProductPrefix a b 0 v)
      (backward : swap = true → NatProductPrefix b a 0 v) : NatProduct a b v

-- rule/power.rs Rule::natural_power: the low carry is one bit and the high word is eight bits.
def PowerStep (lo hi p q : Nat) (carry odd : Bool) : Prop :=
  lo < base ∧ p < base ∧ hi < 256 ∧ q < 256 ∧
  p * 2 + odd.toNat = lo + carry.toNat * base ∧ q * 2 + carry.toNat = hi ∧ 0 < lo + hi

inductive NatPower (a : Digits) : Nat → Nat → Digits → Prop where
  -- rule/power.rs Rule::natural_power("power-zero")
  | nat_power_zero (v : Digits) (one : v.length = 1) (low : digit v 0 = 1) : NatPower a 0 0 v
  -- rule/power.rs Rule::natural_power("power-even")
  | nat_power_even (lo hi p q : Nat) (carry : Bool) (u v : Digits)
      (step : PowerStep lo hi p q carry false) (prior : NatPower a p q u)
      (square : NatProduct u u v) : NatPower a lo hi v
  -- rule/power.rs Rule::natural_power("power-odd")
  | nat_power_odd (lo hi p q : Nat) (carry : Bool) (u sq v : Digits)
      (step : PowerStep lo hi p q carry true) (prior : NatPower a p q u)
      (square : NatProduct u u sq) (product : NatProduct sq a v) : NatPower a lo hi v

-- rule/natural.rs Rule::natural_logic packs the 24 pairwise bit products to compute AND.
-- On 24-bit digits this packed value is the natural-number bitwise AND.
inductive NatLogic (a b v : Digits) (kind : Nat) : Nat → Prop where
  -- rule/natural.rs Rule::natural_logic(nil = true)
  | nat_logic_nil (operation : kind < 3) : NatLogic a b v kind 0
  -- rule/natural.rs Rule::natural_logic(nil = false)
  | nat_logic_step (i : Nat) (operation : kind < 3) (prior : NatLogic a b v kind i)
      (andRow : kind = 0 → digit v i = digit a i &&& digit b i)
      (orRow : kind = 1 → digit v i = digit a i + digit b i - (digit a i &&& digit b i))
      (xorRow : kind = 2 → digit v i = digit a i + digit b i - 2 * (digit a i &&& digit b i)) :
      NatLogic a b v kind (i + 1)

-- rule/shift.rs Rule::natural_shift reconstructs the two digits from their low and high parts.
def ShiftLimb (da db dv s : Nat) (right : Bool) : Prop :=
  let split := if right then 2 ^ s else 2 ^ (24 - s)
  let other := if right then 2 ^ (24 - s) else 2 ^ s
  ∃ (al ah bl bh : Nat),
    al < split ∧ ah < other ∧ da = al + split * ah ∧
    bl < split ∧ bh < other ∧ db = bl + split * bh ∧
    dv = if right then other * bl + ah else other * al + bh

inductive NatShift (a v : Digits) (q s : Nat) : Bool → Nat → Prop where
  -- rule/shift.rs Rule::natural_shift("shift-nil")
  | nat_shift_nil (small : s < 24) (dir : Bool) : NatShift a v q s dir 0
  -- rule/shift.rs Rule::natural_shift("shift-left")
  | nat_shift_left (i : Nat) (small : s < 24) (prior : NatShift a v q s false i)
      (limb : ShiftLimb (if i < q then 0 else digit a (i - q))
        (if q < i then digit a (i - q - 1) else 0) (digit v i) s false) :
      NatShift a v q s false (i + 1)
  -- rule/shift.rs Rule::natural_shift("shift-right")
  | nat_shift_right (i : Nat) (small : s < 24) (prior : NatShift a v q s true i)
      (present : i + q < a.length)
      (limb : ShiftLimb (digit a (i + q)) (digit a (i + q + 1)) (digit v i) s true) :
      NatShift a v q s true (i + 1)

end VLean.Core.Arithmetic
