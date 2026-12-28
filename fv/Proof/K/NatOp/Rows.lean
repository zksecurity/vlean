import Proof.K.NatOp.Inventory
import Proof.K.ExportCore.Setup
import Proof.L.Key

/-! The class and the eliminator flag of a valid row of the slot store,
read from the polynomials of `nat_primitive_class`.

The class is the position, counted from 1, of the pinned address that
equals the address of the row, or 0. The first limbs of the pins are
pairwise distinct, so the first limb of the address selects at most one
candidate, and the comparison of all eight limbs decides whether the
address is that pin. The flag is 1 for the kinds 6, 9 and 10.

Two facts about the setup parameters enter as `Pins`: the slot after a
limb of a pin holds its negation, and the first limbs are distinct. -/

set_option autoImplicit false
namespace VLean.K.NatOp

open Swirl
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "prm" => Swirl.Expr.param
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Setup facts about the parameter slots of the fifteen pinned
addresses. -/
structure Pins (params : Array F) : Prop where
  /-- The slot after a limb holds the negation of the limb. -/
  negative : ∀ i < 15, ∀ l < 8,
    cell params (pin i + 1 + 2 * l) = -cell params (pin i + 2 * l)
  /-- The first limbs of the pins are pairwise distinct. -/
  distinct : ∀ i < 15, ∀ j < 15, cell params (pin i) = cell params (pin j) → i = j

/-- The pinned address of class `i + 1`. -/
def pinDigest (params : Array F) (i : Nat) : List F :=
  ExportCore.paramDigest params (pin i)

/-- The class of an address: the position, counted from 1, of the first
pin that equals it, or 0. This is `vlean_hash::reserved::nat_primitive_class`
on the pins of the setup parameters. -/
def classOf (params : Array F) (address : List F) : Nat :=
  match (List.range 15).find? fun i => decide (pinDigest params i = address) with
  | some i => i + 1
  | none => 0

/-- The eliminator flag of a kind: 1 for a recursor (6), `Quot.lift` (9)
and `Quot.ind` (10), and 0 for every other kind. -/
def flagOf (kind : F) : F :=
  if kind = 6 ∨ kind = 9 ∨ kind = 10 then 1 else 0

/-- A valid row of the slot store, as far as the polynomials of the class
and of the flag constrain it. -/
structure Valid (params : Array F) (r : Frame) : Prop where
  live : cell r.cur 0 = 1
  zero : ∀ poly ∈ zeros, total params r poly = 0

/-- Membership in `zeros` of a listed polynomial, or of a member of a
listed group that the context holds. -/
local macro "member" : tactic =>
  `(tactic| (
    simp only [zeros, List.mem_append]
    repeat (first
      | exact Or.inr (by first | assumption | exact List.mem_cons_self)
      | exact Or.inl (by first | assumption | exact List.mem_cons_self)
      | apply Or.inl)))

section Classes

variable {params : Array F} {address : List F}

theorem classOf_le (params : Array F) (address : List F) : classOf params address ≤ 15 := by
  unfold classOf
  split
  · next i found =>
    have mem := List.mem_range.mp (List.mem_of_find?_eq_some found)
    omega
  · omega

/-- An address that is no pin has class 0. -/
theorem classOf_eq_zero (none : ∀ i < 15, pinDigest params i ≠ address) :
    classOf params address = 0 := by
  unfold classOf
  split
  · next i found =>
    have mem := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have holds := List.find?_some found
    exact absurd (of_decide_eq_true holds) (none i mem)
  · rfl

/-- The first limb of a pinned address. -/
theorem pinDigest_head (params : Array F) (i : Nat) :
    (pinDigest params i)[0]? = some (cell params (pin i)) := by
  simp [pinDigest, ExportCore.paramDigest]

/-- The pinned address of class `i + 1` has class `i + 1`. -/
theorem classOf_pin (pins : Pins params) {i : Nat} (lt : i < 15)
    (eq : pinDigest params i = address) : classOf params address = i + 1 := by
  unfold classOf
  split
  · next j found =>
    have mem := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have holds := List.find?_some found
    have same : pinDigest params j = pinDigest params i :=
      (of_decide_eq_true holds).trans eq.symm
    have first := congrArg (fun digest : List F => digest[0]?) same
    simp only [pinDigest_head, Option.some.injEq] at first
    rw [pins.distinct j mem i lt first]
  · next missing =>
    have absent := List.find?_eq_none.mp missing i (List.mem_range.mpr lt)
    exact absurd eq (by simpa using absent)

/-- A nonzero class identifies the pin that the address equals. -/
theorem pin_of_classOf {n : Nat} (eq : classOf params address = n + 1) :
    n < 15 ∧ pinDigest params n = address := by
  unfold classOf at eq
  split at eq
  · next i found =>
    have mem := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have same : i = n := by omega
    subst same
    have holds := List.find?_some found
    exact ⟨mem, of_decide_eq_true holds⟩
  · omega

/-- The class of an address is `n + 1` exactly when the address is the
pin of that class. -/
theorem classOf_eq_succ_iff (pins : Pins params) {n : Nat} :
    classOf params address = n + 1 ↔ n < 15 ∧ pinDigest params n = address :=
  ⟨pin_of_classOf, fun pinned => classOf_pin pins pinned.1 pinned.2⟩

/-- The flag of a kind is not zero exactly for a recursor, `Quot.lift`
and `Quot.ind`. -/
theorem flagOf_ne_zero {kind : F} : flagOf kind ≠ 0 ↔ kind = 6 ∨ kind = 9 ∨ kind = 10 := by
  unfold flagOf
  split
  · next eliminator => exact ⟨fun _ => eliminator, fun _ => by decide⟩
  · next other => exact ⟨fun ne => absurd rfl ne, fun eliminator => absurd eliminator other⟩

/-- A class below the modulus is the value of its field element. -/
theorem val_ofNat_classOf (params : Array F) (address : List F) :
    (ofNat (classOf params address)).val = classOf params address := by
  have le := classOf_le params address
  change classOf params address % 2013265921 = classOf params address
  exact Nat.mod_eq_of_lt (by omega)

end Classes

section Sums

variable {params : Array F} {r : Frame}

/-- The value of a left-nested sum. -/
theorem total_sum (params : Array F) (r : Frame) (init : Swirl.Expr)
    (terms : List Swirl.Expr) :
    total params r (sum init terms) =
      total params r init + (terms.map (total params r)).sum := by
  induction terms generalizing init with
  | nil =>
    change total params r init = total params r init + 0
    grind
  | cons term rest ih =>
    change total params r (sum (init +ₑ term) rest) = _
    rw [ih, List.map_cons, List.sum_cons]
    simp only [total]
    grind

/-- A sum whose first term is written apart from the others. -/
theorem sum_shift (f : Nat → F) (n : Nat) :
    f 0 + ((List.range n).map fun i => f (i + 1)).sum = ((List.range (n + 1)).map f).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  rfl

/-- A sum of terms that all vanish. -/
theorem sum_none {t : Nat → F} {l : List Nat} (off : ∀ i ∈ l, t i = 0) :
    (l.map t).sum = 0 := by
  induction l with
  | nil => rfl
  | cons head rest ih =>
    rw [List.map_cons, List.sum_cons, off head List.mem_cons_self,
      ih fun i mem => off i (List.mem_cons_of_mem _ mem)]
    grind

/-- A sum of terms that vanish except at one position. -/
theorem sum_one {t : Nat → F} {l : List Nat} {at_ : Nat} (nodup : l.Nodup) (mem : at_ ∈ l)
    (off : ∀ i ∈ l, i ≠ at_ → t i = 0) : (l.map t).sum = t at_ := by
  induction l with
  | nil => exact absurd mem List.not_mem_nil
  | cons head rest ih =>
    rw [List.map_cons, List.sum_cons]
    have ⟨fresh, restNodup⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp mem with here | inRest
    · subst here
      rw [sum_none fun i later =>
        off i (List.mem_cons_of_mem _ later) (fun eq => fresh (eq ▸ later))]
      grind
    · rw [off head List.mem_cons_self (fun eq => fresh (eq ▸ inRest)),
        ih restNodup inRest fun i later => off i (List.mem_cons_of_mem _ later)]
      grind

/-- A sum over a range of terms that all vanish. -/
theorem range_none {t : Nat → F} {n : Nat} (off : ∀ i < n, t i = 0) :
    ((List.range n).map t).sum = 0 :=
  sum_none fun i mem => off i (List.mem_range.mp mem)

/-- A sum over a range of terms that vanish except at one position. -/
theorem range_one {t : Nat → F} {n at_ : Nat} (lt : at_ < n)
    (off : ∀ i < n, i ≠ at_ → t i = 0) : ((List.range n).map t).sum = t at_ :=
  sum_one List.nodup_range (List.mem_range.mpr lt) fun i mem => off i (List.mem_range.mp mem)

/-- The number of selected pins. -/
theorem total_picks (params : Array F) (r : Frame) :
    total params r picks = ((List.range 15).map fun i => cell r.cur (pick i)).sum := by
  rw [picks, total_sum, List.map_map, ← sum_shift (fun i => cell r.cur (pick i))]
  rfl

/-- The class of the selected candidate. The first term has no factor. -/
theorem total_weighted (params : Array F) (r : Frame) :
    total params r weighted = cell r.cur (pick 0) +
      ((List.range 14).map fun i => cell r.cur (pick (i + 1)) * ofNat (i + 2)).sum := by
  rw [weighted, total_sum, List.map_map]
  rfl

/-- A limb of the address minus the same limb of the selected candidate,
with the negated parameters of the exported polynomial. -/
theorem total_difference (params : Array F) (r : Frame) (l : Nat) :
    total params r (difference l) = cell r.cur (22 + l) +
      ((List.range 15).map fun i => cell r.cur (pick i) * cell params (pin i + 1 + 2 * l)).sum := by
  rw [difference, total_sum, List.map_map]
  rfl

end Sums

section Tests

variable {params : Array F} {r : Frame}

/-- The indicator of `Spec::is_zero` under a gate column that is one. -/
theorem indicator {gate : Nat} {value : Swirl.Expr} {bit inverse : Nat}
    (zero : ∀ e ∈ Shape.isZero gate value bit inverse, total params r e = 0)
    (on : cell r.cur gate = 1) :
    (total params r value = 0 ∧ cell r.cur bit = 1) ∨
      (total params r value ≠ 0 ∧ cell r.cur bit = 0) := by
  have product := zero (c gate *ₑ (value *ₑ c bit)) (by simp [Shape.isZero])
  have inverted := zero (c gate *ₑ (value *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1))))
    (by simp [Shape.isZero])
  simp only [total, on, Fin.one_mul] at product inverted
  by_cases vanishes : total params r value = 0
  · refine .inl ⟨vanishes, ?_⟩
    rw [vanishes] at inverted
    grind
  · exact .inr ⟨vanishes, ((babyBear_mul_eq_zero _ _).mp product).resolve_left vanishes⟩

theorem firstLimb_mem {i : Nat} (lt : i < 15) :
    ∀ e ∈ Shape.isZero 0 (firstLimb i) (pick i) (pick i + 1), e ∈ zeros := by
  intro e he
  have listed : e ∈ (List.range 15).flatMap
      (fun i => Shape.isZero 0 (firstLimb i) (pick i) (pick i + 1)) :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr lt, he⟩
  member

theorem limb_mem {l : Nat} (lt : l < 8) : ∀ e ∈ limb l, e ∈ zeros := by
  intro e he
  have listed : e ∈ (List.range 8).flatMap limb :=
    List.mem_flatMap.mpr ⟨l, List.mem_range.mpr lt, he⟩
  member

/-- The indicator of the first limb of pin `i`. -/
theorem Valid.picked (h : Valid params r) (pins : Pins params) {i : Nat} (lt : i < 15) :
    (cell r.cur 22 = cell params (pin i) ∧ cell r.cur (pick i) = 1) ∨
      (cell r.cur 22 ≠ cell params (pin i) ∧ cell r.cur (pick i) = 0) := by
  have negative : cell params (pin i + 1) = -cell params (pin i) :=
    pins.negative i lt 0 (by decide)
  have value : total params r (firstLimb i) = cell r.cur 22 - cell params (pin i) := by
    simp only [firstLimb, total, negative]
    grind
  rcases indicator (fun e he => h.zero e (firstLimb_mem lt e he)) h.live with
    ⟨zero, on⟩ | ⟨nonzero, off⟩
  · exact .inl ⟨by rw [value] at zero; grind, on⟩
  · exact .inr ⟨fun eq => nonzero (by rw [value, eq]; grind), off⟩

/-- The first limb of the address matches no pin, or it matches exactly
one and only the indicator of that pin is set. -/
theorem Valid.selection (h : Valid params r) (pins : Pins params) :
    (∀ i < 15, cell r.cur 22 ≠ cell params (pin i) ∧ cell r.cur (pick i) = 0) ∨
      ∃ at_ < 15, cell r.cur 22 = cell params (pin at_) ∧ cell r.cur (pick at_) = 1 ∧
        ∀ i < 15, i ≠ at_ → cell r.cur (pick i) = 0 := by
  by_cases candidate : ∃ at_ < 15, cell r.cur 22 = cell params (pin at_)
  · obtain ⟨at_, lt, first⟩ := candidate
    refine .inr ⟨at_, lt, first, ?_, ?_⟩
    · rcases h.picked pins lt with ⟨_, on⟩ | ⟨differs, _⟩
      · exact on
      · exact absurd first differs
    · intro i bound other
      rcases h.picked pins bound with ⟨same, _⟩ | ⟨_, off⟩
      · exact absurd (pins.distinct i bound at_ lt (same.symm.trans first)) other
      · exact off
  · refine .inl fun i lt => ?_
    rcases h.picked pins lt with ⟨same, _⟩ | both
    · exact absurd ⟨i, lt, same⟩ candidate
    · exact both

/-- The gate of the next limb is the gate of a limb times its indicator. -/
theorem Valid.gate_succ (h : Valid params r) {l : Nat} (lt : l < 8) :
    cell r.cur (gate (l + 1)) = cell r.cur (gate l) * cell r.cur (gate l + 1) := by
  have product := h.zero (c (gate l) *ₑ c (gate l + 1) -ₑ c (gate (l + 1)))
    (limb_mem lt _ (by simp [limb]))
  simp only [total] at product
  grind

/-- Without a candidate every gate of the comparison is zero. -/
theorem Valid.gate_off (h : Valid params r) (off : cell r.cur (gate 0) = 0) {l : Nat}
    (le : l ≤ 8) : cell r.cur (gate l) = 0 := by
  induction l with
  | zero => exact off
  | succ l ih =>
    rw [h.gate_succ (by omega), ih (by omega)]
    grind

/-- With a candidate whose limbs are `x`, the gate of limb `l` indicates
that the earlier limbs of the address equal those of the candidate. -/
theorem Valid.gate_on (h : Valid params r) {x : Nat → F}
    (value : ∀ l < 8, total params r (difference l) = cell r.cur (22 + l) - x l)
    (on : cell r.cur (gate 0) = 1) {l : Nat} (le : l ≤ 8) :
    (cell r.cur (gate l) = 1 ∧ ∀ m < l, cell r.cur (22 + m) = x m) ∨
      (cell r.cur (gate l) = 0 ∧ ∃ m < l, cell r.cur (22 + m) ≠ x m) := by
  induction l with
  | zero => exact .inl ⟨on, fun m lt => absurd lt (Nat.not_lt_zero m)⟩
  | succ l ih =>
    have lt : l < 8 := by omega
    have next := h.gate_succ lt
    rcases ih (by omega) with ⟨open_, equal⟩ | ⟨closed, m, bound, differs⟩
    · rcases indicator (gate := gate l) (value := difference l) (bit := gate l + 1)
          (inverse := gate l + 2)
          (fun e he => h.zero e (limb_mem lt e (List.mem_append_left _ he)))
          open_ with ⟨zero, bit⟩ | ⟨nonzero, bit⟩
      · refine .inl ⟨by rw [next, open_, bit]; rfl, fun m bound => ?_⟩
        by_cases last : m = l
        · subst last
          rw [value m lt] at zero
          grind
        · exact equal m (by omega)
      · refine .inr ⟨by rw [next, open_, bit]; rfl, l, by omega, fun eq => nonzero ?_⟩
        rw [value l lt, eq]
        grind
    · exact .inr ⟨by rw [next, closed]; grind, m, by omega, differs⟩

end Tests

section Address

variable {params : Array F} {a : Array F}

/-- The address columns hold a pinned address when every limb equals the
limb of the pin. -/
theorem address_eq_pin {i : Nat} :
    pinDigest params i = L.cols a 22 8 ↔
      ∀ l < 8, cell a (22 + l) = cell params (pin i + 2 * l) := by
  constructor
  · intro eq l lt
    have at_ := congrArg (fun digest : List F => digest[l]?) eq
    simpa [pinDigest, ExportCore.paramDigest, L.cols, List.getElem?_map,
      List.getElem?_range lt, List.getElem?_range' lt] using at_.symm
  · intro limbs
    apply List.ext_getElem (by simp [pinDigest, ExportCore.paramDigest])
    intro l left right
    have lt : l < 8 := by simpa [pinDigest, ExportCore.paramDigest] using left
    simp [pinDigest, ExportCore.paramDigest, L.cols, limbs l lt]

end Address

section Record

variable {params : Array F} {r : Frame}

/-- The class column of a valid row is the class of its address. -/
theorem Valid.cls (h : Valid params r) (pins : Pins params) :
    cell r.cur 236 = ofNat (classOf params (L.cols r.cur 22 8)) := by
  have product : cell r.cur 236 = cell r.cur (gate 8) * total params r weighted := by
    have poly := h.zero (c (gate 8) *ₑ weighted -ₑ c 236)
      (by member)
    simp only [total] at poly
    grind
  have found : cell r.cur (gate 0) = total params r picks := by
    have poly := h.zero (c 0 *ₑ picks -ₑ c (gate 0))
      (by member)
    simp only [total, h.live, Fin.one_mul] at poly
    grind
  rcases h.selection pins with none | ⟨at_, lt, first, on, off⟩
  · have unselected : total params r picks = 0 := by
      rw [total_picks]
      exact range_none fun i bound => (none i bound).2
    have closed := h.gate_off (found.trans unselected) (l := 8) (by decide)
    have zero : classOf params (L.cols r.cur 22 8) = 0 :=
      classOf_eq_zero fun i bound eq =>
        (none i bound).1 (by simpa using address_eq_pin.mp eq 0 (by decide))
    rw [product, closed, zero]
    change 0 * total params r weighted = 0
    grind
  · have selected : total params r picks = 1 := by
      rw [total_picks, range_one lt off, on]
    have value : ∀ l < 8, total params r (difference l) =
        cell r.cur (22 + l) - cell params (pin at_ + 2 * l) := by
      intro l bound
      rw [total_difference, range_one lt (fun i limit other => by rw [off i limit other]; grind),
        on, pins.negative at_ lt l bound]
      grind
    have weight : total params r weighted = ofNat (at_ + 1) := by
      rw [total_weighted]
      cases at_ with
      | zero =>
        rw [on, range_none fun i limit => by rw [off (i + 1) (by omega) (by omega)]; grind]
        rfl
      | succ n =>
        rw [off 0 (by omega) (by omega), range_one (at_ := n) (by omega) (fun i limit other => by
          rw [off (i + 1) (by omega) (by omega)]; grind), on]
        change (0 : F) + 1 * ofNat (n + 2) = ofNat (n + 2)
        grind
    rcases h.gate_on value (found.trans selected) (l := 8) (by decide) with
      ⟨open_, equal⟩ | ⟨closed, m, bound, differs⟩
    · rw [product, open_, weight, classOf_pin pins lt (address_eq_pin.mpr equal)]
      grind
    · have zero : classOf params (L.cols r.cur 22 8) = 0 :=
        classOf_eq_zero fun i limit eq => by
          have limbs := address_eq_pin.mp eq
          have same : i = at_ :=
            pins.distinct i limit at_ lt
              ((by simpa using limbs 0 (by decide) : cell r.cur 22 = cell params (pin i)).symm.trans
                first)
          subst same
          exact differs (limbs m bound)
      rw [product, closed, zero]
      change 0 * total params r weighted = 0
      grind

/-- The class column as a natural number. -/
theorem Valid.cls_val (h : Valid params r) (pins : Pins params) :
    (cell r.cur 236).val = classOf params (L.cols r.cur 22 8) := by
  rw [h.cls pins, val_ofNat_classOf]

/-- The indicator of a kind. -/
theorem Valid.kindBit (h : Valid params r) {kind : F} {bit inverse : Nat}
    (mem : ∀ e ∈ Shape.isZero 0 (k (-kind) +ₑ c 7) bit inverse, e ∈ zeros) :
    cell r.cur bit = if cell r.cur 7 = kind then 1 else 0 := by
  rcases indicator (fun e he => h.zero e (mem e he)) h.live with ⟨zero, on⟩ | ⟨nonzero, off⟩
  · simp only [total] at zero
    have same : cell r.cur 7 = kind := by grind
    simp [on, same]
  · simp only [total] at nonzero
    have other : cell r.cur 7 ≠ kind := fun eq => nonzero (by rw [eq]; grind)
    simp [off, other]

/-- The flag column of a valid row is the eliminator flag of its kind. -/
theorem Valid.flag (h : Valid params r) : cell r.cur 243 = flagOf (cell r.cur 7) := by
  have recursor := h.kindBit (kind := 6) (bit := 237) (inverse := 238)
    (by intro e he; member)
  have lift := h.kindBit (kind := 9) (bit := 239) (inverse := 240)
    (by intro e he; member)
  have ind := h.kindBit (kind := 10) (bit := 241) (inverse := 242)
    (by intro e he; member)
  have count : cell r.cur 243 = cell r.cur 237 + cell r.cur 239 + cell r.cur 241 := by
    have poly := h.zero (c 0 *ₑ eliminators -ₑ c 243)
      (by member)
    change cell r.cur 0 * (cell r.cur 237 + cell r.cur 239 + cell r.cur 241) - cell r.cur 243 = 0
      at poly
    rw [h.live] at poly
    grind
  rw [count, recursor, lift, ind, flagOf]
  by_cases isRecursor : cell r.cur 7 = 6
  · rw [isRecursor]
    decide
  by_cases isLift : cell r.cur 7 = 9
  · rw [isLift]
    decide
  by_cases isInd : cell r.cur 7 = 10
  · rw [isInd]
    decide
  · simp [isRecursor, isLift, isInd]

end Record

end VLean.K.NatOp
