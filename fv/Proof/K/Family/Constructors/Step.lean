import Proof.K.Family.Constructors.Header

/-! One step of the constructor loop. The rows `direct-nullary`,
`direct-unary` and `direct-field` extend a prefix of the constructor array by
one entry, the rule array by one body and the recursor type by one minor
premise. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families
open LevelNorm (on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- One constructor as the rows of the loop see it: its slot, stored type and
name, its entry in the constructor array, the body of its rule and its minor
premise. -/
structure Item where
  slot : F
  ty : F
  name : List F
  entry : F
  rhs : F
  minor : F
  fields : Nat
  recursive : Bool

/-- The three constructor forms at ordinal `j` of `n`. -/
inductive Form (traces : List (Option Trace)) (events : List Event) (d : Decoders) (K : Key)
    (q first nu recTy : F) (large : Bool) (n j : Nat) (x : Item) : Prop
  | nullary (count : x.fields = 0) (ordinary : x.recursive = false)
      (type : readExpr d traces x.ty = .const (d.slot K.former) (universes nu.val 0))
      (minor : readExpr d traces x.minor = .app (.bvar j) (readExpr d traces x.entry))
      (body : LamPrefix (readExpr d traces recTy) (readExpr d traces x.rhs) (n+1) (.bvar (n-1-j)))
  | recursive (count : x.fields = 1) (loop : x.recursive = true)
      (type : readExpr d traces x.ty = .pi (.const (d.slot K.former) (universes nu.val 0))
        (.const (d.slot K.former) (universes nu.val 0)))
      (minor : readExpr d traces x.minor =
        directRecursiveMinor (readExpr d traces K.major) (readExpr d traces x.entry) j)
      (body : LamPrefix (readExpr d traces recTy) (readExpr d traces x.rhs) (n+1)
        (directRecursiveBody (readExpr d traces K.major) (readExpr d traces K.head) n j))
  | field (domain shifted : F) (count : x.fields = 1) (ordinary : x.recursive = false)
      (typed : K.prop = 0)
      (type : readExpr d traces x.ty = .pi (readExpr d traces domain)
        (.const (d.slot K.former) (universes nu.val 0)))
      (sort : ∃ rank, ((54, [K.former, x.slot, domain, rank]), (1 : F)) ∈ events ∧
        (-1 + q + rank * -1).val < 2 ^ 28 ∧ (-1 + first + rank * -1).val < 2 ^ 28)
      (shift : ∃ us, ((12, [domain, us, shifted]), (1 : F)) ∈ events ∧
        d.readLevels us = universes nu.val large.toNat)
      (minor : readExpr d traces x.minor = .pi (readExpr d traces shifted)
        (.app (.bvar (j+1)) (.app (readExpr d traces x.entry) (.bvar 0))))
      (body : LamPrefix (readExpr d traces recTy) (readExpr d traces x.rhs) (n+1)
        (.lam (readExpr d traces shifted) (.app (.bvar (n-j)) (.bvar 0))))

/-- What the loop establishes about the constructor at ordinal `j` of `n`. -/
structure Good (traces : List (Option Trace)) (events : List Event) (d : Decoders) (K : Key)
    (q first nu recTy : F) (name recName : List F) (large : Bool) (n j : Nat) (x : Item) : Prop where
  slot : SlotAt events x.slot 5 nu x.ty 0 q x.name
  entry : readExpr d traces x.entry = .const (d.slot x.slot) (universes nu.val large.toNat)
  former : x.name ≠ name
  recursor : x.name ≠ recName
  listed : ∃ i : F, i.val = j ∧ ((53, K.former :: i :: x.slot :: x.name), (1 : F)) ∈ events
  rule : ∃ count fields : F, count.val = n ∧ fields.val = x.fields ∧
    ((151, [K.head, x.entry, x.rhs, count, fields, q]), (1 : F)) ∈ events
  form : Form traces events d K q first nu recTy large n j x

/-- The loop before a constructor row, and how the row extends it. -/
structure Extends (traces : List (Option Trace)) (events : List Event) (d : Decoders) (K : Key)
    (isK xs rules cursor flag : F) (x : Item) (xs' rules' cursor' flag' : F) : Prop where
  prior : ∃ chains, ((51, K.fields ++ [isK, xs', rules', cursor', flag'] ++ chains), (1 : F)) ∈ events
  smaller : xs'.val < xs.val
  entries : Arrays.readArray d traces xs = Arrays.readArray d traces xs' ++ [readExpr d traces x.entry]
  bodies : Arrays.readArray d traces rules = Arrays.readArray d traces rules' ++ [readExpr d traces x.rhs]
  binder : readExpr d traces cursor' = .pi (readExpr d traces x.minor) (readExpr d traces cursor)
  flag : flag = if x.recursive then 1 else flag'

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : LevelNorm.Member}

/-- The product of the equality bits is zero, so the two names differ. -/
theorem apart_of_live (live : Active params events m r) {x y bits aux : Nat}
    (mem : ∀ e ∈ apart m.selector x y bits aux, e ∈ m.zeros) :
    L.cols r.cur y 8 ≠ L.cols r.cur x 8 := by
  intro same
  have cells (i : Nat) (hi : i < 8) : cell r.cur (y+i) = cell r.cur (x+i) := by
    have at_ := congrArg (fun l => l[i]?) same
    simpa [L.cols, List.getElem?_map, List.getElem?_range' hi] using at_
  have first := live.poly (e := (c x *ₑ k (-1) +ₑ c y) *ₑ c (bits+1) -ₑ (k 1 +ₑ (c bits *ₑ k (-1))))
    (mem _ (by simp [apart]))
  have copy := live.column (col := bits) (rhs := c (bits+2)) (mem _ (by simp [apart]))
  have last := live.poly (e := c (bits+23)) (mem _ (by simp [apart]))
  have start : cell r.cur (bits+2) = 1 := by
    have zero := cells 0 (by decide)
    simp only [total, Nat.add_zero] at first copy zero
    rw [zero] at first
    grind
  have chain (i : Nat) (hi : i ≤ 7) : cell r.cur (bits+2+3*i) = 1 := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have here := ih (by omega)
      have at_ {e : Swirl.Expr} (h : e ∈
        [on m.selector ((c (x+1+i) *ₑ k (-1) +ₑ c (y+1+i)) *ₑ c (bits+4+3*i) -ₑ c (aux+1+2*i)),
          (c m.selector *ₑ c (bits+2+3*i)) *ₑ
            (c (aux+1+2*i) -ₑ (k 1 +ₑ (c (bits+3+3*i) *ₑ k (-1)))),
          on m.selector (c (bits+2+3*i) *ₑ c (bits+3+3*i) -ₑ c (bits+5+3*i))]) : e ∈ m.zeros :=
        mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), h⟩))
      have value := live.poly (e := (c (x+1+i) *ₑ k (-1) +ₑ c (y+1+i)) *ₑ c (bits+4+3*i) -ₑ
        c (aux+1+2*i)) (at_ (by simp))
      have bit := live.zero (at_ (e := (c m.selector *ₑ c (bits+2+3*i)) *ₑ
        (c (aux+1+2*i) -ₑ (k 1 +ₑ (c (bits+3+3*i) *ₑ k (-1))))) (by simp))
      have next := live.poly (e := c (bits+2+3*i) *ₑ c (bits+3+3*i) -ₑ c (bits+5+3*i)) (at_ (by simp))
      have equal : cell r.cur (y+1+i) = cell r.cur (x+1+i) := by
        have := cells (i+1) (by omega)
        rwa [show y + (i+1) = y+1+i by omega, show x + (i+1) = x+1+i by omega] at this
      simp only [total, live.live, here, equal] at value bit next
      rw [show bits + 2 + 3 * (i+1) = bits + 5 + 3 * i by omega]
      grind
  have one := chain 7 (by omega)
  simp only [total] at last
  rw [show bits + 2 + 3 * 7 = bits + 23 by omega, last] at one
  exact absurd one (by decide)

/-- The three constructor rows. The slots after the first rank are shifted by
`s`, the constructor and rule arrays start at `l`, and `isK`, `flag` and `out`
are the columns of the K flag and of the recursion flag before and after. -/
inductive StepShape : LevelNorm.Member → Nat → Nat → Nat → Nat → Swirl.Expr → Swirl.Expr → Prop
  | nullary : StepShape nullary 0 167 234 217 (c 217) (k 0)
  | unary : StepShape unary 0 175 330 313 (k 1) (k 1)
  | field : StepShape field 1 181 296 279 (c 279) (k 1)

local macro "listed" shape:ident : tactic => `(tactic| (cases $shape:ident <;> decide))

private theorem get_lt {xs : List VLean.Expr} {i : Nat} {e : VLean.Expr} (h : Core.Get xs i e) :
    i < xs.length := by
  induction h with
  | get_last p x i len => omega
  | get_prev p x tail i before _ ih => simp; omega

/-- The part of a constructor row that does not depend on the form. -/
theorem step_common (set : Setting key params pvs heights traces events d) {s l isK flag : Nat}
    {out count : Swirl.Expr} (shape : StepShape m s l isK flag out count) (live : Active params events m r)
    {fields : Nat} (counts : (total params r count).val = fields) (recursive : Bool)
    (flags : total params r out = if recursive then 1 else cell r.cur flag)
    {K : Key} (keys : K.fields = [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
      cell r.cur 12, cell r.cur 11])
    {q first nu ty recTy : F} {name recName : List F} {large : Bool} {u : Level}
    (H : Header traces events d K q first nu ty recTy name recName large u) :
    let x : Item := ⟨cell r.cur 13, cell r.cur (74+s), L.cols r.cur (79+s) 8, cell r.cur 14,
      cell r.cur 15, cell r.cur (l+19), fields, recursive⟩
    let n := (Arrays.readArray d traces K.ctors).length
    let j := (Arrays.readArray d traces (cell r.cur 9)).length
    Extends traces events d K (cell r.cur isK) (cell r.cur 16) (cell r.cur 17) (cell r.cur (l+20))
        (total params r out) x (cell r.cur 9) (cell r.cur 10) (cell r.cur 18) (cell r.cur flag) ∧
      (Form traces events d K q first nu recTy large n j x →
        Good traces events d K q first nu recTy name recName large n j x) ∧
      cell r.cur (21+s) = q ∧ cell r.cur 20 = first ∧
      j < n ∧ (cell r.cur (l+3)).val = j + 1 ∧ (cell r.cur (l+15)).val = n ∧ n < 2 ^ 28 ∧
      d.readLevels (cell r.cur (145+s)) = universes nu.val large.toNat ∧
      LamPrefix (readExpr d traces recTy) (readExpr d traces (cell r.cur 15)) (n+1)
        (readExpr d traces (cell r.cur 19)) := by
  intro x n j
  have store := set.store
  obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
  simp only [Key.fields, List.cons.injEq, and_true] at keys
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := keys
  -- the header
  have asked : ∃ chain, ((52, [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
      cell r.cur 12, cell r.cur 11] ++ [cell r.cur (21+s), cell r.cur 20] ++ chain), (1 : F)) ∈ events := by
    cases shape
    · exact ⟨_, live.request (bus := 52) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 21, c 20,
        c 267, c 268, c 269, c 270, c 271, c 272, c 273, c 274]) (by decide)⟩
    · exact ⟨_, live.request (bus := 52) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 21, c 20,
        c 379, c 380, c 381, c 382, c 383, c 384, c 385, c 386]) (by decide)⟩
    · exact ⟨_, live.request (bus := 52) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 22, c 20,
        c 353, c 354, c 355, c 356, c 357, c 358, c 359, c 360]) (by decide)⟩
  obtain ⟨_, asked⟩ := asked
  obtain ⟨nu', ty', recTy', name', recName', large', u', _, _, _, _, own, _⟩ :=
    block_of_request set (K := ⟨cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
      cell r.cur 12, cell r.cur 11⟩) asked
  obtain ⟨rank, span, _⟩ := own.agree set H
  -- the slots of the row
  have formerSlot := slot_of_live live (id := 4) (start := 49+s) (by listed shape)
  have recursorSlot := slot_of_live live (id := 5) (start := 26+s) (by listed shape)
  have slot := slot_of_live live (id := 13) (start := 72+s) (by listed shape)
  obtain ⟨_, nus, _, _, _, formerName⟩ := formerSlot.agree store H.former
  obtain ⟨_, recSlot, _⟩ := H.recursor
  obtain ⟨_, _, recTys, _, _, recursorName⟩ := recursorSlot.agree store recSlot
  have nu73 : cell r.cur (72 + s + 1) = nu := by
    rw [← nus]
    exact live.column (rhs := c (49+s+1)) (by listed shape)
  rw [show cell r.cur (72+s) = 5 from live.column (rhs := k 5) (by listed shape), nu73,
    show cell r.cur (72 + s + 4) = 0 from live.poly (e := c (72+s+4)) (by listed shape),
    show cell r.cur (72 + s + 6) = cell r.cur (21+s) from live.column (rhs := c (21+s)) (by listed shape),
    rank, show 72 + s + 2 = 74 + s by omega, show 72 + s + 7 = 79 + s by omega] at slot
  have notFormer : L.cols r.cur (79+s) 8 ≠ name := by
    rw [← formerName, show 49 + s + 7 = 56 + s by omega]
    exact apart_of_live live (bits := 95+s) (aux := 575) (by listed shape)
  have notRecursor : L.cols r.cur (79+s) 8 ≠ recName := by
    rw [← recursorName, show 26 + s + 7 = 33 + s by omega]
    exact apart_of_live live (bits := 119+s) (aux := 589) (by listed shape)
  -- the major premise and the entry share their universes
  have majorNode := node_const store live (id := 12) (start := 143+s) (by listed shape) (by listed shape)
  have us : d.readLevels (cell r.cur (145+s)) = universes nu.val large.toNat := by
    have both := majorNode.symm.trans H.major
    rw [show 143 + s + 2 = 145 + s by omega] at both
    exact (VLean.Expr.const.inj both).2
  have entry := node_const store live (id := 14) (start := 151+s) (by listed shape) (by listed shape)
  rw [show cell r.cur (151 + s + 1) = cell r.cur 13 from live.column (rhs := c 13) (by listed shape),
    show cell r.cur (151 + s + 2) = cell r.cur (145+s) from
      live.column (rhs := c (145+s)) (by listed shape), us] at entry
  -- the arrays
  have xs := list_of_live store live (id := 16) (start := l) (by listed shape)
  have grown := list_snoc store live (id := 16) (start := l) (by listed shape) (by listed shape)
  have bodies := list_snoc store live (id := 17) (start := l+6) (by listed shape) (by listed shape)
  have all := list_of_live store live (id := 6) (start := l+12) (by listed shape)
  rw [show cell r.cur (l+1) = cell r.cur 9 from live.column (rhs := c 9) (by listed shape),
    show cell r.cur (l+2) = cell r.cur 14 from live.column (rhs := c 14) (by listed shape)] at grown
  rw [show cell r.cur (l+6+1) = cell r.cur 10 from live.column (rhs := c 10) (by listed shape),
    show cell r.cur (l+6+2) = cell r.cur 15 from live.column (rhs := c 15) (by listed shape)] at bodies
  rw [show l + 12 + 3 = l + 15 by omega] at all
  have length : (cell r.cur (l+3)).val = j + 1 := by
    rw [← xs.1, grown.2]
    simp [j]
  have ordinal : (-1 + cell r.cur (l+3)).val = j := by
    rw [pred_val (by omega), length]
    omega
  have inside : j < n := by
    have got := get_lt (Arrays.get store.batch store.arrays set.get
      (live.request (bus := 8) (message := [c 6, k (-1) +ₑ c (l+3), c 14]) (by listed shape))
      (readExpr d traces))
    change (-1 + cell r.cur (l+3)).val < _ at got
    rwa [ordinal] at got
  have total_ : (cell r.cur (l+15)).val = n := all.1.symm
  -- the binder and the body
  have binder := node_pi store live (id := 18) (start := l+18) (by listed shape) (by listed shape)
  have body := lamPrefix_of_request store set.checked
    (live.request (bus := 49) (message := [c (28+s), c 15, k 1 +ₑ c (l+15), c 19]) (by listed shape))
  simp only [total] at body
  rw [succ_val all.2.1, total_, show 28 + s = 26 + s + 2 by omega, recTys] at body
  refine ⟨⟨?_, grown.1, grown.2, bodies.2, binder, flags⟩, fun form => ⟨slot, entry, notFormer,
    notRecursor, ⟨_, ordinal, ?_⟩, ⟨cell r.cur (l+15), total params r count, total_, counts, ?_⟩, form⟩,
    rank, span, inside, length, total_, ?_, us, body⟩
  · cases shape
    · exact ⟨_, live.request (bus := 51) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 234, c 9,
        c 10, c 18, c 217, c 218, c 219, c 220, c 221, c 222, c 223, c 224, c 225, c 226, c 227, c 228,
        c 229, c 230, c 231, c 232, c 233]) (by decide)⟩
    · exact ⟨_, live.request (bus := 51) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 330, c 9,
        c 10, c 18, c 313, c 314, c 315, c 316, c 317, c 318, c 319, c 320, c 321, c 322, c 323, c 324,
        c 325, c 326, c 327, c 328, c 329]) (by decide)⟩
    · exact ⟨_, live.request (bus := 51) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 296, c 9,
        c 10, c 18, c 279, c 280, c 281, c 282, c 283, c 284, c 285, c 286, c 287, c 288, c 289, c 290,
        c 291, c 292, c 293, c 294, c 295]) (by decide)⟩
  · have sent := live.request (bus := 53) (message := [c 4, k (-1) +ₑ c (l+3), c 13, c (79+s), c (79+s+1),
      c (79+s+2), c (79+s+3), c (79+s+4), c (79+s+5), c (79+s+6), c (79+s+7)]) (by listed shape)
    exact sent
  · rw [← rank]
    exact live.request (bus := 151) (message := [c 8, c 14, c 15, c (l+15), count, c (21+s)])
      (by listed shape)
  · rw [← total_]
    exact all.2.1

end VLean.K.Family.Constructors
