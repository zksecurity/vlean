import Proof.K.Family.Tele.Occurs
import Proof.K.Nested.View.Setup
import Proof.CoreLocality.Slices

/-! Requests on bus 79 of AIR 219 denote the relation `Strips`. A row
compares the address and the arity of the head with the four annotations
committed at setup. Its bits are exact in both directions, so the rule
`keep` applies only to an application that no annotation matches. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
open Swirl Expressions Core Core.Families
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request tagTests)
open LevelNorm (on eq need)
open ExportCore (paramDigest)
open CoreSoundness.Locality (Kept)
open scoped Nested.Occur

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The committed negations of the four pinned addresses. -/
def SignedPins (params : Array F) : Prop :=
  ∀ start ∈ [1552, 1584, 1616, 1648], ∀ j < 8,
    cell params (start+1+2*j) = -cell params (start+2*j)

/-- `arity` is the annotation of a declaration at `address`: `optParam` and
`autoParam` take two arguments, `outParam` and `semiOutParam` take one, and
no other declaration is an annotation. -/
structure Pinned (params : Array F) (address : List F) (arity : Option Nat) : Prop where
  optParam : address = paramDigest params 1552 → arity = some 2
  autoParam : address = paramDigest params 1584 → arity = some 2
  outParam : address = paramDigest params 1616 → arity = some 1
  semiOutParam : address = paramDigest params 1648 → arity = some 1
  other : address ≠ paramDigest params 1552 → address ≠ paramDigest params 1584 →
    address ≠ paramDigest params 1616 → address ≠ paramDigest params 1648 → arity = none

/-- The annotation map of the rules agrees with the committed addresses at one slot. -/
def Known (params : Array F) (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (annotations : Nat → Option Nat) (s : Nat) : Prop :=
  ∀ {id : F} {rest : List F}, ((7, id :: rest), (1 : F)) ∈ events → d.slot id = s →
    Pinned params (Address.read traces id) (annotations s)

variable {params : Array F} {events : List Event} {r : Frame} {m : LevelNorm.Member}

/-- A comparison with a committed digest ends in one exactly at that digest. -/
theorem digest_of_live (live : Active params events m r) {base bits aux : Nat}
    (signed : ∀ j < 8, cell params (base+1+2*j) = -cell params (base+2*j))
    (mem : ∀ e ∈ digestTest m.selector base bits aux, e ∈ m.zeros) :
    cell r.cur (bits + 23) = if L.cols r.cur 40 8 = paramDigest params base then 1 else 0 := by
  have limbZero : ∀ i < 8, (total params r (limb base i) = 0 ↔
      cell r.cur (40 + i) = cell params (base + 2 * i)) := by
    intro i small
    have neg := signed i small
    have col : base + (2 * i + 1) = base + 1 + 2 * i := by omega
    simp only [limb, total, col, neg]
    constructor <;> intro h <;> grind
  have gates : ∀ i ≤ 7, cell r.cur (bits + 3 * i + 2) =
      if ∀ j ≤ i, cell r.cur (40 + j) = cell params (base + 2 * j) then 1 else 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      have test := live.test (value := limb base 0) (bit := bits) (inverse := bits + 1)
        (fun e h => mem e (by simp only [digestTest, List.mem_append]; exact .inl (.inl h)))
      have out := live.poly (e := c bits -ₑ c (bits + 2)) (mem _ (by simp [digestTest]))
      simp only [total] at out
      have same : cell r.cur (bits + 3 * 0 + 2) = cell r.cur bits := by grind
      rw [same, test]
      simp [limbZero 0 (by decide)]
    | succ i ih =>
      intro small
      have member (e : Swirl.Expr) (h : e ∈
          [(c m.selector *ₑ c (bits + 3 * i + 2)) *ₑ c (aux + 2 * i),
            (c m.selector *ₑ c (bits + 3 * i + 2)) *ₑ
              (c (aux + 2 * i + 1) -ₑ no (bits + 3 * i + 3)),
            on m.selector (c (bits + 3 * i + 2) *ₑ c (bits + 3 * i + 3) -ₑ c (bits + 3 * i + 5)),
            on m.selector (limb base (i + 1) *ₑ c (bits + 3 * i + 3) -ₑ c (aux + 2 * i)),
            on m.selector (limb base (i + 1) *ₑ c (bits + 3 * i + 4) -ₑ c (aux + 2 * i + 1))]) :
          e ∈ m.zeros := by
        apply mem
        simp only [digestTest, List.mem_append, List.mem_flatMap, List.mem_range]
        exact .inr ⟨i, by omega, h⟩
      have aux0 := live.zero (member ((c m.selector *ₑ c (bits + 3 * i + 2)) *ₑ c (aux + 2 * i)) (by simp))
      have aux1 := live.zero (member ((c m.selector *ₑ c (bits + 3 * i + 2)) *ₑ
        (c (aux + 2 * i + 1) -ₑ no (bits + 3 * i + 3))) (by simp))
      have gate := live.poly (e := c (bits + 3 * i + 2) *ₑ c (bits + 3 * i + 3) -ₑ
        c (bits + 3 * i + 5)) (member _ (by simp))
      have prod := live.poly (e := limb base (i + 1) *ₑ c (bits + 3 * i + 3) -ₑ c (aux + 2 * i))
        (member _ (by simp))
      have inv := live.poly (e := limb base (i + 1) *ₑ c (bits + 3 * i + 4) -ₑ c (aux + 2 * i + 1))
        (member _ (by simp))
      have col : bits + 3 * (i + 1) + 2 = bits + 3 * i + 5 := by omega
      have previous := ih (by omega)
      have split : (∀ j ≤ i + 1, cell r.cur (40 + j) = cell params (base + 2 * j)) ↔
          (∀ j ≤ i, cell r.cur (40 + j) = cell params (base + 2 * j)) ∧
            cell r.cur (40 + (i + 1)) = cell params (base + 2 * (i + 1)) := by
        constructor
        · exact fun h => ⟨fun j hj => h j (by omega), h _ (le_refl _)⟩
        · rintro ⟨h, last⟩ j hj
          rcases Nat.lt_or_ge i j with gt | le
          · have : j = i + 1 := by omega
            exact this ▸ last
          · exact h j le
      simp only [total, no, live.live, Fin.one_mul] at aux0 aux1 gate
      simp only [total] at prod inv
      simp only [col, split]
      by_cases before : ∀ j ≤ i, cell r.cur (40 + j) = cell params (base + 2 * j)
      · rw [ite_eq_left before] at previous
        rw [previous, Fin.one_mul] at aux0 aux1 gate
        have same : cell r.cur (bits + 3 * i + 5) = cell r.cur (bits + 3 * i + 3) := by grind
        rw [same]
        by_cases last : cell r.cur (40 + (i + 1)) = cell params (base + 2 * (i + 1))
        · have z := (limbZero (i + 1) (by omega)).2 last
          rw [z, Fin.zero_mul] at inv
          rw [ite_eq_left ⟨before, last⟩]
          grind
        · have nz := fun z => last ((limbZero (i + 1) (by omega)).1 z)
          rw [aux0] at prod
          rw [ite_eq_right (fun h => last h.2)]
          exact ((babyBear_mul_eq_zero _ _).mp (by grind)).resolve_left nz
      · rw [ite_eq_right before] at previous
        rw [ite_eq_right (fun h => before h.1)]
        rw [previous, Fin.zero_mul] at gate
        grind
  have whole : (∀ j ≤ 7, cell r.cur (40 + j) = cell params (base + 2 * j)) ↔
      L.cols r.cur 40 8 = paramDigest params base := by
    change _ ↔ (List.range 8).map (fun j => cell r.cur (40 + j)) = (List.range 8).map _
    simp only [List.map_inj_left, List.mem_range, Nat.lt_succ_iff]
  simpa only [whole] using gates 7 (le_refl _)

/-- The product bit of one annotation is one exactly at its address and arity. -/
private theorem hit_of_live (live : Active params events m r) {base bits aux : Nat} {minus arity : F}
    (signed : ∀ j < 8, cell params (base+1+2*j) = -cell params (base+2*j))
    (digest : ∀ e ∈ digestTest m.selector base bits aux, e ∈ m.zeros)
    (length : ∀ e ∈ arityTest m.selector bits minus, e ∈ m.zeros) (neg : minus = -arity) :
    cell r.cur (bits + 26) =
      if L.cols r.cur 40 8 = paramDigest params base ∧ cell r.cur 21 = arity then 1 else 0 := by
  have first := digest_of_live live signed digest
  have second := live.test (value := k minus +ₑ c 21) (bit := bits + 24) (inverse := bits + 25)
    (fun e h => length e (by simp only [arityTest, List.mem_append]; exact .inl h))
  have out := live.poly (e := c (bits + 23) *ₑ c (bits + 24) -ₑ c (bits + 26))
    (length _ (by simp [arityTest]))
  have same : total params r (k minus +ₑ c 21) = 0 ↔ cell r.cur 21 = arity := by
    simp only [total, neg]
    constructor <;> intro h <;> grind
  simp only [same] at second
  simp only [total, first, second] at out
  by_cases a : L.cols r.cur 40 8 = paramDigest params base <;>
    by_cases b : cell r.cur 21 = arity <;> simp only [a, b, ite_true, ite_false, and_true, and_false,
      and_self] at out ⊢ <;> grind

/-- The four comparisons and their sum. -/
theorem hits_of_live (live : Active params events m r) {bits : Nat} (signed : SignedPins params)
    (mem : ∀ e ∈ annotationTests m.selector bits, e ∈ m.zeros) :
    let hit base (arity : F) : F :=
      if L.cols r.cur 40 8 = paramDigest params base ∧ cell r.cur 21 = arity then 1 else 0
    total params r (annotationSum bits) = hit 1552 2 + hit 1584 2 + hit 1616 1 + hit 1648 1 := by
  intro hit
  have at0 := hit_of_live live (arity := 2) (signed 1552 (by simp))
    (fun e h => mem e (by simp only [annotationTests, List.mem_append]; tauto))
    (fun e h => mem e (by simp only [annotationTests, List.mem_append]; tauto)) rfl
  have at1 := hit_of_live live (arity := 2) (signed 1584 (by simp))
    (fun e h => mem e (by simp only [annotationTests, List.mem_append]; tauto))
    (fun e h => mem e (by simp only [annotationTests, List.mem_append]; tauto)) rfl
  have at2 := hit_of_live live (arity := 1) (signed 1616 (by simp))
    (fun e h => mem e (by simp only [annotationTests, List.mem_append]; tauto))
    (fun e h => mem e (by simp only [annotationTests, List.mem_append]; tauto)) rfl
  have at3 := hit_of_live live (arity := 1) (signed 1648 (by simp))
    (fun e h => mem e (by simp only [annotationTests, List.mem_append]; tauto))
    (fun e h => mem e (by simp only [annotationTests, List.mem_append]; tauto)) rfl
  simp only [annotationSum, total, hit, at0, ← at1, ← at2, ← at3]

/-- A sum of four bits that is zero has no bit set; one that is one has one. -/
private theorem four_bits {a b x y : Prop} [Decidable a] [Decidable b] [Decidable x] [Decidable y]
    {s : F} (h : s = (if a then 1 else 0) + (if b then 1 else 0) + (if x then 1 else 0) +
      (if y then 1 else 0)) :
    (s = 0 → ¬a ∧ ¬b ∧ ¬x ∧ ¬y) ∧ (s = 1 → a ∨ b ∨ x ∨ y) := by
  subst s
  by_cases a <;> by_cases b <;> by_cases x <;> by_cases y <;> simp_all

theorem kept_spine {keep : Nat → Prop} {e head : Expr} {args : List Expr} (spine : Spine e head args)
    (h : Kept keep e) : Kept keep head ∧ ∀ x ∈ args, Kept keep x := by
  induction spine with
  | spine_head => exact ⟨h, by simp⟩
  | spine_app f a head args function ih =>
    obtain ⟨headKept, argsKept⟩ := ih h.1
    refine ⟨headKept, fun x mem => ?_⟩
    rcases List.mem_append.mp mem with old | last
    · exact argsKept x old
    · rw [List.mem_singleton.mp last]
      exact h.2

theorem spine_arg_size {e head : Expr} {args : List Expr} (spine : Spine e head args) :
    ∀ x ∈ args, sizeOf x < sizeOf e := by
  induction spine with
  | spine_head => simp
  | spine_app f a head args function ih =>
    intro x mem
    rcases List.mem_append.mp mem with old | last
    · have := ih x old
      simp only [Expr.app.sizeOf_spec]
      omega
    · rw [List.mem_singleton.mp last]
      simp only [Expr.app.sizeOf_spec]
      omega

theorem get_first {xs : List Expr} {x : Expr} (get : Get xs 0 x) : ∃ rest, xs = x :: rest := by
  generalize zero : 0 = i at get
  induction get with
  | get_last p x i len =>
    subst zero
    have : p = [] := by simpa using len
    exact ⟨[], by simp [this]⟩
  | get_prev p x tail i before entry ih =>
    obtain ⟨rest, eq⟩ := ih zero
    exact ⟨rest ++ [tail], by simp [eq]⟩

/-- Only a record of kind three denotes a constant. -/
theorem tag_of_const {d : Decoders} {read : F → Expr} {id : F} {row : Array F} {s : Nat}
    {us : List Level} (h : construct d read id row = .const s us) :
    cell row 9 = 3 ∧ d.slot (cell row 10) = s := by
  unfold construct at h
  dsimp only at h
  split at h <;> simp [Core.Primitive.Literal.expr] at h
  rename_i tag
  exact ⟨Fin.ext tag, h.1⟩

variable {key : OracleCircuit} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {d : Decoders}

theorem strips_of_request (store : Store key params pvs heights traces events d)
    (checked : checkAnnotation key = true) (spines : Spine.ReadsSpine d traces events)
    (gets : Arrays.checkGet key = true) (signed : SignedPins params)
    {annotations : Nat → Option Nat} {e out : F}
    (known : Kept (Known params traces events d annotations) (readExpr d traces e))
    (sent : ((79, [e, out]), (1 : F)) ∈ events) :
    Strips annotations (readExpr d traces e) (readExpr d traces out) := by
  induction rank : sizeOf (readExpr d traces e) using Nat.strong_induction_on generalizing e with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 79 ≠ 2) sent
    simp only [annotationMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      simp only [annotationOther, annotationKeep, annotationStep, annotationRow, List.map_cons,
        List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
    · have spine := spines (live.request (bus := 15) (message := [c 24, c 33, c 17]) (by decide))
      refine .keep spine fun s us head => ?_
      obtain ⟨row, src, ht, _⟩ := Nested.Apps.expr_at store live (start := 33) (by decide)
      have test := live.tag (col := 34) (tag := 3) (bit := 42) (inverse := 43) (by decide)
      have off := live.poly (e := c 42) (by decide)
      simp only [total] at head off
      have tag := ht.symm.trans (tag_of_const (src.symm.trans head)).1
      exact absurd ((test.1 tag).symm.trans off) (by decide)
    · have spine := spines (live.request (bus := 15) (message := [c 48, c 57, c 17]) (by decide))
      have constant := Judgment.Normal.const_read store (live.expr (start := 57) (by decide))
        (live.column (col := 58) (rhs := k 3) (by decide))
      rw [live.column (col := 59) (rhs := c 24) (by decide)] at constant
      have slot := live.record (bus := 7) (start := 24) (width := 24) (by decide)
      have address := Address.read_slot store.batch slot
      have pin : Pinned params (L.cols r.cur 40 8) (annotations (d.slot (cell r.cur 24))) := by
        have kept := (kept_spine spine known).1
        simp only [total] at kept constant
        rw [constant] at kept
        have pin := kept slot rfl
        rwa [address] at pin
      have ⟨length, bound⟩ := live.arrayLength store (start := 17) (by decide)
      have sum := hits_of_live live (bits := 66) signed (fun e h => by
        simp only [annotationKeep, annotationRow, List.mem_append]
        exact .inl (.inr h))
      have none := (four_bits sum).1 (live.poly (by decide))
      obtain ⟨n0, n1, n2, n3⟩ := none
      refine .keep spine fun s us head => ?_
      simp only [total] at head constant
      rw [constant] at head
      obtain ⟨rfl, _⟩ := Expr.const.inj head
      simp only [total, length]
      intro hit
      by_cases a0 : L.cols r.cur 40 8 = paramDigest params 1552
      · rw [pin.optParam a0] at hit
        exact n0 ⟨a0, Fin.ext (Option.some.inj hit).symm⟩
      by_cases a1 : L.cols r.cur 40 8 = paramDigest params 1584
      · rw [pin.autoParam a1] at hit
        exact n1 ⟨a1, Fin.ext (Option.some.inj hit).symm⟩
      by_cases a2 : L.cols r.cur 40 8 = paramDigest params 1616
      · rw [pin.outParam a2] at hit
        exact n2 ⟨a2, Fin.ext (Option.some.inj hit).symm⟩
      by_cases a3 : L.cols r.cur 40 8 = paramDigest params 1648
      · rw [pin.semiOutParam a3] at hit
        exact n3 ⟨a3, Fin.ext (Option.some.inj hit).symm⟩
      rw [pin.other a0 a1 a2 a3] at hit
      cases hit
    · have spine := spines (live.request (bus := 15) (message := [c 48, c 57, c 17]) (by decide))
      have constant := Judgment.Normal.const_read store (live.expr (start := 57) (by decide))
        (live.column (col := 58) (rhs := k 3) (by decide))
      rw [live.column (col := 59) (rhs := c 24) (by decide)] at constant
      have slot := live.record (bus := 7) (start := 24) (width := 24) (by decide)
      have address := Address.read_slot store.batch slot
      obtain ⟨headKept, argsKept⟩ := kept_spine spine known
      have pin : Pinned params (L.cols r.cur 40 8) (annotations (d.slot (cell r.cur 24))) := by
        have kept := headKept
        simp only [total] at kept constant
        rw [constant] at kept
        have pin := kept slot rfl
        rwa [address] at pin
      have ⟨length, bound⟩ := live.arrayLength store (start := 17) (by decide)
      have sum := hits_of_live live (bits := 84) signed (fun e h => by
        simp only [annotationStep, annotationRow, List.mem_append]
        exact .inl (.inr h))
      have total' := live.poly (e := annotationSum 84 -ₑ k 1) (by decide)
      have one : total params r (annotationSum 84) = 1 := by
        change total params r (annotationSum 84) - 1 = 0 at total'
        grind
      obtain ⟨rest, args⟩ := get_first (Arrays.get store.batch store.arrays gets
        (live.request (bus := 8) (message := [c 17, k 0, c 66]) (by decide)) (readExpr d traces))
      change Arrays.readArray d traces (cell r.cur 17) = readExpr d traces (cell r.cur 66) :: rest at args
      have first : readExpr d traces (cell r.cur 66) ∈ Arrays.readArray d traces (cell r.cur 17) := by
        simp [args]
      have inner := ih _ (rank ▸ spine_arg_size spine _ first) (argsKept _ first)
        (live.request (bus := 79) (message := [c 66, c 75]) (by decide)) rfl
      have arity : annotations (d.slot (cell r.cur 24)) = some (cell r.cur 21).val := by
        rcases (four_bits sum).2 one with ⟨h, n⟩ | ⟨h, n⟩ | ⟨h, n⟩ | ⟨h, n⟩ <;> rw [n]
        · exact pin.optParam h
        · exact pin.autoParam h
        · exact pin.outParam h
        · exact pin.semiOutParam h
      simp only [total] at spine constant inner ⊢
      rw [constant, args] at spine
      exact .wrapper spine (by rw [arity, ← args, length]) inner

end VLean.K.Family.Tele
