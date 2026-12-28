import Proof.K.Nested.Leq.Rows

/-! Interpretation of the guarded shape tests and failing equality witnesses
used by the seven comparison rows that reach con-leche's `imaxRules`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Leq
open Swirl LevelMax Expressions CoreSoundness Substitution
open LevelNorm (on eq need)
open Judgment.Normal (tagTests)
open VLean.K.Nested.Levels (Live.column Live.need clNeq_of_request)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "L(" traces ", " id ")" => namedLevel (K.Levels.read traces id)

def kindCode : ConLeche.Level → F
  | .zero => 0
  | .param _ => 1
  | .succ _ => 2
  | .max .. => 3
  | .imax .. => 4

def rightKindCode : ConLeche.Level → F
  | .imax _ b => kindCode b
  | _ => 0

def flag (a b : F) : F := if a = b then 1 else 0

theorem shape_kind {read : F → Level} {id kind x y : F} (shape : Shape read id kind x y) :
    kind = kindCode (namedLevel (read id)) := by
  cases shape <;> simp_all [namedLevel, CoreSoundness.level, kindCode]

private theorem flag_bits (a b : F) : flag a b = 0 ∨ flag a b = 1 := by
  unfold flag
  split <;> simp

private theorem three_flags {a b d : F}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hd : d = 0 ∨ d = 1)
    (sum : a + b + d = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first | exact ⟨rfl, rfl, rfl⟩ | (revert sum; decide)

private theorem testFlag {events : List Event} {m : Member} {params : Array F} {row : Frame}
    (live : Live events m params row) {kind bit inv : Nat} {tag : F}
    (mem : ∀ p ∈ tagTests m.selector (if tag == 0 then c kind else .add (k (-tag)) (c kind)) bit inv,
      p ∈ m.zeros) : cell row.cur bit = flag (cell row.cur kind) tag := by
  have info := test live mem
  by_cases same : tag = 0
  · subst tag
    exact info
  · simp only [beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ite_false, total] at info
    simpa only [flag, show -tag + cell row.cur kind = 0 ↔ cell row.cur kind = tag by grind] using info

private theorem gatedTest {events : List Event} {m : Member} {params : Array F} {row : Frame}
    (live : Live events m params row) {gate kind bit prod : Nat} {tag : F}
    (checked : ∀ p ∈ gatedTestZeros m.selector gate kind bit prod tag, p ∈ m.zeros) (bitGate : cell row.cur gate = 0 ∨ cell row.cur gate = 1) :
    cell row.cur (bit + 2) = cell row.cur gate * flag (cell row.cur kind) tag := by
  -- The product column is zero when the record is read. The inverse then
  -- forces the indicator to one on a matching kind.
  have copy := live.gated (poly := .sub (.mul (c gate) (c bit)) (c (bit + 2)))
    (checked _ (by simp [gatedTestZeros, selectGate, on]))
  simp only [total] at copy
  have out := (eq_of_sub copy).symm
  by_cases off : cell row.cur gate = 0
  · simp [out, off]
  have gateOn := bitGate.resolve_left off
  have p := live.gatedBy (gate := gate) (poly := c prod) (checked _ (by simp [gatedTestZeros, selectGate, on])) gateOn
  have inv := live.gatedBy (gate := gate) (poly := .sub (c (prod + 1)) (.add (k 1) (.mul (c bit) (k (-1)))))
    (checked _ (by simp [gatedTestZeros, selectGate, on])) gateOn
  have testProd := live.gated (poly := .sub (.mul (.add (k (-tag)) (c kind)) (c bit)) (c prod))
    (checked _ (by simp [gatedTestZeros, selectGate, on]))
  have testInv := live.gated (poly := .sub (.mul (.add (k (-tag)) (c kind)) (c (bit + 1))) (c (prod + 1)))
    (checked _ (by simp [gatedTestZeros, selectGate, on]))
  simp only [total] at p inv testProd testInv
  have bitEq : cell row.cur bit = flag (cell row.cur kind) tag := by
    by_cases same : cell row.cur kind = tag
    · have z := shift_of_eq same
      simp only [z, Fin.zero_mul] at testInv
      simp [flag, same]
      grind
    · have nz : -tag + cell row.cur kind ≠ 0 := fun h => same (eq_of_shift h)
      have productZero := eq_of_sub testProd
      rw [p] at productZero
      simp [flag, same, ((babyBear_mul_eq_zero _ _).mp productZero).resolve_left nz]
  rw [out, bitEq]

private structure ShapeFacts (row : Frame) (base : Nat) (u : ConLeche.Level) : Prop where
  zero : cell row.cur base = flag (kindCode u) 0
  param : cell row.cur (base + 2) = flag (kindCode u) 1
  succ : cell row.cur (base + 4) = flag (kindCode u) 2
  max : cell row.cur (base + 6) = flag (kindCode u) 3
  imax : cell row.cur (base + 8) = flag (kindCode u) 4
  childGate : cell row.cur (base + 10) = flag (kindCode u) 4
  rightParam : cell row.cur (base + 19) = flag (rightKindCode u) 1
  rightIMax : cell row.cur (base + 22) = flag (rightKindCode u) 4
  rightMax : cell row.cur (base + 25) = flag (rightKindCode u) 3

private theorem rightFlag {read : F → Level} {id kind x y : F}
    (outer : Shape read id kind x y) {tag : F} (notZero : tag ≠ 0)
    (childKind : F)
    (inner : kind = 4 → childKind = kindCode (namedLevel (read y))) :
    flag kind 4 * flag childKind tag = flag (rightKindCode (namedLevel (read id))) tag := by
  by_cases hi : kind = 4
  · rw [read_imax outer hi, inner hi]
    by_cases same : kindCode (namedLevel (read y)) = tag <;> simp [rightKindCode, flag, hi, same]
  · cases outer <;> simp_all [rightKindCode, flag, namedLevel, CoreSoundness.level, Ne.symm]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem shapeFacts (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true)
    {m : Member} {row : Frame} (live : Live events m params row)
    {id kind x y base products : Nat}
    (shape : Shape (K.Levels.read traces) (cell row.cur id) (cell row.cur kind)
      (cell row.cur x) (cell row.cur y))
    (zeros : ∀ p ∈ shapeZeros m.selector kind base products, p ∈ m.zeros)
    (read : shapeRead m.selector y base ∈ m.requests) :
    ShapeFacts row base (L(traces, cell row.cur id)) := by
  have kindEq := shape_kind shape
  have z0 := testFlag live (tag := 0) (kind := kind) (bit := base) (inv := base + 1)
    (fun p h => zeros p (by simp [shapeZeros]; simp at h; tauto))
  have z1 := testFlag live (tag := 1) (kind := kind) (bit := base + 2) (inv := base + 3)
    (fun p h => zeros p (by simp [shapeZeros]; simp at h; tauto))
  have z2 := testFlag live (tag := 2) (kind := kind) (bit := base + 4) (inv := base + 5)
    (fun p h => zeros p (by simp [shapeZeros]; simp at h; tauto))
  have z3 := testFlag live (tag := 3) (kind := kind) (bit := base + 6) (inv := base + 7)
    (fun p h => zeros p (by simp [shapeZeros]; simp at h; tauto))
  have z4 := testFlag live (tag := 4) (kind := kind) (bit := base + 8) (inv := base + 9)
    (fun p h => zeros p (by simp [shapeZeros]; simp at h; tauto))
  have gate := Live.column live (col := base + 8) (rhs := c (base + 10))
    (zeros _ (by simp [shapeZeros]))
  have gateEq : cell row.cur (base + 10) = flag (cell row.cur kind) 4 := gate.symm.trans z4
  have child (hi : cell row.cur kind = 4) :
      cell row.cur (base + 11) = kindCode (L(traces, cell row.cur y)) := by
    have active : cell row.cur (base + 10) = 1 := by simp [gateEq, flag, hi]
    have sent := live.request read (activeGate live active)
    exact shape_kind (record batch levelStore sent).shape
  have right (tag : F) (nz : tag ≠ 0) (bit prod : Nat)
      (mem : ∀ p ∈ gatedTestZeros m.selector (base + 10) (base + 11) bit prod tag, p ∈ m.zeros) :
      cell row.cur (bit + 2) = flag (rightKindCode (L(traces, cell row.cur id))) tag := by
    rw [gatedTest live mem (by rw [gateEq]; exact flag_bits _ _), gateEq]
    exact rightFlag shape nz _ child
  refine ⟨kindEq ▸ z0, kindEq ▸ z1, kindEq ▸ z2, kindEq ▸ z3, kindEq ▸ z4, kindEq ▸ gateEq,
    right 1 (by decide) (base + 17) products ?_, right 4 (by decide) (base + 20) (products + 2) ?_,
    right 3 (by decide) (base + 23) (products + 4) ?_⟩
  all_goals
    intro p hp
    apply zeros
    simp [shapeZeros, hp]

private theorem rest_imax (n : Nat) (l r : ConLeche.Level) (d : Int)
    (ls : kindCode l ≠ 2) (lm : kindCode l ≠ 3) (rs : kindCode r ≠ 2)
    (low : kindCode l = 0 ∨ kindCode l = 1 → kindCode r = 4)
    (lz : l = .zero → d < 0) (rz : r = .zero → 0 ≤ d)
    (unequal : ∀ a b x y, l = .imax a b → r = .imax x y → ¬ (a = x ∧ b = y ∧ 0 ≤ d)) :
    ConLeche.Level.leqCore (n + 1) l r d = ConLeche.Level.imaxRules n l r d := by
  rw [zero_rest n l r d lz rz]
  cases l <;> cases r <;>
    simp_all [kindCode, ConLeche.Level.rest, Bool.and_eq_true, Fin.ext_iff]

private theorem flag_ne {a tag : F} (h : flag a tag = 0) : a ≠ tag := by
  intro eq
  simp [flag, eq] at h

private theorem flag_yes {a tag : F} (h : flag a tag = 1) : a = tag := by
  by_contra ne
  simp [flag, ne] at h

private theorem low_kind {l r : ConLeche.Level}
    (h : (flag (kindCode l) 0 + flag (kindCode l) 1) * (1 + flag (kindCode r) 4 * -1) = 0) :
    kindCode l = 0 ∨ kindCode l = 1 → kindCode r = 4 := by
  cases l <;> cases r <;> simp [kindCode, flag, Fin.ext_iff] at h ⊢

private theorem noRight {params : Array F} {row : Frame} {base : Nat} {u : ConLeche.Level}
    (facts : ShapeFacts row base u) (h : total params row (anyRight base) = 0) :
    rightKindCode u ≠ 1 ∧ rightKindCode u ≠ 4 ∧ rightKindCode u ≠ 3 := by
  simp only [anyRight, total, facts.rightParam, facts.rightIMax, facts.rightMax] at h
  obtain ⟨p, i, m⟩ := three_flags (flag_bits _ _) (flag_bits _ _) (flag_bits _ _) h
  exact ⟨flag_ne p, flag_ne i, flag_ne m⟩

private theorem imaxRules_right_param (n : Nat) (l a : ConLeche.Level) (p : ConLeche.Name) (d : Int)
    (h : rightKindCode l ≠ 1) :
    ConLeche.Level.imaxRules n l (.imax a (.param p)) d =
      ConLeche.Level.byCases n p l (.imax a (.param p)) d := by
  cases l <;> try simp [ConLeche.Level.imaxRules]
  case imax x y => cases y <;> simp_all [rightKindCode, kindCode, Fin.ext_iff, ConLeche.Level.imaxRules]

private theorem imaxRules_left_imax (n : Nat) (a x y r : ConLeche.Level) (d : Int)
    (h : rightKindCode r ≠ 1) :
    ConLeche.Level.imaxRules n (.imax a (.imax x y)) r d =
      ConLeche.Level.leqCore n (.max (.imax a y) (.imax x y)) r d := by
  cases r <;> try simp [ConLeche.Level.imaxRules]
  case imax j b => cases b <;> simp_all [rightKindCode, kindCode, Fin.ext_iff, ConLeche.Level.imaxRules]

private theorem imaxRules_left_max (n : Nat) (a x y r : ConLeche.Level) (d : Int)
    (h : rightKindCode r ≠ 1) :
    ConLeche.Level.imaxRules n (.imax a (.max x y)) r d =
      ConLeche.Level.leqCore n (ConLeche.Level.max (.imax a x) (.imax a y)).simplify r d := by
  cases r <;> try simp [ConLeche.Level.imaxRules]
  case imax j b => cases b <;> simp_all [rightKindCode, kindCode, Fin.ext_iff, ConLeche.Level.imaxRules]

private theorem imaxRules_right_imax (n : Nat) (l a x y : ConLeche.Level) (d : Int)
    (h : rightKindCode l ≠ 1 ∧ rightKindCode l ≠ 4 ∧ rightKindCode l ≠ 3) :
    ConLeche.Level.imaxRules n l (.imax a (.imax x y)) d =
      ConLeche.Level.leqCore n l (.max (.imax a y) (.imax x y)) d := by
  cases l <;> try simp [ConLeche.Level.imaxRules]
  case imax j b => cases b <;> simp_all [rightKindCode, kindCode, Fin.ext_iff, ConLeche.Level.imaxRules]

private theorem imaxRules_right_max (n : Nat) (l a x y : ConLeche.Level) (d : Int)
    (h : rightKindCode l ≠ 1 ∧ rightKindCode l ≠ 4 ∧ rightKindCode l ≠ 3) :
    ConLeche.Level.imaxRules n l (.imax a (.max x y)) d =
      ConLeche.Level.leqCore n l (ConLeche.Level.max (.imax a x) (.imax a y)).simplify d := by
  cases l <;> try simp [ConLeche.Level.imaxRules]
  case imax j b => cases b <;> simp_all [rightKindCode, kindCode, Fin.ext_iff, ConLeche.Level.imaxRules]

private theorem inactive_shapes {u : ConLeche.Level}
    (h : rightKindCode u ≠ 1 ∧ rightKindCode u ≠ 4 ∧ rightKindCode u ≠ 3) :
    u = .zero ∨ (∃ p, u = .param p) ∨ (∃ a, u = .succ a) ∨
      (∃ a b, u = .max a b) ∨ (∃ a, u = .imax a .zero) ∨
      (∃ a b, u = .imax a (.succ b)) := by
  cases u with
  | zero => exact Or.inl rfl
  | param p => exact Or.inr (Or.inl ⟨p, rfl⟩)
  | succ a => exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  | max a b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)))
  | imax a b =>
    cases b <;> simp [rightKindCode, kindCode, Fin.ext_iff] at h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, _, rfl⟩))))

private theorem imaxRules_none (n : Nat) (l r : ConLeche.Level) (d : Int)
    (hl : rightKindCode l ≠ 1 ∧ rightKindCode l ≠ 4 ∧ rightKindCode l ≠ 3)
    (hr : rightKindCode r ≠ 1 ∧ rightKindCode r ≠ 4 ∧ rightKindCode r ≠ 3) :
    ConLeche.Level.imaxRules n l r d = none := by
  rcases inactive_shapes hl with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases inactive_shapes hr with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp [ConLeche.Level.imaxRules]

private theorem imax_row_guards (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (neq : Nested.Levels.checkClNeq key = true)
    {sel ri lo : Nat} {res : Swirl.Expr} {zs : List Swirl.Expr} {reqs : List Interaction}
    {row : Frame} (live : Live events (imaxMember sel ri lo res zs reqs) params row) :
    let l := L(traces, cell row.cur 124)
    let r := L(traces, cell row.cur ri)
    let d := levelDiff (cell row.cur 118)
    ShapeFacts row (lo + 6) l ∧ ShapeFacts row (lo + 6 + 26) r ∧
      ∀ n, ConLeche.Level.leqCore (n + 1) l r d = ConLeche.Level.imaxRules n l r d := by
  let left := lo + 6
  let right := left + 26
  let l := L(traces, cell row.cur 124)
  let r := L(traces, cell row.cur ri)
  let d := levelDiff (cell row.cur 118)
  change ShapeFacts row left l ∧ ShapeFacts row right r ∧
    ∀ n, ConLeche.Level.leqCore (n + 1) l r d = ConLeche.Level.imaxRules n l r d
  have ls := (selectedRecord live batch levelStore (start := 124)
    (by simp [imaxMember, positive, comparisonMember])).shape
  have rs := (selectedRecord live batch levelStore (start := ri)
    (by simp [imaxMember, positive, comparisonMember])).shape
  have lf : ShapeFacts row left l := shapeFacts batch levelStore live ls
    (products := 404) (fun p h => by
      simp only [imaxMember, positive, comparisonMember, List.mem_append]
      exact Or.inl (Or.inl (Or.inl h)))
    (by simp [imaxMember, positive, comparisonMember, left])
  have rf : ShapeFacts row right r := shapeFacts batch levelStore live rs
    (products := 410) (fun p h => by
      simp only [imaxMember, positive, comparisonMember, List.mem_append]
      exact Or.inl (Or.inl (Or.inr h)))
    (by simp [imaxMember, positive, comparisonMember, right, left])
  have poly {p : Swirl.Expr} (mem : on sel p ∈ imaxGuards sel left right (lo - 3)) :
      total params row p = 0 :=
    live.gated (by simp [imaxMember, positive, comparisonMember, left, right] at mem ⊢; tauto)
  have col {col : Nat} {rhs : Swirl.Expr} (mem : eq sel col rhs ∈ imaxGuards sel left right (lo - 3)) :
      cell row.cur col = total params row rhs :=
    Live.column live (by simp [imaxMember, positive, comparisonMember, left, right] at mem ⊢; tauto)
  have neg {lo' gate : Nat} (mem : splitAt (selectGate sel gate) diffNeg lo' ∈
      (imaxMember sel ri lo res zs reqs).splits) (active : cell row.cur gate = 1) : d < 0 :=
    row_neg live (bound_diff live (by simp [imaxMember, positive, comparisonMember])) mem (activeGate live active)
  have lzero (h : l = .zero) : d < 0 := by
    have bit := col (col := left) (rhs := c (right + 27)) (by simp [imaxGuards])
    have active : cell row.cur (right + 27) = 1 := by
      change cell row.cur left = cell row.cur (right + 27) at bit
      rw [← bit, lf.zero, h]
      rfl
    exact neg (lo' := right + 28) (by simp [imaxMember, positive, comparisonMember, left, right]) active
  have rzero (h : r = .zero) : 0 ≤ d := by
    have bit := col (col := right) (rhs := c (right + 30)) (by simp [imaxGuards])
    have active : cell row.cur (right + 30) = 1 := by
      change cell row.cur right = cell row.cur (right + 30) at bit
      rw [← bit, rf.zero, h]
      rfl
    exact row_nonneg live (lo := right + 31) (by simp [imaxMember, positive, comparisonMember, left, right])
      (activeGate live active)
  have sl := poly (p := c (left + 4)) (by simp [imaxGuards])
  have ml := poly (p := c (left + 6)) (by simp [imaxGuards])
  have sr := poly (p := c (right + 4)) (by simp [imaxGuards])
  have low := poly (p := .sub (.mul (.add (c left) (c (left + 2)))
    (.add (k 1) (.mul (c (right + 8)) (k (-1))))) (c (right + 26))) (by simp [imaxGuards])
  have off := poly (p := c (right + 26)) (by simp [imaxGuards])
  simp only [total, lf.succ, lf.max, rf.succ, lf.zero, lf.param, rf.imax] at sl ml sr low off
  have lowEq := eq_of_sub low
  rw [off] at lowEq
  refine ⟨lf, rf, fun n => rest_imax n l r d (flag_ne sl) (flag_ne ml) (flag_ne sr)
    (low_kind lowEq) lzero rzero ?_⟩
  intro a b x y hl hr ⟨ex, ey, nonneg⟩
  have leftShape := read_imax ls (by rw [shape_kind ls]; exact congrArg kindCode hl)
  have rightShape := read_imax rs (by rw [shape_kind rs]; exact congrArg kindCode hr)
  have childrenL := ConLeche.Level.imax.inj (leftShape.symm.trans hl)
  have childrenR := ConLeche.Level.imax.inj (rightShape.symm.trans hr)
  have exRead := namedLevel_injective (childrenL.1.trans (ex.trans childrenR.1.symm))
  have eyRead := namedLevel_injective (childrenL.2.trans (ey.trans childrenR.2.symm))
  have both := poly (p := .sub (.mul (c (left + 8)) (c (right + 8))) (c (right + 33)))
    (by simp [imaxGuards])
  simp only [total, lf.imax, rf.imax, hl, hr] at both
  have bothOn : cell row.cur (right + 33) = 1 := (eq_of_sub both).symm
  have witnessSum := poly (p := .sub (.add (.add (c (right + 36)) (c (right + 39))) (c (right + 42)))
    (c (right + 33))) (by simp [imaxGuards, Nat.add_assoc])
  let witness := lo - 3
  have isBit (i : Nat) (tag : F) (mem : ∀ p ∈ tagTests sel (.add (k (-tag)) (c witness))
      (right + i) (right + (i + 1)), p ∈ imaxGuards sel left right witness)
      (copy : eq sel (right + i) (c (right + (i + 2))) ∈ imaxGuards sel left right witness) :
      cell row.cur (right + (i + 2)) = 0 ∨ cell row.cur (right + (i + 2)) = 1 := by
    have bit := test live (value := .add (k (-tag)) (c witness)) (bit := right + i)
      (inverse := right + (i + 1)) (fun p h => by
        have hp := mem p h
        simp [imaxMember, positive, comparisonMember, left, right, witness] at hp ⊢
        tauto)
    have copyEq : cell row.cur (right + i) = cell row.cur (right + (i + 2)) := col copy
    rw [← copyEq, bit]
    split <;> simp
  have w1 := isBit 34 1 (fun _ h => by simp [imaxGuards, Nat.add_assoc, h])
    (by simp [imaxGuards, Nat.add_assoc])
  have w2 := isBit 37 2 (fun _ h => by simp [imaxGuards, Nat.add_assoc, h])
    (by simp [imaxGuards, Nat.add_assoc])
  have w3 := isBit 40 3 (fun _ h => by simp [imaxGuards, Nat.add_assoc, h])
    (by simp [imaxGuards, Nat.add_assoc])
  have w1off := w1.resolve_right (fun active =>
    clNeq_of_request batch levelStore neq
      (live.request (bus := 217) (message := [c 126, c (ri + 2)])
        (by simp [imaxMember, positive, comparisonMember, left, right]) (activeGate live active)) exRead)
  have w2off := w2.resolve_right (fun active =>
    clNeq_of_request batch levelStore neq
      (live.request (bus := 217) (message := [c 127, c (ri + 3)])
        (by simp [imaxMember, positive, comparisonMember, left, right]) (activeGate live active)) eyRead)
  have w3off := w3.resolve_right (fun active =>
    (Int.not_lt.mpr nonneg) (neg (lo' := right + 43)
      (by simp [imaxMember, positive, comparisonMember, left, right]) active))
  simp only [total, w1off, w2off, w3off, bothOn] at witnessSum
  exact (by decide : (0 : F) + 0 + 0 - 1 ≠ 0) witnessSum

private theorem linkedShape (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true)
    {m : Member} {row : Frame} (live : Live events m params row) {id fields : Nat}
    (mem : (⟨4, c id :: (List.range' fields 6).map c, c m.selector, 1⟩ : Interaction) ∈ m.requests) :
    Shape (K.Levels.read traces) (cell row.cur id) (cell row.cur fields)
      (cell row.cur (fields + 1)) (cell row.cur (fields + 2)) :=
  (record batch levelStore (live.request mem live.selected)).shape

private theorem outer_imax {read : F → Level} {id kind x y : F}
    (shape : Shape read id kind x y) {tag : F} (nz : tag ≠ 0)
    (h : rightKindCode (namedLevel (read id)) = tag) :
    namedLevel (read id) = .imax (namedLevel (read x)) (namedLevel (read y)) := by
  apply read_imax shape
  cases shape <;> simp_all [namedLevel, CoreSoundness.level, rightKindCode, Ne.symm]

private theorem inner_kind {a b : ConLeche.Level} {t : F}
    (h : rightKindCode (.imax a b) = t) : kindCode b = t := h

private theorem decoded_expansion (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true)
    {m : Member} {row : Frame} (live : Live events m params row) {root firstFields secondFields a b x y : Nat}
    (rootRead : levelRecord (c m.selector) root ∈ m.requests)
    (firstRead : (⟨4, c (root + 2) :: (List.range' firstFields 6).map c, c m.selector, 1⟩ : Interaction) ∈ m.requests)
    (secondRead : (⟨4, c (root + 3) :: (List.range' secondFields 6).map c, c m.selector, 1⟩ : Interaction) ∈ m.requests)
    (rootTag : eq m.selector (root + 1) (k 3) ∈ m.zeros)
    (firstTag : eq m.selector firstFields (k 4) ∈ m.zeros)
    (secondTag : eq m.selector secondFields (k 4) ∈ m.zeros)
    (firstLeft : eq m.selector (firstFields + 1) (c a) ∈ m.zeros)
    (firstRight : eq m.selector (firstFields + 2) (c b) ∈ m.zeros)
    (secondLeft : eq m.selector (secondFields + 1) (c x) ∈ m.zeros)
    (secondRight : eq m.selector (secondFields + 2) (c y) ∈ m.zeros) :
    L(traces, cell row.cur root) =
      .max (.imax (L(traces, cell row.cur a)) (L(traces, cell row.cur b)))
        (.imax (L(traces, cell row.cur x)) (L(traces, cell row.cur y))) := by
  have rootEq := read_max (selectedRecord live batch levelStore rootRead).shape (Live.column live rootTag)
  have firstEq := read_imax (linkedShape batch levelStore live firstRead) (Live.column live firstTag)
  have secondEq := read_imax (linkedShape batch levelStore live secondRead) (Live.column live secondTag)
  rw [rootEq, firstEq, secondEq, Live.column live firstLeft, Live.column live firstRight,
    Live.column live secondLeft, Live.column live secondRight]
  rfl

def imaxMembers : List Member :=
  [imaxParamLeft, imaxParamRight, imaxIMaxLeft, imaxMaxLeft, imaxIMaxRight, imaxMaxRight, imaxNone]

theorem imax_of_row (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (neq : Nested.Levels.checkClNeq key = true)
    (subst1 : checkSubst1 key = true) (byCases : checkByCases key = true) (simpReads : ReadsClSimp traces events)
    {m : Member} {row : Frame} (live : Live events m params row) (member : m ∈ imaxMembers)
    {f l r d res : F} (message : [f, l, r, d, res] = m.message.map (total params row))
    (earlier : ∀ {g : F}, g.val < f.val → ReadsClLeqAt traces events g) :
    levelResultCode (ConLeche.Level.leqCore f.val (L(traces, l)) (L(traces, r)) (levelDiff d)) = res := by
  simp only [imaxMembers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (change [f, l, r, d, res] = [cell row.cur 121, cell row.cur 124, _, cell row.cur 118, _] at message
     simp only [List.cons.injEq, and_true] at message
     obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
     have step : (cell row.cur 121).val = (total params row prev).val + 1 := by
       first | exact fuel_step live (lo := 148) (by decide)
             | exact fuel_step live (lo := 155) (by decide)
             | exact fuel_step live (lo := 162) (by decide)
             | exact fuel_step live (lo := 145) (by decide)
     have readEarlier : ReadsClLeqAt traces events (total params row prev) := earlier (by omega)
     obtain ⟨lf, rf, go⟩ := imax_row_guards batch levelStore neq live
     simp only [total]
     rw [step, go])
  · have lhs := (selectedRecord live batch levelStore (start := 124) (by decide)).shape
    have param := flag_yes (lf.rightParam.symm.trans (Live.column live (col := 169) (rhs := k 1) (by decide)))
    have outer := outer_imax lhs (by decide) param
    rw [outer] at param
    have inner := linkedShape batch levelStore live (id := 127) (fields := 221) (by decide)
    have innerTag := (shape_kind inner).trans (inner_kind param)
    have decoded := read_param inner innerTag
    have result := clByCases_of_request_at batch levelStore subst1 byCases simpReads readEarlier
      (Live.need live (bus := 220) (message := [prev, c 222, c 124, c 131, c 118, c 138]) (by decide))
    rw [outer, decoded, ConLeche.Level.imaxRules, ← decoded, ← outer]
    exact result
  · have rhs := (selectedRecord live batch levelStore (start := 131) (by decide)).shape
    have skipLeft := flag_ne (lf.rightParam.symm.trans (live.gated (by decide : on 59 (c 169) ∈ imaxParamRight.zeros)))
    have param := flag_yes (rf.rightParam.symm.trans (Live.column live (col := 195) (rhs := k 1) (by decide)))
    have outer := outer_imax rhs (by decide) param
    rw [outer] at param
    have inner := linkedShape batch levelStore live (id := 134) (fields := 221) (by decide)
    have innerTag := (shape_kind inner).trans (inner_kind param)
    have decoded := read_param inner innerTag
    have result := clByCases_of_request_at batch levelStore subst1 byCases simpReads readEarlier
      (Live.need live (bus := 220) (message := [prev, c 222, c 124, c 131, c 118, c 138]) (by decide))
    rw [outer, decoded, imaxRules_right_param _ _ _ _ _ skipLeft, ← decoded, ← outer]
    exact result
  · have lhs := (selectedRecord live batch levelStore (start := 124) (by decide)).shape
    have skipRight := flag_ne (rf.rightParam.symm.trans (live.gated (by decide : on 60 (c 202) ∈ imaxIMaxLeft.zeros)))
    have tag := flag_yes (lf.rightIMax.symm.trans (Live.column live (col := 179) (rhs := k 1) (by decide)))
    have outer := outer_imax lhs (by decide) tag
    rw [outer] at tag
    have inner := linkedShape batch levelStore live (id := 127) (fields := 228) (by decide)
    have decoded := read_imax inner ((shape_kind inner).trans (inner_kind tag))
    have expansionEq := decoded_expansion batch levelStore live (root := 131)
      (firstFields := 234) (secondFields := 240) (a := 126) (b := 230) (x := 229) (y := 230)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    rw [outer, decoded, imaxRules_left_imax _ _ _ _ _ _ skipRight, ← expansionEq]
    exact readEarlier (Live.need live (bus := 212) (message := [prev, c 131, c 138, c 118, c 145]) (by decide))
  · have lhs := (selectedRecord live batch levelStore (start := 124) (by decide)).shape
    have skipRight := flag_ne (rf.rightParam.symm.trans (live.gated (by decide : on 61 (c 209) ∈ imaxMaxLeft.zeros)))
    have tag := flag_yes (lf.rightMax.symm.trans (Live.column live (col := 189) (rhs := k 1) (by decide)))
    have outer := outer_imax lhs (by decide) tag
    rw [outer] at tag
    have inner := linkedShape batch levelStore live (id := 127) (fields := 235) (by decide)
    have decoded := read_max inner ((shape_kind inner).trans (inner_kind tag))
    have expansionEq := decoded_expansion batch levelStore live (root := 131)
      (firstFields := 241) (secondFields := 247) (a := 126) (b := 236) (x := 126) (y := 237)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have simplified : L(traces, cell row.cur 138) = (L(traces, cell row.cur 131)).simplify :=
      simpReads (Live.need live (bus := 211) (message := [c 131, c 138]) (by decide))
    rw [outer, decoded, imaxRules_left_max _ _ _ _ _ _ skipRight, ← expansionEq, ← simplified]
    exact readEarlier (Live.need live (bus := 212) (message := [prev, c 138, c 145, c 118, c 152]) (by decide))
  · have rhs := (selectedRecord live batch levelStore (start := 131) (by decide)).shape
    have skipLeft := noRight lf (live.gated (by decide : on 62 (anyRight 157) ∈ imaxIMaxRight.zeros))
    have tag := flag_yes (rf.rightIMax.symm.trans (Live.column live (col := 205) (rhs := k 1) (by decide)))
    have outer := outer_imax rhs (by decide) tag
    rw [outer] at tag
    have inner := linkedShape batch levelStore live (id := 134) (fields := 228) (by decide)
    have decoded := read_imax inner ((shape_kind inner).trans (inner_kind tag))
    have expansionEq := decoded_expansion batch levelStore live (root := 138)
      (firstFields := 234) (secondFields := 240) (a := 133) (b := 230) (x := 229) (y := 230)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    rw [outer, decoded, imaxRules_right_imax _ _ _ _ _ _ skipLeft, ← expansionEq]
    exact readEarlier (Live.need live (bus := 212) (message := [prev, c 124, c 138, c 118, c 145]) (by decide))
  · have rhs := (selectedRecord live batch levelStore (start := 145) (by decide)).shape
    have skipLeft := noRight lf (live.gated (by decide : on 63 (anyRight 164) ∈ imaxMaxRight.zeros))
    have tag := flag_yes (rf.rightMax.symm.trans (Live.column live (col := 215) (rhs := k 1) (by decide)))
    have outer := outer_imax rhs (by decide) tag
    rw [outer] at tag
    have inner := linkedShape batch levelStore live (id := 148) (fields := 235) (by decide)
    have decoded := read_max inner ((shape_kind inner).trans (inner_kind tag))
    have expansionEq := decoded_expansion batch levelStore live (root := 131)
      (firstFields := 241) (secondFields := 247) (a := 147) (b := 236) (x := 147) (y := 237)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have simplified : L(traces, cell row.cur 138) = (L(traces, cell row.cur 131)).simplify :=
      simpReads (Live.need live (bus := 211) (message := [c 131, c 138]) (by decide))
    rw [outer, decoded, imaxRules_right_max _ _ _ _ _ _ skipLeft, ← expansionEq, ← simplified]
    exact readEarlier (Live.need live (bus := 212) (message := [prev, c 124, c 138, c 118, c 152]) (by decide))
  · have hl := noRight lf (live.gated (by decide : on 64 (anyRight 147) ∈ imaxNone.zeros))
    have hr := noRight rf (live.gated (by decide : on 64 (anyRight 173) ∈ imaxNone.zeros))
    rw [imaxRules_none _ _ _ _ hl hr]
    rfl

end VLean.K.Nested.Leq
