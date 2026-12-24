import Proof.K.Family.Direct.Constructors
import Proof.CoreSoundness.RecursorConversion

/-! The premise on the constructor loop can hold, with the three requests of
the admission row and a constructor of each form.

The type is `T : Type` with `z : T`, `s : T → T` and `p : Prop → T`. The
expression store holds the recursor's type, the constants and the right-hand
sides, and the array store holds the array of constructors. The log has the
two compressions of each constructor's address and no collision.

This says nothing about whether a batch of the exported key has such a loop.
That is the subject of the rows of AIR 214. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl J0 Core Core.Families Expressions

/-- An expression row of arity class 0: its sequence number, its kind and two
payload columns. -/
private def row (seq kind x y : F) : Array F := #[1, seq, 0, 0, 0, 0, 0, 0, 0, kind, x, y, 0]

/-- The stored terms. Row `j` has the identifier `4 * j`. The levels 0, 1 and
2 are `0`, `1` and the recursor's parameter. -/
private def terms : Trace := #[
  row 0 3 10 0,      -- T
  row 1 2 1 0,       -- Type
  row 2 2 0 0,       -- Prop
  row 3 2 2 0,       -- Sort u
  row 4 3 11 0,      -- z
  row 5 3 12 0,      -- s
  row 6 3 13 0,      -- p
  row 7 3 14 1,      -- the recursor at its parameter
  row 8 6 0 0,       -- T → T
  row 9 6 8 0,       -- Prop → T
  row 10 6 0 12,     -- the motive, T → Sort u
  row 11 0 0 0,
  row 12 0 1 0,
  row 13 0 2 0,
  row 14 0 3 0,
  row 15 0 4 0,
  row 16 4 44 16,    -- the minor premise of z
  row 17 4 52 44,
  row 18 4 20 48,
  row 19 4 56 72,
  row 20 6 68 76,
  row 21 6 0 80,     -- the minor premise of s
  row 22 4 24 44,
  row 23 4 56 88,
  row 24 6 8 92,     -- the minor premise of p
  row 25 4 60 44,
  row 26 6 0 100,    -- the result
  row 27 6 96 104,
  row 28 6 84 108,
  row 29 6 64 112,
  row 30 6 40 116,   -- the recursor's type
  row 31 5 96 52,
  row 32 5 84 124,
  row 33 5 64 128,
  row 34 5 40 132,   -- the right-hand side of z
  row 35 4 28 60,
  row 36 4 140 56,
  row 37 4 144 52,
  row 38 4 148 48,
  row 39 4 152 44,   -- the recursive call
  row 40 4 68 156,
  row 41 5 0 160,
  row 42 5 96 164,
  row 43 5 84 168,
  row 44 5 64 172,
  row 45 5 40 176,   -- the right-hand side of s
  row 46 4 48 44,
  row 47 5 8 184,
  row 48 5 96 188,
  row 49 5 84 192,
  row 50 5 64 196,
  row 51 5 40 200]   -- the right-hand side of p

/-- The arrays `[z]`, `[z, s]` and `[z, s, p]`. -/
private def arrays : Trace :=
  #[#[1, 10, 0, 0, 0, 0, 0, 1, 5, 16], #[1, 11, 0, 0, 0, 0, 0, 1, 10, 20],
    #[1, 12, 0, 0, 0, 0, 0, 1, 11, 24]]

private def store : List (Option Trace) :=
  List.replicate 9 none ++ some arrays :: List.replicate 36 none ++ [some terms]

private theorem index_val (j : Fin 52) : (ofNat j.val * 4 : F).val = 4 * j.val ∧
    (Stores.Store.index (.expr 0) (cell (frameAt terms #[] j.val).cur 1)).val = 4 * j.val ∧
    cell (frameAt terms #[] j.val).cur 0 = 1 := by
  revert j; decide

private theorem rowAt_store (j : Fin 52) :
    rowAt store (ofNat j.val * 4) = some (frameAt terms #[] j.val).cur := by
  have found : HasRow store (ofNat j.val * 4) (frameAt terms #[] j.val).cur :=
    ⟨0, terms, j.val, _, ⟨rfl, j.isLt, (index_val j).2.2,
      Fin.ext ((index_val j).1.trans (index_val j).2.1.symm), rfl⟩, rfl⟩
  have ex : ∃ a, HasRow store (ofNat j.val * 4) a := ⟨_, found⟩
  rw [rowAt, dite_eq_left ex]
  obtain ⟨arity, trace, i, fields, read, eq⟩ := Classical.choose_spec ex
  rw [eq]
  have only : arity = 0 ∧ trace = terms := by
    have h := read.traceAt
    fin_cases arity
    · exact ⟨rfl, (Option.some.inj (Option.some.inj h)).symm⟩
    all_goals exact absurd h (by simp [store, Stores.Store.air])
  obtain ⟨rfl, rfl⟩ := only
  have same := congrArg Fin.val read.indexEq
  rw [(index_val j).1, (index_val ⟨i, read.inBounds⟩).2.1] at same
  have : i = j.val := by simpa using same.symm
  rw [this]

private theorem array_at (j : Fin 3) :
    Arrays.Kind.expr.rowAt store (ofNat (10 + j.val)) = arrays[j.val]! := by
  have found : Arrays.Kind.expr.HasRow store (ofNat (10 + j.val)) arrays[j.val]! := by
    refine ⟨arrays, j.val, _, ⟨rfl, j.isLt, ?_, ?_, rfl⟩, ?_⟩ <;> revert j <;> decide
  have ex : ∃ a, Arrays.Kind.expr.HasRow store (ofNat (10 + j.val)) a := ⟨_, found⟩
  rw [Arrays.Kind.rowAt, dite_eq_left ex]
  obtain ⟨trace, i, fields, read, eq⟩ := Classical.choose_spec ex
  rw [eq]
  obtain rfl : trace = arrays := (Option.some.inj (Option.some.inj read.traceAt)).symm
  have only : ∀ i j : Fin 3, ofNat (10 + j.val) = cell (frameAt arrays #[] i.val).cur 1 →
      (frameAt arrays #[] i.val).cur = arrays[j.val]! := by decide
  exact only ⟨i, read.inBounds⟩ j read.indexEq

private theorem array_none : Arrays.Kind.expr.read store 5 = [] := by
  have none : ¬ ∃ a, Arrays.Kind.expr.HasRow store 5 a := by
    rintro ⟨_, trace, i, fields, read, _⟩
    obtain rfl : trace = arrays := (Option.some.inj (Option.some.inj read.traceAt)).symm
    have no : ∀ i : Fin 3, (5 : F) ≠ cell (frameAt arrays #[] i.val).cur 1 := by decide
    exact no ⟨i, read.inBounds⟩ read.indexEq
  rw [Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right none]
  simp [cell]

private theorem read_ctors : Arrays.Kind.expr.read store 12 = [16, 20, 24] := by
  have r0 : Arrays.Kind.expr.read store 10 = [16] := by
    rw [Arrays.Kind.read, show (10 : F) = ofNat (10 + (0 : Fin 3).val) from rfl, array_at 0]
    change Arrays.Kind.expr.read store 5 ++ [16] = _
    rw [array_none, List.nil_append]
  have r1 : Arrays.Kind.expr.read store 11 = [16, 20] := by
    rw [Arrays.Kind.read, show (11 : F) = ofNat (10 + (1 : Fin 3).val) from rfl, array_at 1]
    change Arrays.Kind.expr.read store 10 ++ [20] = _
    rw [r0]; rfl
  rw [Arrays.Kind.read, show (12 : F) = ofNat (10 + (2 : Fin 3).val) from rfl, array_at 2]
  change Arrays.Kind.expr.read store 11 ++ [24] = _
  rw [r1]; rfl

private def level (id : F) : Level :=
  if id = 1 then .succ .zero else if id = 2 then .param 0 else .zero

private def decoders (d : Decoders) : Decoders :=
  { d with readLevel := level, readLevels := fun id => if id = 1 then [.param 0] else []
           slot := fun id => id.val }

/-- What the row `j` denotes, with the children read as `term`. -/
private def built (term : F → VLean.Expr) (j : Nat) : VLean.Expr :=
  let a := (frameAt terms #[] j).cur
  match (cell a 9).val with
  | 0 => .bvar (cell a 10).val
  | 2 => .sort (level (cell a 10))
  | 3 => .const (cell a 10).val (if cell a 11 = 1 then [.param 0] else [])
  | 4 => .app (term (cell a 10)) (term (cell a 11))
  | 5 => .lam (term (cell a 10)) (term (cell a 11))
  | _ => .pi (term (cell a 10)) (term (cell a 11))

private theorem read_row (d : Decoders) (j : Fin 52) :
    readExpr (decoders d) store (ofNat j.val * 4) = built (readExpr (decoders d) store) j.val := by
  rw [readExpr, rowAt_store]
  fin_cases j <;> rfl

/-- The children of a stored row are stored in earlier rows. -/
private theorem children (j : Fin 52) :
    let a := (frameAt terms #[] j.val).cur
    ((cell a 9).val = 0 ∨ (cell a 9).val = 2 ∨ (cell a 9).val = 3) ∨
      ((cell a 10).val / 4 < j.val ∧ ofNat ((cell a 10).val / 4) * 4 = cell a 10) ∧
      ((cell a 11).val / 4 < j.val ∧ ofNat ((cell a 11).val / 4) * 4 = cell a 11) := by
  revert j; decide

private theorem built_congr {f g : F → VLean.Expr} (j : Fin 52)
    (same : ∀ i, i < j.val → f (ofNat i * 4) = g (ofNat i * 4)) : built f j.val = built g j.val := by
  have found := children j
  simp only [built]
  dsimp only at found
  rcases found with (kind | kind | kind) | ⟨⟨lt, x⟩, lt', y⟩
  · simp only [kind]
  · simp only [kind]
  · simp only [kind]
  · have left := same _ lt
    have right := same _ lt'
    rw [x] at left
    rw [y] at right
    rw [left, right]

/-- The terms of the store by recursion on the number of rows. -/
private def value : Nat → F → VLean.Expr
  | 0, _ => .bvar 0
  | n + 1, id => built (value n) (id.val / 4)

private theorem read_value (d : Decoders) (n : Nat) (j : Fin 52) (lt : j.val < n) :
    readExpr (decoders d) store (ofNat j.val * 4) = value n (ofNat j.val * 4) := by
  induction n generalizing j with
  | zero => exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    rw [read_row, value, (index_val j).1, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    exact built_congr j fun i less => ih ⟨i, less.trans j.isLt⟩ (by simp only; omega)

private theorem read_at (d : Decoders) (j : Fin 52) :
    readExpr (decoders d) store (ofNat j.val * 4) = value 52 (ofNat j.val * 4) :=
  read_value d 52 j j.isLt

/-- The type `T`, the propositions, and the constants of the block. -/
private def T : VLean.Expr := .const 10 []
private def prop : VLean.Expr := .sort .zero
private def z : VLean.Expr := .const 11 []
private def succ : VLean.Expr := .const 12 []
private def p : VLean.Expr := .const 13 []
private def recursor : VLean.Expr := .const 14 [.param 0]
private def motive : VLean.Expr := .pi T (.sort (.param 0))
private def minorZ : VLean.Expr := .app (.bvar 0) z
private def minorS : VLean.Expr :=
  .pi T (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1))))
private def minorP : VLean.Expr := .pi prop (.app (.bvar 3) (.app p (.bvar 0)))
private def result : VLean.Expr := .pi T (.app (.bvar 4) (.bvar 0))
private def recType : VLean.Expr := .pi motive (.pi minorZ (.pi minorS (.pi minorP result)))
private def under (body : VLean.Expr) : VLean.Expr :=
  .lam motive (.lam minorZ (.lam minorS (.lam minorP body)))
private def bodyS : VLean.Expr :=
  .lam T (.app (.app (.bvar 2) (.bvar 0)) (.app (.app (.app (.app (.app recursor
    (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))
private def bodyP : VLean.Expr := .lam prop (.app (.bvar 1) (.bvar 0))

private theorem under_prefix (body : VLean.Expr) : LamPrefix recType (under body) 4 body :=
  .lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _ (.lam_prefix_step _ _ _ _ _
    (.lam_prefix_step _ _ _ _ _ (.lam_prefix_nil _ _))))

private def mark (x : F) : Digest := x :: List.replicate 7 0

/-- The two compressions of the address of constructor `j`. -/
private def calls (j : F) : Log :=
  [⟨zero, [54, 1, 0, j, 0, 0, 0, 0], mark (j + 1)⟩, ⟨mark (j + 1), zero, mark (j + 4)⟩]

private def log : Log := calls 0 ++ calls 1 ++ calls 2

private theorem good : ¬Bad log := by
  unfold Bad
  decide

private def site : Site where
  former := 10
  recursor := 14
  ctors := 12
  levels := 0
  recHead := 28
  major := 0
  prop := 0
  hashK := 0
  rules := 0
  result := 104
  recursive := 1
  spec := zero
  chain := zero
  universes := 0
  formerType := 4
  formerRest := []
  arity := 1
  recursorType := 120
  recursorRest := []
  last := 100

private def record (j type entry rhs : F) (form : Form) : Record where
  id := 11 + j
  type := type
  value := 0
  ax := 0
  name := mark j
  address := mark (j + 4)
  entry := entry
  rhs := rhs
  form := form

private def records : List Record :=
  [record 0 0 16 136 .nullary, record 1 32 20 180 .recursive, record 2 36 24 204 (.field 8 8)]

/-- The slot record, the public slot and the equation's request. -/
private def requests (x : Record) : List Event :=
  [((7, x.id :: 5 :: 0 :: x.type :: 0 :: 0 :: 0 :: 100 :: (x.name ++ x.address)), 1),
    ((127, [x.id, 0]), 1),
    ((151, [28, x.entry, x.rhs, 3, ofNat x.form.numFields, 100]), 1)]

private def events : List Event :=
  [((51, site.message), 1), ((7, [10, 4, 0, 4, 0, 0, 0, 100]), 1),
    ((7, [14, 6, 1, 120, 0, 0, 0, 100]), 1)] ++ records.flatMap requests

private theorem requested : site.Requested events :=
  ⟨by simp [events], ⟨0, 0, by simp [events, site]⟩, ⟨0, 0, by simp [events, site]⟩⟩

private theorem sent {x : Record} (mem : x ∈ records) {e : Event} (own : e ∈ requests x) :
    e ∈ events :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, mem, own⟩)

private theorem absorbed (j : F) (part : ∀ e ∈ calls j, e ∈ log) :
    Absorb log zero [[54, 1, 0, j, 0, 0, 0, 0], zero] (mark (j + 4)) :=
  .step (part _ (.head _)) (.step (part _ (.tail _ (.head _))) .done)

private theorem one_norm : LNorm (.succ .zero) (.succ .zero) :=
  .lnorm_atom _ _ _ (.loffset_succ _ _ _ (.loffset_base _ (fun _ h => nomatch h))) (.inl rfl)

/-- The domain `Prop` passes the checks on a field. -/
private theorem field_checked (annotations : Nat → Option Nat) (Γ : Context) (d : Decoders) :
    FieldCheck annotations Γ (decoders d) store site 8 8 := by
  have r2 : readExpr (decoders d) store 8 = .sort .zero := read_at d 2
  have r1 : readExpr (decoders d) store 4 = .sort (.succ .zero) := read_at d 1
  constructor
  · rfl
  · rw [r2]; exact ⟨rfl, rfl, Nat.le_refl _⟩
  · rw [r2]; exact .occurs_leaf _ _ rfl
  · intro l eq
    change readExpr (decoders d) store 4 = _ at eq
    rw [r1] at eq
    cases eq
    rw [r2]
    exact ⟨.lp_succ _, .succ .zero,
      ⟨_, Recursive.baseFull (.check_sort _ ⟨rfl, rfl⟩), .inl rfl⟩, .geq_eq _ _ _ one_norm one_norm⟩
  · rw [r2]
    exact .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h)
  · intro us _
    rw [r2]
    exact .linst_skip _ _ rfl rfl

/-- The requests of an admission row and a finished loop over a nullary, a
recursive and a field constructor hold together, over a log without a
collision. -/
theorem loop_satisfiable (annotations : Nat → Option Nat) (Γ : Context) (d₀ : Decoders) :
    ∃ (d : Decoders) (traces : List (Option Trace)) (events : List Event) (log : Log) (s : Site)
      (cs : List Record) (minors : List VLean.Expr),
      s.Requested events ∧ ¬Bad log ∧ Loop annotations Γ d traces events log s cs minors ∧
        ∃ domain shifted, cs.map (·.form) = [.nullary, .recursive, .field domain shifted] := by
  let R := readExpr (decoders d₀) store
  have r0 : R 0 = T := (read_at d₀ 0).trans (by rfl)
  have r2 : R 8 = prop := (read_at d₀ 2).trans (by rfl)
  have r4 : R 16 = z := (read_at d₀ 4).trans (by rfl)
  have r5 : R 20 = succ := (read_at d₀ 5).trans (by rfl)
  have r6 : R 24 = p := (read_at d₀ 6).trans (by rfl)
  have r7 : R 28 = recursor := (read_at d₀ 7).trans (by rfl)
  have r8 : R 32 = .pi T T := (read_at d₀ 8).trans (by rfl)
  have r9 : R 36 = .pi prop T := (read_at d₀ 9).trans (by rfl)
  have r26 : R 104 = result := (read_at d₀ 26).trans (by rfl)
  have r30 : R 120 = recType := (read_at d₀ 30).trans (by rfl)
  have r34 : R 136 = under (.bvar 2) := (read_at d₀ 34).trans (by rfl)
  have r45 : R 180 = under bodyS := (read_at d₀ 45).trans (by rfl)
  have r51 : R 204 = under bodyP := (read_at d₀ 51).trans (by rfl)
  have major : ∀ us, R 0 = .const 10 us → us = [] := by
    intro us eq
    rw [r0] at eq
    exact (VLean.Expr.const.inj eq).2.symm
  refine ⟨decoders d₀, store, events, log, site, records,
    [minorZ, minorS, minorP], requested, good, ?_, 8, 8, rfl⟩
  constructor
  · change (Arrays.Kind.expr.read store 12).map R = [R 16, R 20, R 24]
    rw [read_ctors]; rfl
  · rfl
  · refine ⟨motive, ?_⟩
    change R 120 = .pi _ (.pi _ (.pi _ (.pi _ (R 104))))
    rw [r30, r26]; rfl
  · rfl
  · intro j c minor hit hit'
    rcases j with _ | _ | _ | j
    · cases Option.some.inj hit
      cases Option.some.inj hit'
      refine ⟨sent (by simp [records]) (.head _), sent (by simp [records]) (.tail _ (.head _)), rfl,
        ⟨0, zero, rfl, absorbed 0 (by decide)⟩, ?_, ?_, ?_, ?_, (fun _ _ h => nomatch h),
        ⟨3, 0, rfl, rfl, sent (by simp [records]) (.tail _ (.tail _ (.head _)))⟩⟩
      · exact r0
      · intro us eq
        cases major us eq
        exact r4
      · change _ = directMinor (R 16) 0 none
        rw [r4]; rfl
      · change LamPrefix (R 120) (R 136) 4 _
        rw [r30, r34]
        exact under_prefix _
    · cases Option.some.inj hit
      cases Option.some.inj hit'
      refine ⟨sent (by simp [records]) (.head _), sent (by simp [records]) (.tail _ (.head _)), rfl,
        ⟨1, zero, rfl, absorbed 1 (by decide)⟩, ?_, ?_, ?_, ?_, (fun _ _ h => nomatch h),
        ⟨3, 1, rfl, rfl, sent (by simp [records]) (.tail _ (.tail _ (.head _)))⟩⟩
      · exact r8
      · intro us eq
        cases major us eq
        exact r5
      · change _ = directRecursiveMinor (R 0) (R 20) 1
        rw [r0, r5]; rfl
      · change LamPrefix (R 120) (R 180) 4 (directRecursiveBody (R 0) (R 28) 3 1)
        rw [r30, r45, r0, r7]
        exact under_prefix _
    · cases Option.some.inj hit
      cases Option.some.inj hit'
      refine ⟨sent (by simp [records]) (.head _), sent (by simp [records]) (.tail _ (.head _)), rfl,
        ⟨2, zero, rfl, absorbed 2 (by decide)⟩, ?_, ?_, ?_, ?_, ?_,
        ⟨3, 1, rfl, rfl, sent (by simp [records]) (.tail _ (.tail _ (.head _)))⟩⟩
      · change R 36 = .pi (R 8) _
        rw [r9, r2]; rfl
      · intro us eq
        cases major us eq
        exact r6
      · change _ = directMinor (R 24) 2 (some (R 8))
        rw [r6, r2]; rfl
      · change LamPrefix (R 120) (R 204) 4 (directMinorBody 3 2 (some (R 8)))
        rw [r30, r51, r2]
        exact under_prefix _
      · intro domain shifted eq
        cases eq
        exact field_checked annotations Γ d₀
    · exact nomatch hit

end VLean.K.Family.Direct

#print axioms VLean.K.Family.Direct.loop_satisfiable
