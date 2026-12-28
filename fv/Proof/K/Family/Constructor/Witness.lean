import Proof.K.Family.Constructor
import Proof.Families.MutualPropExample

/-! The premises about a constructor row hold together with the row, with the
row that provides its context, and with the constructor relation.

The block is the pair of propositions of `Example.MutualProp`, and the row
states `A.intro : B → A`, whose field recurs into the other member. The store
holds the terms and arrays that the row names. The events are the requests of
the two rows and one more `FamilyTarget` request, about the member `B`.

The store has no trace of a judgment AIR, so the two premises on judgments
speak about no provider here. The result states separately that the typing
request of the row is true in the context of the formers. Whether a batch of
the exported key contains such rows is not the subject. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructor
open Swirl Core Core.Families Expressions
open Judgment.Normal (Active)
open Core.Families.Example

/-- An expression row of arity class 0: its sequence number, its kind and two
payload columns. Row `j` has the identifier `4 * j`. -/
private def term (seq kind x y : F) : Array F := #[1, seq, 0, 0, 0, 0, 0, 0, 0, kind, x, y, 0]

private def terms : Trace := #[
  term 0 3 0 0,       -- A
  term 1 3 1 0,       -- B
  term 2 2 0 0,       -- Prop
  term 3 6 4 0,       -- B → A, the type of A.intro
  term 4 1 4 4,       -- the field x : B
  term 5 0 0 0,
  term 6 6 0 8,       -- A → Prop
  term 7 6 4 8,       -- B → Prop
  term 8 1 0 24,      -- the motive of A
  term 9 1 1 28,      -- the motive of B
  term 10 3 2 0,      -- A.intro
  term 11 4 40 16,    -- A.intro x
  term 12 4 36 16,
  term 13 1 5 48,     -- the hypothesis
  term 14 4 32 44,    -- the minor's result
  term 15 0 1 0,
  term 16 4 36 20,
  term 17 4 40 60,
  term 18 4 32 68,
  term 19 6 64 72,
  term 20 6 4 76,     -- the type of the minor of A.intro
  term 21 1 2 80,     -- the minor of A.intro
  term 22 4 32 20,
  term 23 3 3 0,      -- B.intro
  term 24 4 92 60,
  term 25 4 36 96,
  term 26 6 88 100,
  term 27 6 0 104,
  term 28 1 3 108,    -- the minor of B.intro
  term 29 3 5 0,      -- B.rec
  term 30 3 4 0,      -- A.rec
  term 31 4 116 32,
  term 32 4 124 36,
  term 33 4 128 84,
  term 34 4 132 112,  -- B.rec at the prefix
  term 35 4 136 16,   -- the recursive call
  term 36 4 84 16,    -- the minor at the field
  term 37 4 144 140,  -- and at the call
  term 38 0 2 0,
  term 39 0 3 0,
  term 40 0 4 0,
  term 41 4 60 20,
  term 42 4 156 68,
  term 43 6 164 168,
  term 44 6 4 172,
  term 45 4 156 20,
  term 46 4 156 96,
  term 47 6 180 184,
  term 48 6 0 188,
  term 49 4 152 20,
  term 50 4 116 160,
  term 51 4 200 156,
  term 52 4 204 152,
  term 53 4 208 60,
  term 54 4 212 20,
  term 55 4 196 216,
  term 56 5 4 220,
  term 57 5 192 224,
  term 58 5 176 228,
  term 59 5 28 232,
  term 60 5 24 236,   -- the right-hand side
  term 61 4 120 32,
  term 62 4 244 36,
  term 63 4 248 84,
  term 64 4 252 112]  -- A.rec at the prefix

/-- The array `id` is the array `prior` and one more entry. -/
private def snoc (id prior entry : F) : Array F := #[1, id, 0, 0, 0, 0, 0, 1, prior, entry]

/-- The array 5 has no row and reads as the empty array. -/
private def arrays : Trace := #[
  snoc 100 5 0, snoc 101 100 4,        -- the formers
  snoc 102 5 120, snoc 103 102 116,    -- the recursors
  snoc 104 5 32, snoc 105 104 36,      -- the motives
  snoc 106 105 84, snoc 107 106 112,   -- the prefix
  snoc 108 5 40,                       -- the constructors of A
  snoc 109 5 84, snoc 110 109 112,     -- the minors
  snoc 111 5 16,                       -- the fields
  snoc 112 5 4,                        -- their domains
  snoc 113 5 52,                       -- the hypotheses
  snoc 114 5 140,                      -- the calls
  snoc 115 111 52,                     -- fields and hypotheses
  snoc 116 107 16,                     -- prefix and fields
  snoc 117 5 240]                      -- the right-hand sides of A

private def store : List (Option Trace) :=
  List.replicate 9 none ++ some arrays :: List.replicate 36 none ++ [some terms]

/-! ### Reading the store -/

private theorem index_val (j : Fin 65) : (ofNat j.val * 4 : F).val = 4 * j.val ∧
    (Stores.Store.index (.expr 0) (cell (frameAt terms #[] j.val).cur 1)).val = 4 * j.val ∧
    cell (frameAt terms #[] j.val).cur 0 = 1 := by
  revert j; decide +kernel

private theorem rowAt_store (j : Fin 65) :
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

private theorem array_at (j : Fin 18) :
    Arrays.Kind.expr.rowAt store (ofNat (100 + j.val)) = arrays[j.val]! := by
  have found : Arrays.Kind.expr.HasRow store (ofNat (100 + j.val)) arrays[j.val]! := by
    refine ⟨arrays, j.val, _, ⟨rfl, j.isLt, ?_, ?_, rfl⟩, ?_⟩ <;> revert j <;> decide
  have ex : ∃ a, Arrays.Kind.expr.HasRow store (ofNat (100 + j.val)) a := ⟨_, found⟩
  rw [Arrays.Kind.rowAt, dite_eq_left ex]
  obtain ⟨trace, i, fields, read, eq⟩ := Classical.choose_spec ex
  rw [eq]
  obtain rfl : trace = arrays := (Option.some.inj (Option.some.inj read.traceAt)).symm
  have only : ∀ i j : Fin 18, ofNat (100 + j.val) = cell (frameAt arrays #[] i.val).cur 1 →
      (frameAt arrays #[] i.val).cur = arrays[j.val]! := by decide
  exact only ⟨i, read.inBounds⟩ j read.indexEq

private theorem array_none : Arrays.Kind.expr.read store 5 = [] := by
  have none : ¬ ∃ a, Arrays.Kind.expr.HasRow store 5 a := by
    rintro ⟨_, trace, i, fields, read, _⟩
    obtain rfl : trace = arrays := (Option.some.inj (Option.some.inj read.traceAt)).symm
    have no : ∀ i : Fin 18, (5 : F) ≠ cell (frameAt arrays #[] i.val).cur 1 := by decide
    exact no ⟨i, read.inBounds⟩ read.indexEq
  rw [Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right none]
  simp [cell]

private theorem array_snoc (j : Fin 18) : Arrays.Kind.expr.read store (ofNat (100 + j.val)) =
    Arrays.Kind.expr.read store (cell arrays[j.val]! 8) ++ [cell arrays[j.val]! 9] := by
  rw [Arrays.Kind.read, array_at j]
  fin_cases j <;> rfl

private def decoders (d : Decoders) : Decoders :=
  { d with readLevel := fun _ => .zero, readLevels := fun _ => [], slot := fun id => id.val }

/-- What the row `j` denotes, with the children read as `child`. -/
private def built (child : F → VLean.Expr) (j : Nat) : VLean.Expr :=
  let a := (frameAt terms #[] j).cur
  match (cell a 9).val with
  | 0 => .bvar (cell a 10).val
  | 1 => .fvar (cell a 10).val (child (cell a 11))
  | 2 => .sort .zero
  | 3 => .const (cell a 10).val []
  | 4 => .app (child (cell a 10)) (child (cell a 11))
  | 5 => .lam (child (cell a 10)) (child (cell a 11))
  | _ => .pi (child (cell a 10)) (child (cell a 11))

private theorem read_row (d : Decoders) (j : Fin 65) :
    readExpr (decoders d) store (ofNat j.val * 4) = built (readExpr (decoders d) store) j.val := by
  rw [readExpr, rowAt_store]
  fin_cases j <;> rfl

/-- The children of a stored row are stored in earlier rows. -/
private theorem children (j : Fin 65) :
    let a := (frameAt terms #[] j.val).cur
    ((cell a 9).val = 0 ∨ (cell a 9).val = 2 ∨ (cell a 9).val = 3) ∨
      ((cell a 9).val = 1 ∨
        ((cell a 10).val / 4 < j.val ∧ ofNat ((cell a 10).val / 4) * 4 = cell a 10)) ∧
      ((cell a 11).val / 4 < j.val ∧ ofNat ((cell a 11).val / 4) * 4 = cell a 11) := by
  revert j; decide

private theorem built_congr {f g : F → VLean.Expr} (j : Fin 65)
    (same : ∀ i, i < j.val → f (ofNat i * 4) = g (ofNat i * 4)) :
    built f j.val = built g j.val := by
  have found := children j
  simp only [built]
  dsimp only at found
  rcases found with (kind | kind | kind) | ⟨kind | ⟨lt, x⟩, lt', y⟩
  · simp only [kind]
  · simp only [kind]
  · simp only [kind]
  · have right := same _ lt'
    rw [y] at right
    simp only [kind, right]
  · have left := same _ lt
    have right := same _ lt'
    rw [x] at left
    rw [y] at right
    rw [left, right]

/-- The terms of the store by recursion on the number of rows. -/
private def value : Nat → F → VLean.Expr
  | 0, _ => .bvar 0
  | n + 1, id => built (value n) (id.val / 4)

private theorem read_value (d : Decoders) (n : Nat) (j : Fin 65) (lt : j.val < n) :
    readExpr (decoders d) store (ofNat j.val * 4) = value n (ofNat j.val * 4) := by
  induction n generalizing j with
  | zero => exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    rw [read_row, value, (index_val j).1, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    exact built_congr j fun i less => ih ⟨i, less.trans j.isLt⟩ (by simp only; omega)

private theorem read_at (d : Decoders) (j : Fin 65) :
    readExpr (decoders d) store (ofNat j.val * 4) = value 65 (ofNat j.val * 4) :=
  read_value d 65 j j.isLt

/-! ### The two rows -/

private def frame (cells : List (Nat × F)) : Frame :=
  ⟨⟨(List.range 512).map fun i => (cells.lookup i).getD 0⟩, #[], #[], false, false⟩

/-- `family-ctor` for the first constructor of the first member, at rank 3 in a
block that is ready at rank 2. -/
private def ctorCells : List (Nat × F) :=
  [(1, 1),
    -- arrays
    (31, 101), (35, 2), (338, 103), (342, 2), (279, 5), (286, 107), (290, 4), (292, 4), (259, 105),
    (263, 2), (96, 108), (100, 1), (243, 110), (247, 2), (402, 117), (406, 1), (113, 111),
    (117, 1), (119, 5), (103, 112), (107, 1), (120, 112), (124, 1), (127, 111), (131, 1),
    (134, 5), (141, 113), (145, 1), (62, 114), (66, 1), (218, 115), (222, 2), (272, 5),
    (345, 111), (346, 1), (349, 1), (361, 5), (377, 116), (381, 5),
    -- terms
    (2, 8), (415, 8), (416, 2), (447, 1), (11, 32), (69, 44), (151, 0), (190, 12), (225, 56),
    (226, 4), (227, 32), (228, 44), (234, 80), (250, 32), (329, 120), (320, 256), (352, 0),
    (368, 240), (384, 144), (393, 148),
    -- the constant, its two terms and the minor
    (166, 2), (167, 5), (169, 12), (87, 40), (88, 3), (89, 2), (78, 40), (79, 3), (80, 2),
    (209, 84), (210, 1), (211, 2), (212, 80), (293, 4),
    -- the depths of the fields and the prefix
    (461, 1), (462, 1), (463, 1),
    -- the flags and the ranks
    (110, 1), (160, 1), (317, 2), (424, 3), (444, 1), (445, 1), (453, 1), (454, 1), (456, 1),
    (457, 1), (465, 1), (466, 1), (468, 1), (470, 2), (472, 1), (474, 1), (476, 1)]

/-- `adm-family` for the first member. -/
private def memberCells : List (Nat × F) :=
  [(0, 1), (22, 101), (26, 2), (296, 103), (300, 2), (219, 5), (226, 107), (202, 105), (206, 2),
    (62, 108), (159, 110), (334, 117), (166, 32), (269, 256), (287, 120), (288, 3), (289, 4),
    (257, 2), (372, 3), (93, 3), (102, 3), (303, 120), (304, 3), (305, 4), (233, 4), (110, 5)]

private def ctorFrame : Frame := frame ctorCells
private def memberFrame : Frame := frame memberCells

/-- The requests of both rows, and the target of the field's recursion. -/
private def events : List Event :=
  ctorRow.reads.map (emit #[] ctorFrame) ++ memberRow.reads.map (emit #[] memberFrame) ++
    [((74, [101, 103, 5, 0, 107, 105, 0, 0, 32, 256, 0]), 1),
      ((74, [101, 103, 5, 0, 107, 105, 1, 4, 36, 136, 0]), 1)]

private theorem ctor_live : Active #[] events ctorRow ctorFrame where
  live := by decide +kernel
  zero {e} mem := (by decide +kernel : ∀ e ∈ ctorRow.zeros, total #[] ctorFrame e = 0) e mem
  send mem := List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mem))
  bound {s} mem := (by decide +kernel : ∀ s ∈ ctorRow.splits, total #[] ctorFrame s.gate = 1 →
    (total #[] ctorFrame s.value).val < 2 ^ 28) s mem

private theorem member_live : Active #[] events memberRow memberFrame where
  live := by decide +kernel
  zero {e} mem := (by decide +kernel : ∀ e ∈ memberRow.zeros, total #[] memberFrame e = 0) e mem
  send mem := List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  bound {s} mem := (by decide +kernel : ∀ s ∈ memberRow.splits, total #[] memberFrame s.gate = 1 →
    (total #[] memberFrame s.value).val < 2 ^ 28) s mem

/-- The member row provides the context that the constructor row requests. -/
private theorem context_matches :
    memberRow.message.map (total #[] memberFrame) = contextMessage.map (total #[] ctorFrame) := by
  decide +kernel

/-! ### The premises -/

private theorem below_empty (key : OracleCircuit) (pvs : List (Array F)) (d : Point.Reading)
    (Γ : Context) (n : Nat) : Point.Below key #[] pvs store events d Γ n := by
  have none {bus : Nat} {message : List F} :
      ¬JudgmentRouting.HasProvider key #[] pvs store events bus message := by
    rintro ⟨route, a, trace, pv, j, out, h⟩
    have all : ∀ route ∈ JudgmentRouting.routes, store[route.air]? = Option.none ∨
        store[route.air]? = some Option.none := by
      have far : ∀ route ∈ JudgmentRouting.routes, 47 ≤ route.air ∨
          (10 ≤ route.air ∧ route.air < 46) := by decide
      intro route mem
      rcases far route mem with out | ⟨low, high⟩
      · exact .inl (List.getElem?_eq_none out)
      · right
        have : ∀ i : Fin 36, store[10 + i.val]? = some Option.none := by
          intro i; fin_cases i <;> rfl
        have at' := this ⟨route.air - 10, by omega⟩
        rwa [show 10 + (route.air - 10) = route.air by omega] at at'
    rcases all route h.listed with off | off <;> rw [h.traceAt] at off <;> simp at off
  exact ⟨fun _ h => (none h).elim, fun _ h => (none h).elim, fun _ h => (none h).elim,
    fun _ h => (none h).elim⟩

private theorem slot_none (id : F) : Address.read store id = [id] := by
  rw [Address.read, dite_eq_right]
  rintro ⟨fields, t, j, read⟩
  have at' := read.traceAt
  change (some (Option.none : Option Trace)) = some (some t) at at'
  simp at at'

/-- Without slot rows every address is unpinned, so nothing is a wrapper. -/
private theorem known (d : Decoders) (s : Nat) :
    Tele.Known #[] store events d (fun _ => none) s := by
  intro id rest _ _
  rw [slot_none]
  have ne (start : Nat) : ([id] : List F) ≠ ExportCore.paramDigest #[] start := by
    intro eq
    simpa [ExportCore.paramDigest] using congrArg List.length eq
  exact ⟨fun h => (ne _ h).elim, fun h => (ne _ h).elim, fun h => (ne _ h).elim,
    fun h => (ne _ h).elim, fun _ _ _ _ => rfl⟩

private theorem mem_events {ev : Event} (sent : ev ∈ events) {p : Event → Prop}
    [DecidablePred p] (all : events.all (fun ev => decide (p ev)) = true) : p ev :=
  of_decide_eq_true (List.all_eq_true.mp all ev sent)

/-- A constructor row, the member row that answers it, the premises of
`mutual_constructor` and its conclusion hold together, for a constructor with
a recursive field in a block of two members. The preceding context and its
roles are arbitrary. -/
theorem premises_satisfiable (key : OracleCircuit) (pvs : List (Array F)) (d₀ : Decoders)
    (Γ : Context) (roles : Roles) :
    let ann : Nat → Option Nat := fun _ => none
    let ΓF := withTypes Γ MutualProp.block roles MutualProp.block.formers
    let ΓR := withTypes Γ MutualProp.block roles MutualProp.block.entries
    ∃ (d : Decoders) (traces : List (Option Trace)) (events : List Event) (r q : Frame),
      Active #[] events ctorRow r ∧ Active #[] events memberRow q ∧
      memberRow.message.map (total #[] q) = contextMessage.map (total #[] r) ∧
      Premises key #[] pvs traces events d ann ΓF ΓR MutualProp.block r ∧
      Declares d traces r MutualProp.introA ∧ Shares d traces r MutualProp.layout ∧
      (∀ {x y rank : F}, ((18, [x, y, rank]), (1 : F)) ∈ events →
        Check ΓF.1 ΓF.2 (readExpr d traces x) (readExpr d traces y)) ∧
      Placed d traces r MutualProp.introA (layout d traces r [.zero] [MutualProp.BT]) ∧
      MutualConstructor ann ΓF ΓR MutualProp.block MutualProp.layout MutualProp.memberA
        (readExpr d traces (cell r.cur 250)) MutualProp.introA
        (layout d traces r [.zero] [MutualProp.BT]) := by
  intro ann ΓF ΓR
  let R := readExpr (decoders d₀) store
  let A := Arrays.readArray (decoders d₀) store
  -- the terms
  have t0 : R 0 = MutualProp.AT := (read_at d₀ 0).trans (by rfl)
  have t1 : R 4 = MutualProp.BT := (read_at d₀ 1).trans (by rfl)
  have t2 : R 8 = MutualProp.P := (read_at d₀ 2).trans (by rfl)
  have t3 : R 12 = MutualProp.introAType := (read_at d₀ 3).trans (by rfl)
  have t4 : R 16 = MutualProp.xB := (read_at d₀ 4).trans (by rfl)
  have t8 : R 32 = MutualProp.mA := (read_at d₀ 8).trans (by rfl)
  have t9 : R 36 = MutualProp.mB := (read_at d₀ 9).trans (by rfl)
  have t10 : R 40 = .const 2 [] := (read_at d₀ 10).trans (by rfl)
  have t13 : R 52 = MutualProp.ihA := (read_at d₀ 13).trans (by rfl)
  have t20 : R 80 = MutualProp.hAType := (read_at d₀ 20).trans (by rfl)
  have t21 : R 84 = MutualProp.hA := (read_at d₀ 21).trans (by rfl)
  have t28 : R 112 = MutualProp.hB := (read_at d₀ 28).trans (by rfl)
  have t29 : R 116 = MutualProp.RB := (read_at d₀ 29).trans (by rfl)
  have t30 : R 120 = MutualProp.RA := (read_at d₀ 30).trans (by rfl)
  have t35 : R 140 = MutualProp.bCall MutualProp.xB := (read_at d₀ 35).trans (by rfl)
  have t60 : R 240 = MutualProp.aBody := (read_at d₀ 60).trans (by rfl)
  -- the arrays
  have a5 : A 5 = [] := by
    change (Arrays.Kind.expr.read store 5).map R = _
    rw [array_none]; rfl
  have step (j : Fin 18) : A (ofNat (100 + j.val)) =
      A (cell arrays[j.val]! 8) ++ [R (cell arrays[j.val]! 9)] := by
    change (Arrays.Kind.expr.read store _).map R = (Arrays.Kind.expr.read store _).map R ++ _
    rw [array_snoc, List.map_append]; rfl
  have a100 : A 100 = [MutualProp.AT] :=
    (step 0).trans (by change A 5 ++ [R 0] = _; rw [a5, t0]; rfl)
  have a101 : A 101 = [MutualProp.AT, MutualProp.BT] :=
    (step 1).trans (by change A 100 ++ [R 4] = _; rw [a100, t1]; rfl)
  have a102 : A 102 = [MutualProp.RA] :=
    (step 2).trans (by change A 5 ++ [R 120] = _; rw [a5, t30]; rfl)
  have a103 : A 103 = [MutualProp.RA, MutualProp.RB] :=
    (step 3).trans (by change A 102 ++ [R 116] = _; rw [a102, t29]; rfl)
  have a104 : A 104 = [MutualProp.mA] :=
    (step 4).trans (by change A 5 ++ [R 32] = _; rw [a5, t8]; rfl)
  have a105 : A 105 = MutualProp.motives :=
    (step 5).trans (by change A 104 ++ [R 36] = _; rw [a104, t9]; rfl)
  have a106 : A 106 = [MutualProp.mA, MutualProp.mB, MutualProp.hA] :=
    (step 6).trans (by change A 105 ++ [R 84] = _; rw [a105, t21]; rfl)
  have a107 : A 107 = MutualProp.prefixVars :=
    (step 7).trans (by change A 106 ++ [R 112] = _; rw [a106, t28]; rfl)
  have a108 : A 108 = [.const 2 []] :=
    (step 8).trans (by change A 5 ++ [R 40] = _; rw [a5, t10]; rfl)
  have a109 : A 109 = [MutualProp.hA] :=
    (step 9).trans (by change A 5 ++ [R 84] = _; rw [a5, t21]; rfl)
  have a110 : A 110 = MutualProp.minors :=
    (step 10).trans (by change A 109 ++ [R 112] = _; rw [a109, t28]; rfl)
  have a111 : A 111 = [MutualProp.xB] :=
    (step 11).trans (by change A 5 ++ [R 16] = _; rw [a5, t4]; rfl)
  have a112 : A 112 = [MutualProp.BT] :=
    (step 12).trans (by change A 5 ++ [R 4] = _; rw [a5, t1]; rfl)
  have a113 : A 113 = [MutualProp.ihA] :=
    (step 13).trans (by change A 5 ++ [R 52] = _; rw [a5, t13]; rfl)
  have a114 : A 114 = [MutualProp.bCall MutualProp.xB] :=
    (step 14).trans (by change A 5 ++ [R 140] = _; rw [a5, t35]; rfl)
  have a117 : A 117 = [MutualProp.aBody] :=
    (step 17).trans (by change A 5 ++ [R 240] = _; rw [a5, t60]; rfl)
  -- the cells of the row
  have cells : ∀ x ∈ ctorCells, cell ctorFrame.cur x.1 = x.2 := by decide +kernel
  have zeros : ∀ i ∈ [148, 151, 163, 199, 266, 269, 352, 409], cell ctorFrame.cur i = 0 := by
    decide +kernel
  have at' (i : Nat) (v : F) (mem : (i, v) ∈ ctorCells) : cell ctorFrame.cur i = v :=
    cells (i, v) mem
  have same : layout (decoders d₀) store ctorFrame [.zero] [MutualProp.BT] =
      MutualProp.introALayout := by
    simp only [layout, at' 190 12 (by decide), at' 113 111 (by decide), at' 272 5 (by decide),
      at' 103 112 (by decide), at' 361 5 (by decide), at' 110 1 (by decide),
      at' 141 113 (by decide),
      at' 62 114 (by decide), at' 345 111 (by decide), at' 160 1 (by decide), at' 211 2 (by decide),
      at' 234 80 (by decide)]
    rw [show readExpr (decoders d₀) store 12 = _ from t3,
      show Arrays.readArray (decoders d₀) store 111 = _ from a111,
      show Arrays.readArray (decoders d₀) store 5 = _ from a5,
      show Arrays.readArray (decoders d₀) store 112 = _ from a112,
      show Arrays.readArray (decoders d₀) store 113 = _ from a113,
      show Arrays.readArray (decoders d₀) store 114 = _ from a114,
      show readExpr (decoders d₀) store 80 = _ from t20]
    rfl
  refine ⟨decoders d₀, store, events, ctorFrame, memberFrame, ctor_live, member_live,
    context_matches, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, below_empty .., below_empty .., ?_, ?_⟩
    · rw [at' 31 101 (by decide), show Arrays.readArray (decoders d₀) store 101 = _ from a101]
      exact .cons ⟨0, [], [], rfl, rfl⟩ (.cons ⟨1, [], [], rfl, rfl⟩ .nil)
    · rw [at' 338 103 (by decide), show Arrays.readArray (decoders d₀) store 103 = _ from a103]
      exact .cons ⟨4, [], [], rfl, rfl⟩ (.cons ⟨5, [], [], rfl, rfl⟩ .nil)
    · rfl
    · intro id kind arity rest sent m mem index
      have h := mem_events (p := fun ev => ev.1.1 = 7 → ev.1.2.getD 2 0 = 0) sent
        (by decide +kernel) rfl
      change arity = 0 at h
      rw [h]; rfl
    · intro t head motive applied nidx sent m found
      have h := mem_events (p := fun ev => ev.1.1 = 74 → ev.1.2.getD 10 0 = 0) sent
        (by decide +kernel) rfl
      change nidx = 0 at h
      have mem := List.mem_of_getElem? found
      change m ∈ [MutualProp.memberA, MutualProp.memberB] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rw [h]
      rcases mem with rfl | rfl <;> rfl
    · intro m found
      rw [zeros 148 (by decide)] at found
      rw [zeros 266 (by decide), ← Option.some.inj found]; rfl
    · intro t block shared raw start xs ds z rank sent _ D mem
      have h := mem_events (p := fun ev => ev.1.1 = 76 → ev.1.2.getD 6 0 = 112) sent
        (by decide +kernel) rfl
      change ds = 112 at h
      have mem := List.mem_of_mem_drop mem
      rw [h, show Arrays.readArray (decoders d₀) store 112 = _ from a112, List.mem_singleton] at mem
      rw [mem]
      change Tele.Known _ _ _ _ _ 1
      exact known _ 1
    · intro off
      rw [at' 110 1 (by decide)] at off
      exact absurd off (by decide)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [at' 166 2 (by decide)]; rfl
    · rw [at' 169 12 (by decide)]; exact t3.symm
    · rw [at' 117 1 (by decide)]; rfl
    · rw [at' 368 240 (by decide)]; exact t60.symm
  · refine ⟨?_, ?_, ?_, rfl⟩
    · rw [at' 279 5 (by decide)]; exact a5.symm
    · rw [at' 286 107 (by decide)]; exact a107.symm
    · rw [at' 259 105 (by decide)]; exact a105.symm
  · intro x y rank sent
    have h := mem_events (p := fun ev => ev.1.1 = 18 → ev.1.2.getD 0 0 = 12 ∧ ev.1.2.getD 1 0 = 8)
      sent (by decide +kernel) rfl
    obtain ⟨hx, hy⟩ : x = 12 ∧ y = 8 := h
    rw [hx, hy, show readExpr (decoders d₀) store 12 = _ from t3,
      show readExpr (decoders d₀) store 8 = _ from t2]
    exact piCheck (Γ := ΓF) (A := MutualProp.BT) (B := MutualProp.AT)
      (MutualProp.checkFamily MutualProp.bF) (MutualProp.checkFamily MutualProp.aF)
      (.limax_same _) rfl
  · rw [same]
    refine ⟨⟨[], ?_⟩, ?_, ?_⟩
    · rw [at' 96 108 (by decide), zeros 163 (by decide),
        show Arrays.readArray (decoders d₀) store 108 = _ from a108]; rfl
    · rw [at' 402 117 (by decide), zeros 163 (by decide),
        show Arrays.readArray (decoders d₀) store 117 = _ from a117]; rfl
    · rw [at' 243 110 (by decide), zeros 163 (by decide), zeros 269 (by decide),
        show Arrays.readArray (decoders d₀) store 110 = _ from a110]; rfl
  · rw [same, at' 250 32 (by decide), show readExpr (decoders d₀) store 32 = _ from t8]
    exact MutualProp.introACheck (by simp [ann])

end VLean.K.Family.Constructor

#print axioms VLean.K.Family.Constructor.premises_satisfiable
