import Proof.K.Family.Recursive.Fold

/-! The premises about the family key, the telescopes and the target hold
together with the fold of one recursive field.

The block is `N : Type` with a constructor `N → N`. The store holds the
former, the recursor, the opened field, one motive local, the hypothesis and
the recursive call, and one-element arrays of them. A second result shows
that a negative argument domain has no field view. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl Expressions Core Core.Families
open Nested.Occur (bit)

/-- An expression row of arity class 0: its sequence number, its kind and two
payload columns. Row `j` has the identifier `4 * j`. -/
private def exprRow (seq kind x y : F) : Array F := #[1, seq, 0, 0, 0, 0, 0, 0, 0, kind, x, y, 0]

private def terms : Trace := #[
  exprRow 0 3 10 0,    -- N
  exprRow 1 3 11 0,    -- N.rec
  exprRow 2 1 0 0,     -- the field x : N
  exprRow 3 1 1 0,     -- the motive local
  exprRow 4 4 12 8,    -- motive x
  exprRow 5 1 2 16,    -- the hypothesis
  exprRow 6 4 4 8]     -- the recursive call

/-- One-element arrays. The array `10 + j` holds the term `4 * j`. -/
private def arrayRow (id entry : F) : Array F := #[1, id, 0, 0, 0, 0, 0, 1, 5, entry, 1, 0, 0]

private def arrays : Trace := #[
  arrayRow 10 0, arrayRow 11 4, arrayRow 12 8, arrayRow 13 12, arrayRow 14 16, arrayRow 15 20,
  arrayRow 16 24]

private def store : List (Option Trace) :=
  List.replicate 9 none ++ some arrays :: List.replicate 36 none ++ [some terms]

private theorem rowAt_store (j : Fin 7) :
    rowAt store (ofNat j.val * 4) = some (frameAt terms #[] j.val).cur := by
  have found : HasRow store (ofNat j.val * 4) (frameAt terms #[] j.val).cur := by
    refine ⟨0, terms, j.val, _, ⟨rfl, j.isLt, ?_, ?_, rfl⟩, rfl⟩ <;> revert j <;> decide
  have ex : ∃ a, HasRow store (ofNat j.val * 4) a := ⟨_, found⟩
  rw [rowAt, dite_eq_left ex]
  obtain ⟨arity, trace, j', fields, read, eq⟩ := Classical.choose_spec ex
  rw [eq]
  have only : arity = 0 ∧ trace = terms := by
    have h := read.traceAt
    fin_cases arity
    · exact ⟨rfl, (Option.some.inj (Option.some.inj h)).symm⟩
    all_goals exact absurd h (by simp [store, Stores.Store.air])
  obtain ⟨rfl, rfl⟩ := only
  have same : ∀ i k : Fin 7, ofNat i.val * 4 =
      Stores.Store.index (.expr 0) (cell (frameAt terms #[] k.val).cur 1) → i = k := by decide
  have := same j ⟨j', read.inBounds⟩ read.indexEq
  rw [this]

private theorem array_row {id : F} {a : Array F} :
    Arrays.Kind.expr.HasRow store id a ↔ ∃ j : Fin 7, id = ofNat (10 + j.val) ∧
      a = arrays[j.val]! := by
  constructor
  · rintro ⟨trace, j, fields, found, rfl⟩
    have same : trace = arrays := (Option.some.inj (Option.some.inj found.traceAt)).symm
    subst same
    have inside : j < 7 := found.inBounds
    refine ⟨⟨j, inside⟩, found.indexEq.trans ?_, ?_⟩
    · have all : ∀ j : Fin 7, Stores.Store.index .exprArray
          (cell (frameAt arrays #[] j.val).cur 1) =
        ofNat (10 + j.val) := by decide
      exact all ⟨j, inside⟩
    · simp [frameAt, Array.getElem!_eq_getD]
      rfl
  · rintro ⟨j, rfl, rfl⟩
    refine ⟨arrays, j.val, _, ⟨rfl, j.isLt, ?_, ?_, rfl⟩, ?_⟩ <;> revert j <;> decide

private theorem read_none {id : F} (off : ∀ j : Fin 7, id ≠ ofNat (10 + j.val)) :
    Arrays.Kind.expr.read store id = [] := by
  have none : ¬ ∃ a, Arrays.Kind.expr.HasRow store id a := by
    rintro ⟨a, row⟩
    obtain ⟨j, same, _⟩ := array_row.mp row
    exact off j same
  rw [Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right none]
  simp [cell]

private theorem read_one (j : Fin 7) :
    Arrays.Kind.expr.read store (ofNat (10 + j.val)) = [ofNat j.val * 4] := by
  have ex : ∃ a, Arrays.Kind.expr.HasRow store (ofNat (10 + j.val)) a :=
    ⟨_, array_row.mpr ⟨j, rfl, rfl⟩⟩
  have chosen : Arrays.Kind.expr.rowAt store (ofNat (10 + j.val)) = arrays[j.val]! := by
    rw [Arrays.Kind.rowAt, dite_eq_left ex]
    obtain ⟨i, same, eq⟩ := array_row.mp (Classical.choose_spec ex)
    have inj : ∀ i j : Fin 7, (ofNat (10 + j.val) : F) = ofNat (10 + i.val) → j = i := by decide
    rw [eq, inj i j same]
  have empty : Arrays.Kind.expr.read store 5 = [] := read_none (by decide)
  rw [Arrays.Kind.read, chosen]
  fin_cases j
  all_goals
    change Arrays.Kind.expr.read store 5 ++ [_] = _
    rw [empty]
    rfl

private def decoders (d : Decoders) : Decoders :=
  { d with readLevels := fun _ => [], slot := fun id => id.val }

private def former : VLean.Expr := .const 10 []
private def recursor : VLean.Expr := .const 11 []
private def field : VLean.Expr := .fvar 0 former
private def motive : VLean.Expr := .fvar 1 former
private def hypothesis : VLean.Expr := .fvar 2 (.app motive field)
private def call : VLean.Expr := .app recursor field

private theorem read_store (d : Decoders) (j : Fin 7) :
    readExpr (decoders d) store (ofNat j.val * 4) =
      construct (decoders d) (fun child => if child.val < (ofNat j.val * 4 : F).val then
        readExpr (decoders d) store child else .bvar 0) (ofNat j.val * 4)
          (frameAt terms #[] j.val).cur := by
  rw [readExpr, rowAt_store]

private theorem read_terms (d : Decoders) :
    readExpr (decoders d) store 0 = former ∧ readExpr (decoders d) store 4 = recursor ∧
    readExpr (decoders d) store 8 = field ∧ readExpr (decoders d) store 12 = motive ∧
    readExpr (decoders d) store 20 = hypothesis ∧ readExpr (decoders d) store 24 = call := by
  have r0 : readExpr (decoders d) store 0 = former := read_store d 0
  have r1 : readExpr (decoders d) store 4 = recursor := read_store d 1
  have r2 : readExpr (decoders d) store 8 = field := by
    refine (read_store d 2).trans ?_
    change VLean.Expr.fvar 0 (readExpr (decoders d) store 0) = _
    rw [r0]; rfl
  have r3 : readExpr (decoders d) store 12 = motive := by
    refine (read_store d 3).trans ?_
    change VLean.Expr.fvar 1 (readExpr (decoders d) store 0) = _
    rw [r0]; rfl
  have r4 : readExpr (decoders d) store 16 = .app motive field := by
    refine (read_store d 4).trans ?_
    change VLean.Expr.app (readExpr (decoders d) store 12) (readExpr (decoders d) store 8) = _
    rw [r3, r2]
  refine ⟨r0, r1, r2, r3, ?_, ?_⟩
  · refine (read_store d 5).trans ?_
    change VLean.Expr.fvar 2 (readExpr (decoders d) store 16) = _
    rw [r4]; rfl
  · refine (read_store d 6).trans ?_
    change VLean.Expr.app (readExpr (decoders d) store 4) (readExpr (decoders d) store 8) = _
    rw [r1, r2]; rfl

private def natural : Member :=
  ⟨⟨10, .anonymous, .sort (.succ .zero)⟩, 0, [], ⟨11, .anonymous, .sort .zero⟩, false⟩

private def block : Block := ⟨0, 0, [natural], true, false⟩

private theorem former_occurs : Occurs former [former] true :=
  .occurs_const 10 [] _ _ (.ind_member_snoc 10 10 [] [] false (.ind_member_nil _))

private theorem former_applied : IndApp former [former] 0 [] [] 0 :=
  .ind_app _ _ _ [] _ 10 _ _ [] (.spine_head _ (by simp [former])) (.get_last [] _ 0 rfl)
    (.ind_args_base _ _) rfl

/-- The premises of the fold and its conclusion hold together at one store,
with a telescope request and a target request, for a field that recurs. The
context is arbitrary. -/
theorem premises_satisfiable (d₀ : Decoders) (annotations : Nat → Option Nat) (Γ : Context) :
    ∃ (d : Decoders) (traces : List (Option Trace)) (events : List Event) (b : Block),
      ((76, [0, 10, 5, 0, 0, 5, 5, 0, 1]), (1 : F)) ∈ events ∧
      ((74, [10, 11, 5, 5, 5, 13, 0, 0, 12, 4, 0]), (1 : F)) ∈ events ∧
      Keyed d traces b 10 11 5 ∧ ReadsTarget d traces events b 10 11 5 5 5 13 ∧
      ReadsTelescope annotations Γ d traces events 2 ∧
      Folds annotations Γ d traces b 5 5 13 0 12 10 15 16 12 1 ∧
      (Arrays.readArray d traces 12).length = 1 := by
  obtain ⟨r0, r1, r2, r3, r5, r6⟩ := read_terms d₀
  have none : Arrays.readArray (decoders d₀) store 5 = [] := by
    rw [Arrays.readArray, read_none (by decide)]; rfl
  have a0 : Arrays.readArray (decoders d₀) store 10 = [former] := by
    rw [Arrays.readArray, show Arrays.Kind.expr.read store 10 = [0] from read_one 0,
      List.map_singleton, r0]
  have a1 : Arrays.readArray (decoders d₀) store 11 = [recursor] := by
    rw [Arrays.readArray, show Arrays.Kind.expr.read store 11 = [4] from read_one 1,
      List.map_singleton, r1]
  have a2 : Arrays.readArray (decoders d₀) store 12 = [field] := by
    rw [Arrays.readArray, show Arrays.Kind.expr.read store 12 = [8] from read_one 2,
      List.map_singleton, r2]
  have a3 : Arrays.readArray (decoders d₀) store 13 = [motive] := by
    rw [Arrays.readArray, show Arrays.Kind.expr.read store 13 = [12] from read_one 3,
      List.map_singleton, r3]
  have a5 : Arrays.readArray (decoders d₀) store 15 = [hypothesis] := by
    rw [Arrays.readArray, show Arrays.Kind.expr.read store 15 = [20] from read_one 5,
      List.map_singleton, r5]
  have a6 : Arrays.readArray (decoders d₀) store 16 = [call] := by
    rw [Arrays.readArray, show Arrays.Kind.expr.read store 16 = [24] from read_one 6,
      List.map_singleton, r6]
  refine ⟨decoders d₀, store, [((76, [0, 10, 5, 0, 0, 5, 5, 0, 1]), 1),
    ((74, [10, 11, 5, 5, 5, 13, 0, 0, 12, 4, 0]), 1)], block, by simp, by simp, ?_, ?_, ?_, ?_,
    by rw [a2]; rfl⟩
  · refine ⟨?_, ?_, rfl⟩
    · rw [a0]
      exact .cons ⟨10, [], [], rfl, rfl⟩ .nil
    · rw [a1]
      exact .cons ⟨11, [], [], rfl, rfl⟩ .nil
  · intro t head motive applied nidx sent
    simp at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨natural, rfl, by rw [a3, r3]; rfl, r0, by rw [r1, none]; rfl, rfl⟩
  · intro t block none' xs ds out rank sent _ _
    simp at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    rw [r0, none]
    exact .nil _ rfl
  · refine ⟨[former], true, rfl, ?_, ?_⟩
    · rw [none, a0, a2, a3, a5, a6]
      exact .recursive [] [] [] [] [] [] [] [] [] field former former former (.app motive field)
        call 2
        false 0 natural motive .nil
        ⟨former_occurs, .uniform_target _ _ _ _ 0 former_applied, .locals_after_nil _, .nil _ rfl,
          .inl rfl, by simp⟩ rfl rfl rfl former_applied (.close_pi_nil _ rfl) (.close_lam_nil _ rfl)
    · rw [a2]
      exact Separated.nil.snocRecursive (x := field) (D := former) (by simp)

private theorem member_hit {v : Bool} (h : IndMember 10 [former] v) : v = true := by
  generalize list : [former] = xs at h
  cases h with
  | ind_member_nil => cases list
  | ind_member_snoc entry us p b _ =>
    have last := List.append_inj' (s₁ := []) (t₁ := [former]) list rfl
    simp only [former, List.cons.injEq, VLean.Expr.const.injEq] at last
    simp [← last.2.1.1]

/-- An argument domain that takes the family itself is refused. -/
theorem negative_domain_refused {annotations : Nat → Option Nat} {Γ : Context}
    {ps : List VLean.Expr}
    {least : Nat} {domain terminal cursor : VLean.Expr} {args ds : List VLean.Expr}
    (negative : .pi former former ∈ ds) :
    ¬ MutualFieldView annotations Γ block ps least domain terminal args ds cursor := by
  intro view
  have absent := view.independentDomains _ negative
  generalize flag : false = v at absent
  cases absent with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_pi _ _ _ left right first =>
    have off : left = false := (Bool.or_eq_false_iff.mp flag.symm).1
    subst off
    generalize flag' : false = w at first
    cases first with
    | occurs_leaf _ _ leaf => simp [occurrenceLeaf, former] at leaf
    | occurs_const _ _ _ _ member =>
      exact Bool.false_ne_true (flag'.trans (member_hit member))

end VLean.K.Family.Recursive

#print axioms VLean.K.Family.Recursive.premises_satisfiable
#print axioms VLean.K.Family.Recursive.negative_domain_refused
