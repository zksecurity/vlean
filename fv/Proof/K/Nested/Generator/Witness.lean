import Proof.K.Nested.Generator.Gen

/-! The premises about external lookups can hold together, with a unit request
on each of the fifteen buses that `Reads` interprets. The certificate describes a
block with one member, one constructor and one recursive field: two slots, one
class and one inductive hypothesis. The stores hold a constant, a sort, the two
prefix variables and the arrays of the block and the prefix. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl Expressions Core
open Core.Families.Nested.PublicCheck
open CoreSoundness

private def exprRows : Trace :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0], #[1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
    #[1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4], #[1, 3, 0, 0, 0, 0, 0, 0, 0, 1, 1, 4]]

private def arrayRows : Trace :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    #[1, 2, 0, 0, 0, 0, 0, 1, 0, 8], #[1, 3, 0, 0, 0, 0, 0, 1, 2, 12]]

private def stores : List (Option Trace) :=
  List.replicate 9 none ++ [some arrayRows] ++ List.replicate 36 none ++ [some exprRows]

private theorem expr_row {id : F} {a : Array F}
    (at_ : ∃ j, j < 4 ∧ exprRows[j]? = some a ∧ id = Stores.Store.index (.expr 0) (cell a 1))
    (only : ∀ j < 4, id = Stores.Store.index (.expr 0) (cell ((exprRows[j]?).getD #[]) 1) →
      (exprRows[j]?).getD #[] = a) : rowAt stores id = some a := by
  obtain ⟨j, small, row, index⟩ := at_
  have ex : ∃ a, HasRow stores id a := by
    refine ⟨a, 0, exprRows, j, _, ⟨rfl, small, ?_, ?_, rfl⟩, ?_⟩
    · simp only [Swirl.frameAt, row, Option.getD_some]
      interval_cases j <;> simp only [exprRows] at row <;> cases row <;> rfl
    · simpa only [Swirl.frameAt, row, Option.getD_some] using index
    · simp only [Swirl.frameAt, row, Option.getD_some]
  rw [rowAt, dite_eq_left ex]
  obtain ⟨arity, trace, j', _, read, eq⟩ := Classical.choose_spec ex
  rw [eq]
  have same : arity = 0 ∧ trace = exprRows := by
    have h := read.traceAt
    fin_cases arity
    · exact ⟨rfl, (Option.some.inj (Option.some.inj h)).symm⟩
    all_goals exact absurd h (by simp [stores, Stores.Store.air])
  obtain ⟨rfl, rfl⟩ := same
  exact congrArg some (only j' read.inBounds read.indexEq)

private theorem array_row {id : F} {a : Array F}
    (at_ : ∃ j, j < 4 ∧ arrayRows[j]? = some a ∧ id = cell a 1)
    (only : ∀ j < 4, id = cell ((arrayRows[j]?).getD #[]) 1 → (arrayRows[j]?).getD #[] = a) :
    Arrays.Kind.expr.rowAt stores id = a := by
  obtain ⟨j, small, row, index⟩ := at_
  have ex : ∃ a, Arrays.Kind.expr.HasRow stores id a := by
    refine ⟨a, arrayRows, j, _, ⟨rfl, small, ?_, ?_, rfl⟩, ?_⟩
    · simp only [Swirl.frameAt, row, Option.getD_some]
      interval_cases j <;> simp only [arrayRows] at row <;> cases row <;> rfl
    · simp only [Swirl.frameAt, row, Option.getD_some]
      exact index
    · simp only [Swirl.frameAt, row, Option.getD_some]
  rw [Arrays.Kind.rowAt, dite_eq_left ex]
  obtain ⟨trace, j', _, read, eq⟩ := Classical.choose_spec ex
  rw [eq]
  obtain rfl : trace = arrayRows := (Option.some.inj (Option.some.inj read.traceAt)).symm
  exact only j' read.inBounds read.indexEq

private theorem read_constant (d : Decoders) : readExpr d stores 0 = .const (d.slot 1) (d.readLevels 0) := by
  rw [readExpr, expr_row (a := exprRows[0]) ⟨0, by decide, rfl, by decide⟩ (by decide)]
  rfl

private theorem read_sort (d : Decoders) : readExpr d stores 4 = .sort (d.readLevel 0) := by
  rw [readExpr, expr_row (a := exprRows[1]) ⟨1, by decide, rfl, by decide⟩ (by decide)]
  rfl

private theorem read_first (d : Decoders) : readExpr d stores 8 = .fvar 0 (.sort (d.readLevel 0)) := by
  rw [readExpr, expr_row (a := exprRows[2]) ⟨2, by decide, rfl, by decide⟩ (by decide), ← read_sort]
  rfl

private theorem read_second (d : Decoders) : readExpr d stores 12 = .fvar 1 (.sort (d.readLevel 0)) := by
  rw [readExpr, expr_row (a := exprRows[3]) ⟨3, by decide, rfl, by decide⟩ (by decide), ← read_sort]
  rfl

private theorem array_zero : Arrays.Kind.expr.read stores 0 = [] := by
  rw [Arrays.Kind.read, array_row (a := arrayRows[0]) ⟨0, by decide, rfl, by decide⟩ (by decide)]
  rfl

private theorem array_one : Arrays.Kind.expr.read stores 1 = [0] := by
  rw [Arrays.Kind.read, array_row (a := arrayRows[1]) ⟨1, by decide, rfl, by decide⟩ (by decide)]
  exact congrArg (· ++ [(0 : F)]) array_zero

private theorem array_two : Arrays.Kind.expr.read stores 2 = [8] := by
  rw [Arrays.Kind.read, array_row (a := arrayRows[2]) ⟨2, by decide, rfl, by decide⟩ (by decide)]
  exact congrArg (· ++ [(8 : F)]) array_zero

private theorem array_three : Arrays.Kind.expr.read stores 3 = [8, 12] := by
  rw [Arrays.Kind.read, array_row (a := arrayRows[3]) ⟨3, by decide, rfl, by decide⟩ (by decide)]
  exact congrArg (· ++ [(12 : F)]) array_two

private theorem levels_nil (id : F) : Arrays.readLevels stores id = [] := by
  have noRow : ¬ ∃ a, Arrays.Kind.level.HasRow stores id a := by
    rintro ⟨a, trace, j, fields, row, _⟩
    have h := row.traceAt
    simp [stores, Arrays.Kind.store, Stores.Store.air] at h
  rw [Arrays.readLevels, Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right noRow]
  simp [show cell (#[] : Array F) 7 ≠ 1 by decide]

private theorem level_zero (id : F) : Levels.read stores id = .zero := by
  have noRow : ¬ Levels.Stored stores id := by
    rintro ⟨trace, j, fields, row⟩
    have h := row.traceAt
    simp [stores, Stores.Store.air] at h
  rw [Levels.read, Levels.decode, Levels.rowAt, dite_eq_right noRow]

/-- The unit requests, at block array 1 and first rank 0. -/
private def requests : List (Nat × List F) :=
  [(222, [1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1, 1, 1, 0, 0, 0, 0, 0]),
    (223, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (224, [1, 0, 3, 3]), (226, [1, 0, 0, 1, 0, 1, 4, 4]), (227, [1, 0, 0, 0, 2, 1, 4, 4]),
    (228, [1, 0, 0, 3, 0, 0, 1, 4, 0, 4]), (230, [1, 0, 0, 1, 1, 0, 0, 0, 1, 0]),
    (230, [1, 0, 1, 0, 2, 0, 0, 0, 2, 1]), (231, [1, 0, 1, 0, 0, 0]),
    (232, [1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 4]), (234, [1, 0, 0, 0, 2, 1, 4, 4, 1]),
    (235, [1, 0, 0, 0, 0, 1, 0, 0]), (241, [1, 0, 0, 5, 0, 4, 0, 0, 0, 0]),
    (242, [1, 0, 0, 6, 0, 4, 0, 1, 5]), (349, [1, 0]), (351, [1, 0, 0, 0])]

/-- The certificate of the block. -/
private def sample (d : Decoders) : Cert :=
  let I := nameOf d 1
  let mk : ConLeche.ConstantVal := ⟨nameOf d 2, [], .sort .zero⟩
  let former : ConLeche.ConstantVal := ⟨I, [], .sort .zero⟩
  { view := ⟨[.indInfo ⟨nameOf d 5, [], .sort .zero⟩ default,
      .ctorInfo ⟨nameOf d 6, [], .sort .zero⟩ 0 1 (nameOf d 5)], []⟩
    shape := { members := [⟨former, former, 0, [(mk, 1)]⟩], recs := [], nP := 0, elim := .anonymous
               resSort := .zero, large := false, isProp := false }
    read := { slots := [.motive ⟨I, [], []⟩, .minor 0 (nameOf d 2) [(0, 0)]], recCls := [0] }
    params := []
    classes := [{ ind := I, lvls := [], ds := [], nPc := 0, nIdx := 0, ctors := [(mk, 1)], member := some 0 }]
    formerTys := [.sort .zero]
    ctors := [[⟨mk, 1, [.recursive 0 0], .sort .zero, .sort .zero⟩]]
    pre := [.fvar 0 (.sort .zero), .fvar 1 (.sort .zero)]
    recs := [⟨nameOf d 3, [], .sort .zero⟩] }

theorem reads_satisfiable (d : Decoders) (slots : Function.Injective d.slot) :
    ∃ (events : List Event) (traces : List (Option Trace)) (block first : F) (C : Cert),
      Reads events d traces block first C ∧
      (∀ bus ∈ [222, 223, 224, 226, 227, 228, 230, 231, 232, 234, 235, 241, 242, 349, 351],
        ∃ rest, Unit events bus (block :: first :: rest)) ∧
      (∃ rest, Unit events 230 (block :: first :: 0 :: 1 :: rest)) ∧
      (∃ rest, Unit events 230 (block :: first :: 1 :: 0 :: rest)) ∧
      C.shape.members.length = 1 ∧ C.read.slots.length = 2 ∧ C.ctors = [[C.ctors.flatten.headI]] := by
  let events : List Event := requests.map (·, 1)
  let C := sample d
  have sort : readE C d stores 4 = .sort .zero := by
    simp only [readE, Shift.readTerm, read_sort, term, Arrays.withLevels, level_zero]
    rfl
  have raw : Substitution.readTerm d stores 4 = .sort .zero := by
    simp only [Substitution.readTerm, read_sort, Arrays.withLevels, level_zero]
  have empty : readA C d stores 0 = [] := by
    simp [readA, Shift.readTerms, Arrays.readArray, array_zero]
  have pair : readA C d stores 3 = [.fvar 0 (.sort .zero), .fvar 1 (.sort .zero)] := by
    simp [readA, Shift.readTerms, Arrays.readArray, array_three, read_first, read_second, term,
      Arrays.withLevels, level_zero, level]
  have distinct : nameOf d 5 ≠ nameOf d 6 := fun same =>
    absurd (slots (by simpa [nameOf, indexNames] using same)) (by decide)
  refine ⟨events, stores, 1, 0, C, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
    ?_, ⟨[1, 0, 0, 0, 1, 0], by simp [events, requests]⟩,
    ⟨[2, 0, 0, 0, 2, 1], by simp [events, requests]⟩, rfl, rfl, rfl⟩
  · simp [Occur.readNames, Occur.readSlots, Arrays.readArray, array_one, read_constant, levels_nil,
      Arrays.withLevels, Occur.constantSlots, C, sample, ConLeche.BlockShape.memberNames, nameOf,
      Cert.names, Tables.blockNames]
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    simp [sent, C, sample, ConLeche.BlockShape.k]
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨_, rfl, sort.symm⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨_, _, rfl, rfl, sort.symm⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨_, rfl, rfl, rfl⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    simp [sent, C, sample]
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨empty, by rw [level_zero]; rfl⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl⟩ := sent
    exact ⟨pair, rfl, rfl, pair⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, _⟩ := sent
    exact ⟨_, rfl⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨_, rfl, rfl⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨_, _, _, rfl, rfl⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    refine ⟨_, _, rfl, rfl, by simp [levels_nil], empty.symm, rfl, rfl, rfl, fun h => ?_, fun t _ h => ?_,
      congrArg some sort.symm, rfl, rfl⟩
    · exact absurd h (by decide)
    · obtain rfl : t = 0 := by grind
      rfl
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, sort.symm, sort.symm⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨_, _, rfl, rfl, fun h => absurd h (by decide), fun _ => rfl⟩
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    refine ⟨⟨nameOf d 5, [], .sort .zero⟩, default, ?_, rfl, ?_, ?_⟩
    · simp [C, sample, ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal]
    · rw [raw]; rfl
    · rw [raw]; decide
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
    refine ⟨⟨nameOf d 6, [], .sort .zero⟩, ?_, rfl, ?_, ?_⟩
    · simp [C, sample, ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
        distinct]
    · rw [raw]; rfl
    · rw [raw]; decide
  · intro _
    simp [C, sample, pubMajors, ConLeche.classKeyOf, ConLeche.classKeyCanon, ConLeche.ClassRead.classes,
      pubMajor, ConLeche.BlockShape.memberNames, ConLeche.BlockShape.lps, Except.toOption, pure, Except.pure]
  · intros
    rename_i sent
    simp [Unit, events, requests] at sent
    obtain ⟨rfl, rfl⟩ := sent
    exact empty
  · intro bus mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Unit, events, requests]

end VLean.K.Nested.Generator
