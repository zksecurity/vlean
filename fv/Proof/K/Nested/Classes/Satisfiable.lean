import Proof.K.Nested.Classes.Slots

/-! The premises of the `classes` interpretation hold together: a one-member block with one
constructor and one recursive field, its recorded prefix layout and class entry, a stored
inductive with one constructor, and real store rows for the block's member array. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Stores Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness (level)
open Shift (readTerm readTerms)
open Tables (blockNames)

/-- Array 10 is `[8]` and array 12 is `[12]`. -/
private def arrayTrace : Trace :=
  #[#[1, 10, 0, 0, 0, 0, 0, 1, 5, 8, 1, 0, 0], #[1, 12, 0, 0, 0, 0, 0, 1, 5, 12, 1, 0, 0]]

/-- Expression 8 is the constant in slot 1 and expression 12 the one in slot 4. -/
private def exprTrace : Trace :=
  #[#[1, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0], #[1, 3, 0, 0, 0, 0, 0, 0, 0, 3, 4, 0]]

private def storeTraces : List (Option Trace) :=
  List.replicate 9 none ++ some arrayTrace :: List.replicate 36 none ++ [some exprTrace]

private theorem array_row {id : F} {a : Array F} :
    Arrays.Kind.expr.HasRow storeTraces id a ↔
      (id = 10 ∧ a = arrayTrace[0]!) ∨ (id = 12 ∧ a = arrayTrace[1]!) := by
  constructor
  · rintro ⟨trace, j, fields, found, rfl⟩
    have same : trace = arrayTrace := (Option.some.inj (Option.some.inj found.traceAt)).symm
    subst same
    have inside : j < 2 := found.inBounds
    have index := found.indexEq
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact .inl ⟨index, rfl⟩
    · exact .inr ⟨index, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨arrayTrace, 0, _, ⟨rfl, by decide, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨arrayTrace, 1, _, ⟨rfl, by decide, rfl, rfl, rfl⟩, rfl⟩

private theorem expr_row {id : F} {a : Array F} :
    HasRow storeTraces id a ↔
      (id = 8 ∧ a = exprTrace[0]!) ∨ (id = 12 ∧ a = exprTrace[1]!) := by
  constructor
  · rintro ⟨arity, trace, j, fields, found, rfl⟩
    have zero : arity = 0 := by
      have present := found.traceAt
      revert present
      fin_cases arity <;> simp [storeTraces, Store.air]
    subst zero
    have same : trace = exprTrace := (Option.some.inj (Option.some.inj found.traceAt)).symm
    subst same
    have inside : j < 2 := found.inBounds
    have index := found.indexEq
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact .inl ⟨index, rfl⟩
    · exact .inr ⟨index, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, exprTrace, 0, _, ⟨rfl, by decide, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨0, exprTrace, 1, _, ⟨rfl, by decide, rfl, rfl, rfl⟩, rfl⟩

private theorem array_at {id : F} {a : Array F} (row : Arrays.Kind.expr.HasRow storeTraces id a) :
    Arrays.Kind.expr.rowAt storeTraces id = a := by
  have ex : ∃ a, Arrays.Kind.expr.HasRow storeTraces id a := ⟨a, row⟩
  rw [Arrays.Kind.rowAt, dite_eq_left ex]
  have chosen := array_row.mp (Classical.choose_spec ex)
  have given := array_row.mp row
  rcases chosen with ⟨x, u⟩ | ⟨x, u⟩ <;> rcases given with ⟨y, v⟩ | ⟨y, v⟩
  · exact u.trans v.symm
  · exact ((by decide : (10 : F) ≠ 12) (x.symm.trans y)).elim
  · exact ((by decide : (12 : F) ≠ 10) (x.symm.trans y)).elim
  · exact u.trans v.symm

private theorem expr_at {id : F} {a : Array F} (row : HasRow storeTraces id a) :
    rowAt storeTraces id = some a := by
  have ex : ∃ a, HasRow storeTraces id a := ⟨a, row⟩
  rw [rowAt, dite_eq_left ex]
  have chosen := expr_row.mp (Classical.choose_spec ex)
  have given := expr_row.mp row
  rcases chosen with ⟨x, u⟩ | ⟨x, u⟩ <;> rcases given with ⟨y, v⟩ | ⟨y, v⟩
  · exact congrArg some (u.trans v.symm)
  · exact ((by decide : (8 : F) ≠ 12) (x.symm.trans y)).elim
  · exact ((by decide : (12 : F) ≠ 8) (x.symm.trans y)).elim
  · exact congrArg some (u.trans v.symm)

private theorem array_empty {id : F} (ten : id ≠ 10) (twelve : id ≠ 12) :
    Arrays.Kind.expr.read storeTraces id = [] := by
  have none : ¬ ∃ a, Arrays.Kind.expr.HasRow storeTraces id a := by
    rintro ⟨a, row⟩
    rcases array_row.mp row with ⟨same, _⟩ | ⟨same, _⟩
    · exact ten same
    · exact twelve same
  rw [Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right none]
  simp [cell]

private theorem levels_empty (id : F) : Arrays.readLevels storeTraces id = [] := by
  have none : ¬ ∃ a, Arrays.Kind.level.HasRow storeTraces id a := by
    rintro ⟨a, trace, j, fields, found, _⟩
    exact absurd (show some none = some (some trace) from found.traceAt) (by simp)
  rw [Arrays.readLevels, Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right none]
  simp [cell]

private theorem expr_none (d : Decoders) : readExpr d storeTraces 4 = .bvar 0 := by
  have none : ¬ ∃ a, HasRow storeTraces 4 a := by
    rintro ⟨a, row⟩
    rcases expr_row.mp row with ⟨same, _⟩ | ⟨same, _⟩ <;> revert same <;> decide
  rw [readExpr, rowAt, dite_eq_right none]

private theorem readArray_empty (d : Decoders) : Arrays.readArray d storeTraces 5 = [] := by
  rw [Arrays.readArray, array_empty (by decide) (by decide), List.map_nil]

private theorem read_members (d : Decoders) :
    Arrays.readArray (Arrays.withLevels d storeTraces) storeTraces 10 = [.const (d.slot 1) []] := by
  rw [Arrays.readArray, Arrays.Kind.read, array_at (array_row.mpr (.inl ⟨rfl, rfl⟩))]
  change (Arrays.Kind.expr.read storeTraces 5 ++ [8]).map _ = _
  rw [array_empty (by decide) (by decide), List.nil_append, List.map_singleton, readExpr,
    expr_at (expr_row.mpr (.inl ⟨rfl, rfl⟩))]
  change [VLean.Expr.const (d.slot 1) (Arrays.readLevels storeTraces 0)] = _
  rw [levels_empty]

private theorem read_ctors (d : Decoders) :
    Arrays.readArray (Arrays.withLevels d storeTraces) storeTraces 12 = [.const (d.slot 4) []] := by
  rw [Arrays.readArray, Arrays.Kind.read, array_at (array_row.mpr (.inr ⟨rfl, rfl⟩))]
  change (Arrays.Kind.expr.read storeTraces 5 ++ [12]).map _ = _
  rw [array_empty (by decide) (by decide), List.nil_append, List.map_singleton, readExpr,
    expr_at (expr_row.mpr (.inr ⟨rfl, rfl⟩))]
  change [VLean.Expr.const (d.slot 4) (Arrays.readLevels storeTraces 0)] = _
  rw [levels_empty]

/-- The header, source, inference and array premises hold together, with an entry on every
header bus these rules read and a request on each source bus. The head normalization,
comparison and literal lookups of the inference rules are not exercised. -/
theorem lookups_satisfiable (d : Decoders) (injective : Function.Injective d.slot)
    (B : Infer.Bundle) :
    ∃ (events : List Event) (traces : List (Option Trace)) (p : PublicBlock) (w : RelaxedWitness)
      (rows : ClassRows) (slotClass : Nat → Nat) (env : ConLeche.Env),
      HeaderReads events (Arrays.withLevels d traces) traces 10 3 p w rows slotClass ∧
      SourceReads events (Arrays.withLevels d traces) traces 10 3 env ∧
      Infer.Reads events d traces 10 3 1 B ∧
      BlockArray (Arrays.withLevels d traces) traces 10 p ∧
      (∀ bus ∈ [222, 223, 226, 227, 228, 230, 231, 232, 233, 241, 244, 284, 286],
        ∃ message, ((bus, message), (1 : F)) ∈ events) ∧
      p.original.members.length = 1 ∧ rows.count = 1 ∧ rows.member 0 = 1 := by
  let D := Arrays.withLevels d storeTraces
  let N := blockNames false
  let former : Constant := ⟨d.slot 1, .anonymous, .bvar 0⟩
  let ctor : Constructor :=
    { index := d.slot 2, name := .anonymous, type := .bvar 0, numFields := 1, rhs := .bvar 0 }
  let p : PublicBlock := ⟨⟨0, 0, [⟨former, 0, [ctor], former, false⟩], false, false⟩, []⟩
  let slots : List ConLeche.ClassSlot :=
    [.motive ⟨indexNames.constant (d.slot 1), [], []⟩,
      .minor 0 (indexNames.constant (d.slot 2)) [(0, 0)]]
  let w : RelaxedWitness :=
    { sort := level N (Levels.read storeTraces 0), params := [], holes := [], read := ⟨slots, [0]⟩
      classes := [], gen := ⟨0, [], [], [], [], [], .zero, []⟩, tables := [], data := [], gtys := []
      gens := [] }
  let rows : ClassRows :=
    { count := 1, ind := fun _ => d.slot 1, lvls := fun _ => [], ds := fun _ => []
      numParams := fun _ => 0, numIndices := fun _ => 0, member := fun _ => 1
      numCtors := fun _ => 1, ctor := fun _ _ => (d.slot 2, 1) }
  let ind := indexNames.constant (d.slot 3)
  let made := indexNames.constant (d.slot 4)
  let caps : ConLeche.IndCaps := { all := [ind], nparams := 0, nIdx := 0, ctors := [made] }
  let indInfo : ConLeche.ConstantInfo := .indInfo ⟨ind, formals 0, encode (formals 0) (.bvar 0)⟩ caps
  let ctorInfo : ConLeche.ConstantInfo := .ctorInfo ⟨made, [], .const ind []⟩ 0 0 ind
  let env : ConLeche.Env := ⟨[indInfo, ctorInfo], []⟩
  have apart : ind ≠ made := fun same => (by decide : (3 : F) ≠ 4) (injective (indexNames_injective same))
  have other : ind ≠ indexNames.constant (d.slot 1) :=
    fun same => (by decide : (3 : F) ≠ 1) (injective (indexNames_injective same))
  have other' : made ≠ indexNames.constant (d.slot 1) :=
    fun same => (by decide : (4 : F) ≠ 1) (injective (indexNames_injective same))
  have findInd : env.find? ind = some indInfo := by
    simp [ConLeche.Env.find?, env, indInfo, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal]
  have findCtor : env.find? made = some ctorInfo := by
    simp [ConLeche.Env.find?, env, indInfo, ctorInfo, ConLeche.ConstantInfo.name,
      ConLeche.ConstantInfo.toConstantVal, apart]
  have findNone : env.find? (indexNames.constant (d.slot 1)) = none := by
    simp [ConLeche.Env.find?, env, indInfo, ctorInfo, ConLeche.ConstantInfo.name,
      ConLeche.ConstantInfo.toConstantVal, other, other']
  have entry : ConLeche.nestCtorEntry ind ctorInfo = some (⟨made, [], .const ind []⟩, 0, 0) := by
    simp [ConLeche.nestCtorEntry, ctorInfo, ConLeche.Expr.stripPis, ConLeche.Expr.getAppFn]
  refine ⟨[((222, [10,3,0,0,0,0,1,1,0,2,1,1,0,0,2,0,0,0]), 1),
    ((223, [10,3,5,5,5,5,5,0,0,0,0,5,5,5]), 1), ((226, [10,3,0,1,0,1,4,4]), 1),
    ((227, [10,3,0,0,2,1,4,4]), 1), ((228, [10,3,0,1,0,0,1,4,0,4]), 1),
    ((230, [10,3,0,1,1,0,5,0,0,0]), 1), ((230, [10,3,1,0,0,0,5,0,2,1]), 1),
    ((231, [10,3,1,0,0,0]), 1), ((232, [10,3,0,1,0,5,0,0,1,1,4]), 1),
    ((233, [10,3,0,0,2,1]), 1), ((241, [10,3,0,3,0,4,0,0,5,12]), 1), ((244, [10,3,1,0]), 1),
    ((284, [10,3,3,4,1,0,0]), 1), ((286, [10,3,3,0,12]), 1)],
    storeTraces, p, w, rows, fun _ => 0, env, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · constructor
    · intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      simp at sent
      obtain ⟨-, -, rfl, -, rfl, rfl, -, rfl, rfl, -, -, -, rfl, rfl, -⟩ := sent
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro params holes tHoles phs chs idLv shLv recLv elim names recs apps sent
      simp at sent
      obtain ⟨rfl, -, -, -, -, -, rfl, -⟩ := sent
      exact ⟨by rw [readTerms, readArray_empty]; rfl, by rw [levels_empty]; rfl⟩
    · intro i slot ni nc ty typer sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := sent
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · intro i j slot nf ty typer sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := sent
      exact ⟨_, ctor, rfl, rfl, rfl, rfl⟩
    · intro i slot ni tgt nr ty cls gty sent
      simp at sent
      obtain ⟨rfl, -, rfl, -, -, rfl, rfl, -⟩ := sent
      exact ⟨_, rfl, rfl, by rw [readTerm, expr_none]; rfl, rfl⟩
    · intro s motive ind lvls ds cls x nIhs sent
      simp at sent
      rcases sent with ⟨rfl, rfl, rfl, rfl, rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -, -, rfl, rfl, rfl⟩
      · refine .inl ⟨rfl, rfl, ?_⟩
        rw [levels_empty, readTerms, readArray_empty]
        rfl
      · exact .inr ⟨rfl, [(0, 0)], rfl, rfl⟩
    · intro s l field cls sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨0, _, _, rfl, rfl⟩
    · intro cls ind lvls ds np ni member nc ty sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := sent
      exact ⟨rfl, (levels_empty 0).symm, (readArray_empty D).symm, rfl, rfl, rfl, rfl⟩
    · intro cls j slot nf sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
      rfl
  · constructor
    · intro i u ty np ni all cs sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := sent
      rw [expr_none]
      exact ⟨caps, findInd, rfl, Nat.le_refl 0⟩
    · intro i sent cv caps
      simp at sent
      subst sent
      change env.find? (indexNames.constant (d.slot 1)) ≠ _
      rw [findNone]
      simp
    · intro i np cs sent
      simp at sent
      obtain ⟨rfl, rfl, rfl⟩ := sent
      refine ⟨[(⟨made, [], .const ind []⟩, 0)], ?_, ?_⟩
      · change ConLeche.targetCtorsOf (ConLeche.mkFEnv env) ind = _
        simp only [ConLeche.targetCtorsOf, ConLeche.nestContainer, ConLeche.mkFEnv_find?, findInd,
          indInfo, caps, List.filterMap_cons, List.filterMap_nil, findCtor, Option.bind_some, entry]
        rfl
      · rw [readTerms, read_ctors]
        rfl
    · intro i slot np nf sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨ctorInfo, _, findCtor, entry⟩
  · constructor
    case natBound =>
      intro e n sent
      simp at sent
    all_goals
      intros
      simp_all [Infer.Unit]
  · exact read_members d
  · simp

end VLean.K.Nested.Classes
