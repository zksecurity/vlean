import Proof.K.Nested.RootWalk.Premises

/-! The lookup premises `Outside`, `Views`, `Walk` and `Block.Own` of the root
walk rules can hold together, with a unit request on each of the fifteen buses
which they interpret directly. The stores hold one sort, three constants and
an array for each of these four entries. The block has one member with one
constructor, and the earlier declarations are an inductive type without
constructors and a constructor of the member. The inference premises are used
at no request here. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Infer (Bundle readE readA)
open Select (name readL)

private def exprRows : Trace :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], #[1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0],
    #[1, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0], #[1, 3, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0]]

private def arrayRows : Trace :=
  #[#[1, 1, 0, 0, 0, 0, 0, 1, 0, 4], #[1, 2, 0, 0, 0, 0, 0, 1, 0, 12],
    #[1, 3, 0, 0, 0, 0, 0, 1, 0, 8], #[1, 4, 0, 0, 0, 0, 0, 1, 0, 0]]

private def blockTraces : List (Option Trace) :=
  List.replicate 9 none ++ [some arrayRows] ++ List.replicate 36 none ++ [some exprRows]

private theorem expr_row {id : F} {a : Array F} (row : HasRow blockTraces id a) :
    ∃ j < 4, id = [0, 4, 8, 12].getD j 0 ∧ a = exprRows[j]?.getD #[] := by
  obtain ⟨arity, trace, j, fields, read, rfl⟩ := row
  have single : arity = 0 ∧ trace = exprRows := by
    have h := read.traceAt
    fin_cases arity
    · exact ⟨rfl, (Option.some.inj (Option.some.inj h)).symm⟩
    all_goals exact absurd h (by simp [blockTraces, Stores.Store.air])
  obtain ⟨rfl, rfl⟩ := single
  have small : j < 4 := read.inBounds
  refine ⟨j, small, read.indexEq.trans ?_, rfl⟩
  interval_cases j <;> decide

private theorem expr_at {j : Nat} (small : j < 4) :
    rowAt blockTraces ([0, 4, 8, 12].getD j 0) = some (exprRows[j]?.getD #[]) := by
  have ex : ∃ a, HasRow blockTraces ([0, 4, 8, 12].getD j 0) a := by
    refine ⟨_, 0, exprRows, j, _, ⟨rfl, small, ?_, ?_, rfl⟩, rfl⟩ <;> interval_cases j <;> decide
  rw [rowAt, dite_eq_left ex]
  obtain ⟨i, less, index, row⟩ := expr_row (Classical.choose_spec ex)
  have same : j = i := by
    interval_cases j <;> interval_cases i <;> first | rfl | exact absurd index (by decide)
  rw [row, same]

private theorem array_row {id : F} {a : Array F} (row : Arrays.Kind.expr.HasRow blockTraces id a) :
    ∃ j < 4, id = [1, 2, 3, 4].getD j 0 ∧ a = arrayRows[j]?.getD #[] := by
  obtain ⟨trace, j, fields, read, rfl⟩ := row
  obtain rfl : trace = arrayRows := (Option.some.inj (Option.some.inj read.traceAt)).symm
  have small : j < 4 := read.inBounds
  refine ⟨j, small, read.indexEq.trans ?_, rfl⟩
  interval_cases j <;> decide

private theorem array_zero : Arrays.Kind.expr.read blockTraces 0 = [] := by
  rw [Arrays.Kind.read]
  exact ite_eq_right fun h => Nat.not_lt_zero _ h.2

private theorem array_one {j : Nat} (small : j < 4) :
    Arrays.Kind.expr.read blockTraces ([1, 2, 3, 4].getD j 0) = [[4, 12, 8, 0].getD j 0] := by
  have ex : ∃ a, Arrays.Kind.expr.HasRow blockTraces ([1, 2, 3, 4].getD j 0) a := by
    refine ⟨_, arrayRows, j, _, ⟨rfl, small, ?_, ?_, rfl⟩, rfl⟩ <;> interval_cases j <;> decide
  have row : Arrays.Kind.expr.rowAt blockTraces ([1, 2, 3, 4].getD j 0) = arrayRows[j]?.getD #[] := by
    rw [Arrays.Kind.rowAt, dite_eq_left ex]
    obtain ⟨i, less, index, row⟩ := array_row (Classical.choose_spec ex)
    have same : j = i := by
      interval_cases j <;> interval_cases i <;> first | rfl | exact absurd index (by decide)
    rw [row, same]
  rw [Arrays.Kind.read, row]
  interval_cases j <;>
    exact (ite_eq_left (by decide)).trans (congrArg (· ++ _) array_zero)

private theorem levels_none (id : F) : Arrays.readLevels blockTraces id = [] := by
  have noRow : ¬ ∃ a, Arrays.Kind.level.HasRow blockTraces id a := by
    rintro ⟨a, trace, j, fields, row, _⟩
    exact absurd row.traceAt (by simp [blockTraces, Arrays.Kind.store, Stores.Store.air])
  rw [Arrays.readLevels, Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right noRow]
  simp [show cell (#[] : Array F) 7 ≠ 1 by decide]

private theorem level_none (id : F) : Levels.read blockTraces id = .zero := by
  have noRow : ¬ Levels.Stored blockTraces id := by
    rintro ⟨trace, j, fields, row⟩
    exact absurd row.traceAt (by simp [blockTraces, Stores.Store.air])
  rw [Levels.read, Levels.decode, Levels.rowAt, dite_eq_right noRow]

/-- The expression read at each stored index. -/
private theorem exprs (d : Decoders) :
    readExpr (Arrays.withLevels d blockTraces) blockTraces 0 = .sort .zero ∧
      readExpr (Arrays.withLevels d blockTraces) blockTraces 4 = .const (d.slot 0) [] ∧
      readExpr (Arrays.withLevels d blockTraces) blockTraces 8 = .const (d.slot 1) [] ∧
      readExpr (Arrays.withLevels d blockTraces) blockTraces 12 = .const (d.slot 2) [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readExpr, show rowAt blockTraces 0 = _ from expr_at (j := 0) (by decide)]
    exact congrArg _ (level_none _)
  · rw [readExpr, show rowAt blockTraces 4 = _ from expr_at (j := 1) (by decide)]
    exact congrArg _ (levels_none _)
  · rw [readExpr, show rowAt blockTraces 8 = _ from expr_at (j := 2) (by decide)]
    exact congrArg _ (levels_none _)
  · rw [readExpr, show rowAt blockTraces 12 = _ from expr_at (j := 3) (by decide)]
    exact congrArg _ (levels_none _)

private def familyEnvironment : Core.Environment :=
  { Core.Admission.empty.1 with constType := fun _ _ _ _ => True }

/-- An entry of the witness: a name, no universe parameters, and a sort. -/
private def entry (n : ConLeche.Name) : ConLeche.ConstantVal := ⟨n, [], .sort .zero⟩

private def requests : List (Nat × List F) :=
  [(222, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]),
   (223, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (226, [0, 0, 0, 0, 0, 1, 0, 0]), (227, [0, 0, 0, 0, 2, 0, 0, 0]),
   (232, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (241, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (242, [0, 0, 0, 3, 0, 0, 0, 0, 0]), (244, [0, 0, 0, 2]), (252, [0, 1, 2]),
   (271, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (272, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1]),
   (273, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4]), (280, [0, 0, 0, 1, 0]),
   (281, [0, 0, 1, 1, 0, 0, 0, 0]), (289, [0, 0, 1, 0, 0, 0, 0, 0])]

theorem premises_satisfiable (d : Decoders) (slots : Function.Injective d.slot) :
    ∃ (events : List Event) (traces : List (Option Trace)) (B : Bundle) (K : Block),
      (∀ bus ∈ [222, 223, 226, 227, 232, 241, 242, 244, 252, 271, 272, 273, 280, 281, 289],
        ∃ message, Infer.Unit events bus message) ∧
      Outside events d traces 0 0 B K ∧ Views events d traces 0 0 B K.find? ∧
      Walk events d traces 0 0 B K ∧ K.Own ∧ K.shape.members.length = 1 := by
  let n (i : F) := name d i
  have ne {i j : F} (h : i ≠ j) : n i ≠ n j := fun same =>
    h (slots (ConLeche.Name.num.inj same).2)
  let caps : ConLeche.IndCaps := { (default : ConLeche.IndCaps) with all := [], nparams := 0, ctors := [] }
  let view : ConLeche.Env :=
    { (default : ConLeche.Env) with
      consts := [.indInfo (entry (n 1)) caps, .ctorInfo (entry (n 3)) 0 0 (n 0)] }
  let B : Bundle :=
    { source := Core.Admission.empty.1, stage := (familyEnvironment, Core.Admission.empty.2),
      params := [], view, large := false }
  let x : ConLeche.ConstantVal × Nat := (entry (n 2), 0)
  let M : ConLeche.MemberShape := ⟨entry (n 0), entry (n 0), 0, [x]⟩
  let major : ConLeche.TargetMajor :=
    { (default : ConLeche.TargetMajor) with ind := n 1, lvls := [], ds := [], nPc := 0 }
  let K : Block :=
    { shape := { (default : ConLeche.BlockShape) with
        members := [M], nP := 0, resSort := .zero, large := false }
      params := [], find? := view.find?, holes := [], classes := [major], rows := fun _ => True
      table := fun m => if m = n 2 then some x else none }
  let events : List Event := requests.map (·, 1)
  obtain ⟨sort, first, second, third⟩ := exprs d
  have sortE : readE B d blockTraces 0 = .sort .zero := by
    rw [readE, Shift.readTerm, sort]
    rfl
  have empty : readA B d blockTraces 0 = [] := by
    simp [readA, Shift.readTerms, Arrays.readArray, array_zero]
  have levels : readL B blockTraces 0 = [] := by simp [readL, levels_none]
  have names0 : readN B d blockTraces 0 = [] := by
    simp [readN, Replace.readNames, Arrays.readArray, array_zero]
  have names1 : readN B d blockTraces 1 = [n 0] := by
    rw [readN, Replace.readNames, Arrays.readArray, show Arrays.Kind.expr.read blockTraces 1 = [4]
      from array_one (j := 0) (by decide), List.map_cons, first]
    rfl
  have occNames : Occur.readNames B.names (Arrays.withLevels d blockTraces) blockTraces 1 = [n 0] := by
    rw [Occur.readNames, Occur.readSlots, Arrays.readArray, show Arrays.Kind.expr.read blockTraces 1 = [4]
      from array_one (j := 0) (by decide), List.map_cons, first]
    rfl
  have names2 : readN B d blockTraces 2 = [n 2] := by
    rw [readN, Replace.readNames, Arrays.readArray, show Arrays.Kind.expr.read blockTraces 2 = [12]
      from array_one (j := 1) (by decide), List.map_cons, third]
    rfl
  have names3 : readN B d blockTraces 3 = [n 1] := by
    rw [readN, Replace.readNames, Arrays.readArray, show Arrays.Kind.expr.read blockTraces 3 = [8]
      from array_one (j := 2) (by decide), List.map_cons, second]
    rfl
  have types : readA B d blockTraces 4 = [.sort .zero] := by
    rw [readA, Shift.readTerms, Arrays.readArray, show Arrays.Kind.expr.read blockTraces 4 = [0]
      from array_one (j := 3) (by decide), List.map_cons, sort]
    rfl
  have found1 : view.find? (n 1) = some (.indInfo (entry (n 1)) caps) := by
    simp [view, ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
      entry]
  have found3 : view.find? (n 3) = some (.ctorInfo (entry (n 3)) 0 0 (n 0)) := by
    simp [view, ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
      entry, ne (show (1 : F) ≠ 3 by decide)]
  have found0 : view.find? (n 0) = none := by
    simp [view, ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
      entry, ne (show (1 : F) ≠ 0 by decide), ne (show (3 : F) ≠ 0 by decide)]
  have same : ConLeche.Level.isEquiv .zero .zero = some true := by decide
  have inst : InstLit K.ctx 1 ⟨n 1, [], []⟩ 0 (.sort .zero) :=
    ⟨entry (n 1), caps, .zero, found1, rfl, rfl, rfl, rfl, rfl, rfl, same, rfl⟩
  have member {bus : Nat} {args : List F} (sent : Infer.Unit events bus args) :
      (bus, args) ∈ requests := by simpa [Infer.Unit, events] using sent
  have none' {bus : Nat} {args : List F} (sent : Infer.Unit events bus args)
      (other : bus ∉ requests.map Prod.fst) : False :=
    other (List.mem_map.mpr ⟨_, member sent, rfl⟩)
  refine ⟨events, blockTraces, B, K, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro bus among
    have listed : ∀ bus ∈ [222, 223, 226, 227, 232, 241, 242, 244, 252, 271, 272, 273, 280, 281, 289],
        bus ∈ requests.map Prod.fst := by decide
    obtain ⟨⟨_, message⟩, mem, rfl⟩ := List.mem_map.mp (listed bus among)
    exact ⟨message, List.mem_map.mpr ⟨_, mem, rfl⟩⟩
  · constructor
    case infer =>
      constructor
      case natBound => exact fun sent _ => (none' sent (by decide)).elim
      case viewAny => exact fun sent _ => (none' sent (by decide)).elim
      all_goals
        intros
        rename_i sent
        exact (none' sent (by decide)).elim
    case counts =>
      intro q nu np large members nr na ns nc nmin nrt nt rp sort' isProp rec sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      refine ⟨rfl, rfl, ?_, ?_⟩
      · rw [level_none]
        rfl
      · change (1 : F) = Occur.bit (ConLeche.Level.isEquiv .zero .zero == some true)
        rw [same]
        rfl
    case header =>
      intro ps holes tHoles phs chs idLv shLv recLv elim names recs apps sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨empty, empty, empty, occNames, names1, levels⟩
    case member =>
      intro t slot nIdx nCtors ty tyR sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨M, rfl, rfl, rfl, sortE⟩
    case ctor =>
      intro t j slot nF ty tyR sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨M, x, rfl, rfl, rfl, rfl, sortE⟩
    case ctorList =>
      intro slot j cs sent M' mem named count
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl⟩ := eqs
      obtain rfl := List.mem_singleton.mp mem
      exact names2
    case cls =>
      intro i ind lvls ds nPc nIdx mem nCtors formerTy sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨major, rfl, rfl, levels, empty, rfl⟩
  · constructor
    · intro i u ty np ni all ctors sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨_, _, found1, rfl, names0.symm⟩
    · intro i u ty np nf parent sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      refine ⟨_, _, found3, ?_⟩
      rw [sort]
      rfl
    · intro i sent cv np nf parent found
      have zero : i = 0 := by simpa [requests] using member sent
      subst zero
      cases found0.symm.trans found
  · constructor
    · intro h m act pK pH pB base nF j cur ks nds res sent _ _ _ _
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      rw [empty]
      exact ⟨[], .teleNil⟩
    · intro h m act pK pH pB hi us ds names holes cs j sent _ _ _ _ _ L listed
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      rw [names2] at listed
      have emptyList : L = [] := (Option.some.inj (show some [] = some L from listed)).symm
      rw [emptyList]
      exact .ctorsNil
    · intro h m act pK pH pB us ds gN gT sent _ _ _ _
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      refine ⟨[(n 1, .sort .zero)], names3.symm, types.symm, ?_⟩
      rw [levels, empty]
      have container : ConLeche.nestContainer K.ctx (n 1) = some (0, []) := by
        rw [ConLeche.nestContainer, show K.ctx.find? (n 1) = _ from found1]
        rfl
      have outside : K.ctx.names.contains (n 1) = false := by
        simpa [Block.ctx, ConLeche.BlockShape.nestCtx, ConLeche.BlockShape.memberNames, K, M, entry]
          using ne (show (1 : F) ≠ 0 by decide)
      have mates : ConLeche.nestFrameMates K.ctx (n 1) = [] := by
        rw [ConLeche.nestFrameMates, ConLeche.nestBlockOf, show K.ctx.find? (n 1) = _ from found1]
        rfl
      refine .frame (m := 0) (ctors := []) (by simp) ⟨outside, ?_⟩ ⟨[], container⟩ (by simp) ?_
        (by simp) ?_ ?_ ?_ (Nat.le_refl _) .ctorsNil
      · exact fun h => by cases h
      · intro q mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨0, inst⟩
      · change [n 1] = n 1 :: ConLeche.nestFrameMates K.ctx (n 1)
        rw [mates]
      · change ConLeche.groupCtors K.ctx 0 [n 1] = some []
        rw [ConLeche.groupCtors, container]
        rfl
      · intro q mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_, _, found1, rfl, rfl, .nil _⟩
    · intro fvs fuel i sent l _ field found
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl⟩ := eqs
      rw [empty] at found
      cases found
    · intro hi i us ds nI cty sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      rw [levels, empty, sortE]
      exact inst
    · intro names us ds holes cty out sent _ _
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      rw [names1, levels, empty, sortE]
      rfl
  · intro M' mem y among
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp among
    exact ite_eq_left rfl

end VLean.K.Nested.RootWalk
