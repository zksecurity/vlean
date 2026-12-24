import Proof.K.Nested.Formation.WalkView.Fields

/-! The block and source premises of `walkView` hold together with its result,
at unit requests on all the buses which they mention. The source list has one
family with one constructor, and the block has one member with one constructor.
Bus 245 is read at both constructors, and the container has a kept constructor.
The checked key and its declaration history are not part of this witness. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.WalkView
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Infer (Unit)
open Select (name)
open RootWalk (walkBundle certificateBlock MaterializedCtors)

/-- Expression 0 is a sort, and 4, 8 and 12 are the constants of slots 1, 2 and 3. -/
private def exprRows : Trace :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], #[1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0],
    #[1, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0], #[1, 3, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0]]

/-- Array 1 is `[4]` and array 2 is `[8]`. -/
private def arrayRows : Trace :=
  #[#[1, 1, 0, 0, 0, 0, 0, 1, 0, 4], #[1, 2, 0, 0, 0, 0, 0, 1, 0, 8]]

private def stores : List (Option Trace) :=
  List.replicate 9 none ++ [some arrayRows] ++ List.replicate 36 none ++ [some exprRows]

private theorem expr_row {id : F} {a : Array F} (row : HasRow stores id a) :
    ∃ j < 4, id = [0, 4, 8, 12].getD j 0 ∧ a = exprRows[j]?.getD #[] := by
  obtain ⟨arity, trace, j, fields, read, rfl⟩ := row
  have single : arity = 0 ∧ trace = exprRows := by
    have h := read.traceAt
    fin_cases arity
    · exact ⟨rfl, (Option.some.inj (Option.some.inj h)).symm⟩
    all_goals exact absurd h (by simp [stores, Stores.Store.air])
  obtain ⟨rfl, rfl⟩ := single
  have small : j < 4 := read.inBounds
  refine ⟨j, small, read.indexEq.trans ?_, rfl⟩
  interval_cases j <;> decide

private theorem expr_at {j : Nat} (small : j < 4) :
    rowAt stores ([0, 4, 8, 12].getD j 0) = some (exprRows[j]?.getD #[]) := by
  have ex : ∃ a, HasRow stores ([0, 4, 8, 12].getD j 0) a := by
    refine ⟨_, 0, exprRows, j, _, ⟨rfl, small, ?_, ?_, rfl⟩, rfl⟩ <;> interval_cases j <;> decide
  rw [rowAt, dite_eq_left ex]
  obtain ⟨i, less, index, row⟩ := expr_row (Classical.choose_spec ex)
  have same : j = i := by
    interval_cases j <;> interval_cases i <;> first | rfl | exact absurd index (by decide)
  rw [row, same]

private theorem array_row {id : F} {a : Array F} (row : Arrays.Kind.expr.HasRow stores id a) :
    ∃ j < 2, id = [1, 2].getD j 0 ∧ a = arrayRows[j]?.getD #[] := by
  obtain ⟨trace, j, fields, read, rfl⟩ := row
  obtain rfl : trace = arrayRows := (Option.some.inj (Option.some.inj read.traceAt)).symm
  have small : j < 2 := read.inBounds
  refine ⟨j, small, read.indexEq.trans ?_, rfl⟩
  interval_cases j <;> decide

private theorem array_zero : Arrays.Kind.expr.read stores 0 = [] := by
  rw [Arrays.Kind.read]
  exact ite_eq_right fun h => Nat.not_lt_zero _ h.2

private theorem array_one {j : Nat} (small : j < 2) :
    Arrays.Kind.expr.read stores ([1, 2].getD j 0) = [[4, 8].getD j 0] := by
  have ex : ∃ a, Arrays.Kind.expr.HasRow stores ([1, 2].getD j 0) a := by
    refine ⟨_, arrayRows, j, _, ⟨rfl, small, ?_, ?_, rfl⟩, rfl⟩ <;> interval_cases j <;> decide
  have row : Arrays.Kind.expr.rowAt stores ([1, 2].getD j 0) = arrayRows[j]?.getD #[] := by
    rw [Arrays.Kind.rowAt, dite_eq_left ex]
    obtain ⟨i, less, index, row⟩ := array_row (Classical.choose_spec ex)
    have same : j = i := by
      interval_cases j <;> interval_cases i <;> first | rfl | exact absurd index (by decide)
    rw [row, same]
  rw [Arrays.Kind.read, row]
  interval_cases j <;> exact (ite_eq_left (by decide)).trans (congrArg (· ++ _) array_zero)

private theorem levels_none (id : F) : Arrays.readLevels stores id = [] := by
  have noRow : ¬ ∃ a, Arrays.Kind.level.HasRow stores id a := by
    rintro ⟨a, trace, j, fields, row, _⟩
    exact absurd row.traceAt (by simp [stores, Arrays.Kind.store, Stores.Store.air])
  rw [Arrays.readLevels, Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right noRow]
  simp [show cell (#[] : Array F) 7 ≠ 1 by decide]

private theorem level_none (id : F) : Levels.read stores id = .zero := by
  have noRow : ¬ Levels.Stored stores id := by
    rintro ⟨trace, j, fields, row⟩
    exact absurd row.traceAt (by simp [stores, Stores.Store.air])
  rw [Levels.read, Levels.decode, Levels.rowAt, dite_eq_right noRow]

private theorem exprs (d : Decoders) :
    readExpr (Arrays.withLevels d stores) stores 0 = .sort .zero ∧
      readExpr (Arrays.withLevels d stores) stores 4 = .const (d.slot 1) [] ∧
      readExpr (Arrays.withLevels d stores) stores 8 = .const (d.slot 2) [] ∧
      readExpr (Arrays.withLevels d stores) stores 12 = .const (d.slot 3) [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readExpr, show rowAt stores 0 = _ from expr_at (j := 0) (by decide)]
    exact congrArg _ (level_none _)
  · rw [readExpr, show rowAt stores 4 = _ from expr_at (j := 1) (by decide)]
    exact congrArg _ (levels_none _)
  · rw [readExpr, show rowAt stores 8 = _ from expr_at (j := 2) (by decide)]
    exact congrArg _ (levels_none _)
  · rw [readExpr, show rowAt stores 12 = _ from expr_at (j := 3) (by decide)]
    exact congrArg _ (levels_none _)

private theorem arrays (d : Decoders) :
    Arrays.readArray (Arrays.withLevels d stores) stores 1 = [.const (d.slot 1) []] ∧
      Arrays.readArray (Arrays.withLevels d stores) stores 2 = [.const (d.slot 2) []] := by
  constructor
  · rw [Arrays.readArray, show Arrays.Kind.expr.read stores 1 = [4] from array_one (j := 0) (by decide),
      List.map_singleton, (exprs d).2.1]
  · rw [Arrays.readArray, show Arrays.Kind.expr.read stores 2 = [8] from array_one (j := 1) (by decide),
      List.map_singleton, (exprs d).2.2.1]

/-- Slot 1 is the source family, slot 2 its constructor, slot 3 the member of
the block, slot 4 its constructor and slot 5 its recursor. -/
private def requests : List (Nat × List F) :=
  [(222, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]),
   (226, [0, 0, 0, 3, 0, 1, 0, 0]), (227, [0, 0, 0, 0, 4, 0, 12, 12]),
   (241, [0, 0, 0, 1, 0, 0, 0, 0, 1, 2]), (242, [0, 0, 0, 2, 0, 4, 0, 0, 1]),
   (245, [0, 0, 2, 0, 4, 0, 0]), (245, [0, 0, 4, 0, 12, 0, 0]), (286, [0, 0, 1, 0, 2])]

/-- The premises of `walkView` on the block and the source list at key `(0, 0)`,
a request on every bus which they mention, the three lookups, and a container
with one constructor. -/
structure Premises (events : List Event) (d : Decoders) (traces : List (Option Trace)) (roles : Roles)
    {before : Context} {groups : List SourceGroup} (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) : Prop where
  requested : ∀ bus ∈ [222, 226, 227, 241, 242, 245, 286], ∃ message, Unit events bus message
  source : Unit events 245 [0, 0, 2, 0, 4, 0, 0]
  own : Unit events 245 [0, 0, 4, 0, 12, 0, 0]
  tables : View.BlockTables events d traces 0 0 p w
  scope : Typing.BlockScope before p
  former : Select.Materialized events d traces 0 0 src
  constructor : MaterializedCtors events d traces 0 0 src
  selected : ∀ {i u ty np nf : F}, Unit events 245 [0, 0, i, u, ty, np, nf] →
    ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
      (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries
  lookups : Lookups events d traces 0 0 (walkBundle roles src p) (certificateBlock roles src p w).ctx
    (fun n => ((certificateBlock roles src p w).table n).getD default)
  container : ∃ x, ConLeche.nestContainer (certificateBlock roles src p w).ctx (name d 1) = some (0, [x])

private theorem premises_at (d : Decoders) (slots : Function.Injective d.slot)
    (level : d.readLevel = Levels.read stores) (levels : d.readLevels = Arrays.readLevels stores)
    (roles : Roles) (w : RelaxedWitness) :
    ∃ (events : List Event) (before : Context) (groups : List SourceGroup)
      (src : Sources before groups) (p : PublicBlock),
      Premises events d stores roles src p w := by
  have same : Arrays.withLevels d stores = d := Typing.withLevels_eq level levels
  have read := exprs d
  have lists := arrays d
  rw [same] at read lists
  obtain ⟨sort, family, _, former⟩ := read
  obtain ⟨allRead, ctorsRead⟩ := lists
  have ne {i j : F} (h : i ≠ j) : d.slot i ≠ d.slot j := fun e => h (slots e)
  let mk : Constant := ⟨d.slot 2, .anonymous, .const (d.slot 1) []⟩
  let m0 : SourceMember := ⟨⟨d.slot 1, .anonymous, .sort .zero⟩, 0, [mk]⟩
  let g0 : SourceGroup := ⟨0, 0, [m0], false⟩
  let before : Context :=
    ({ Core.Admission.empty.1 with
        constType := fun i u t _ => u = 0 ∧
          ((i = d.slot 1 ∧ t = .sort .zero) ∨ (i = d.slot 2 ∧ t = .const (d.slot 1) [])) },
      { Core.Admission.empty.2 with
        indData := fun i np ni nc rec => i = d.slot 1 ∧ np = 0 ∧ ni = 0 ∧ nc = 1 ∧ rec = 0
        ctorData := fun i np nf _ => i = d.slot 2 ∧ np = 0 ∧ nf = 0
        ctorOf := fun i parent j => i = d.slot 2 ∧ parent = d.slot 1 ∧ j = 0 })
  let src : Sources before [g0] :=
    { entries := [.former g0 m0, .ctor g0 m0 mk 0 0]
      distinct := by
        simp [SourceEntry.index, m0, mk, ne (show (1 : F) ≠ 2 by decide)]
      valid := by
        intro e mem
        rcases List.mem_pair.mp mem with rfl | rfl
        · exact ⟨⟨0, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, Nat.le_refl 0⟩, List.mem_singleton_self _,
            List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨⟨0, rfl, .inr ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, Nat.le_refl 0⟩, List.mem_singleton_self _,
            List.mem_singleton_self _, rfl, ⟨rfl, rfl, rfl⟩, 0, rfl, rfl, rfl⟩
      complete := by
        intro e mem g m eq j c at_
        rcases List.mem_pair.mp mem with rfl | rfl
        · cases eq
          obtain ⟨zero, rfl⟩ : j = 0 ∧ mk = c := by simpa [m0, List.getElem?_singleton] using at_
          exact ⟨0, zero ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
        · cases eq }
  let x : Constructor := ⟨⟨d.slot 4, .anonymous, .const (d.slot 3) []⟩, 0, .bvar 0⟩
  let m : Core.Families.Member :=
    ⟨⟨d.slot 3, .anonymous, .sort .zero⟩, 0, [x], ⟨d.slot 5, .anonymous, .sort .zero⟩, false⟩
  let p : PublicBlock := ⟨⟨0, 0, [m], false, false⟩, []⟩
  let events : List Event := requests.map (·, 1)
  have member {bus : Nat} {args : List F} (sent : Unit events bus args) : (bus, args) ∈ requests := by
    simpa [Infer.Unit, events] using sent
  have scope : Typing.BlockScope before p := by
    refine ⟨?_, ?_, ?_⟩
    · simp [p, m, x, PublicBlock.constants, Core.Families.Block.entries, Core.Families.Block.formers,
        Core.Families.Block.constructors, Core.Families.Block.recursors,
        ne (show (3 : F) ≠ 4 by decide), ne (show (3 : F) ≠ 5 by decide), ne (show (4 : F) ≠ 5 by decide)]
    · intro e mem u t q typed
      have apart : ∀ i ∈ [(3 : F), 4, 5], d.slot i ≠ d.slot 1 ∧ d.slot i ≠ d.slot 2 := by
        intro i among
        simp only [List.mem_cons, List.not_mem_nil, or_false] at among
        rcases among with rfl | rfl | rfl <;> exact ⟨ne (by decide), ne (by decide)⟩
      have index : ∃ i ∈ [(3 : F), 4, 5], e.index = d.slot i := by
        simp [p, m, x, PublicBlock.constants, Core.Families.Block.entries, Core.Families.Block.formers,
          Core.Families.Block.constructors, Core.Families.Block.recursors] at mem
        rcases mem with rfl | rfl | rfl <;> simp
      obtain ⟨i, among, slot⟩ := index
      obtain ⟨_, ⟨bad, _⟩ | ⟨bad, _⟩⟩ := typed
      · exact (apart i among).1 (slot.symm.trans bad)
      · exact (apart i among).2 (slot.symm.trans bad)
    · intro e mem
      simp [p, m, x, Core.Families.Block.formers, Core.Families.Block.constructors] at mem
      rcases mem with rfl | rfl <;> exact ⟨rfl, rfl, Nat.le_refl 0⟩
  have foundInd := View.find_sourceRecord (src := src) (List.mem_cons_self ..)
  have foundCtor := View.find_sourceRecord (src := src) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have ownSource : walkTable roles src p w (name d 2) = (⟨name d 2, [], .const (name d 1) []⟩, 0) :=
    table_of_source foundCtor
  have ownBlock : walkTable roles src p w (name d 4) = (⟨name d 4, [], .const (name d 3) []⟩, 0) :=
    table_of_block (t := 0) (j := 0) (m := m) (x := x) scope rfl rfl
  have container : ConLeche.nestContainer (certificateBlock roles src p w).ctx (name d 1) =
      some (0, [(⟨name d 2, [], .const (name d 1) []⟩, 0)]) := by
    rw [RootWalk.nestContainer_of_kept (ctx := (certificateBlock roles src p w).ctx) (C := name d 1) foundInd]
    have entry : RootWalk.entryOf src.environment.find? (name d 1) (name d 2) =
        some (⟨name d 2, [], .const (name d 1) []⟩, 0, 0) := by
      rw [RootWalk.entryOf, show src.environment.find? (name d 2) = _ from foundCtor, Option.bind_some]
      exact (RootWalk.nestCtorEntry_ctor _ _ _ _ _).trans (ite_eq_left rfl)
    have kept : RootWalk.keptFrom (certificateBlock roles src p w).ctx.find? (name d 1) [name d 2] 0 =
        [(⟨name d 2, [], .const (name d 1) []⟩, 0, 0)] := by
      change [name d 2].filterMap (RootWalk.entryOf src.environment.find? (name d 1)) = _
      rw [List.filterMap_cons, entry]
      rfl
    change some (((RootWalk.keptFrom _ _ [name d 2] 0).head?.map _).getD _, List.map _
      (RootWalk.keptFrom _ _ [name d 2] 0)) = _
    rw [kept]
    rfl
  refine ⟨events, before, [g0], src, p, ?_, ?_, ?_, ?_, scope, ?_, ?_, ?_, ?_, _, container⟩
  · intro bus among
    have listed : ∀ bus ∈ [222, 226, 227, 241, 242, 245, 286], bus ∈ requests.map Prod.fst := by decide
    obtain ⟨⟨_, message⟩, mem, rfl⟩ := List.mem_map.mp (listed bus among)
    exact ⟨message, List.mem_map.mpr ⟨_, mem, rfl⟩⟩
  · simp [Infer.Unit, events, requests]
  · simp [Infer.Unit, events, requests]
  · constructor
    · intro q nu np l nm nr na ns nc nmin nrt nt rp sort' isProp rec sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨-, rfl, rfl, rfl, -⟩ := eqs
      exact ⟨rfl, rfl, rfl⟩
    · intro i slot ni nc ty typer sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := eqs
      exact ⟨m, rfl, rfl, rfl, rfl, sort.symm⟩
    · intro i j slot nf ty typer sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := eqs
      exact ⟨m, x, rfl, rfl, rfl, rfl, former.symm⟩
    · intro i id ni tgt nr ty cls gty sent
      have eqs := member sent
      simp [requests] at eqs
  · intro lvl i u ty np ni all cs sent g m' entry _ _ _ _
    obtain ⟨⟨_, _, mem, mem', _⟩, _⟩ := entry
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp mem'
    exact List.mem_map_of_mem (List.mem_cons_self ..)
  · intro lvl i u ty np nf parent sent g m' c j entry _ _
    obtain ⟨⟨_, _, mem, mem', at_, _, _, _, _, fields⟩, _⟩ := entry
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp mem'
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ mk = c := by simpa [m0, List.getElem?_singleton] using at_
    rw [fields]
    exact List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  · intro i u ty np nf sent g m' c j entry
    obtain ⟨⟨_, _, mem, mem', at_, _, _, _, _, fields⟩, _⟩ := entry
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp mem'
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ mk = c := by simpa [m0, List.getElem?_singleton] using at_
    rw [fields]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · constructor
    · intro i u ty np ni all cs sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      simp only [Substitution.readTerm, same, sort]
      refine ⟨_, _, foundInd, rfl, List.nodup_nil, rfl, Nat.le_refl 0, ?_⟩
      rw [Walk.readNames, Replace.readNames, same, allRead]
      rfl
    · intro i u ty np nf sent
      have eqs := member sent
      simp [requests] at eqs
      simp only [Substitution.readTerm, same]
      rcases eqs with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · change (walkTable roles src p w (name d 2)).1.name = _ ∧ (walkTable roles src p w (name d 2)).2 = _ ∧
          (walkTable roles src p w (name d 2)).1.levelParams.length = _ ∧
          (walkTable roles src p w (name d 2)).1.levelParams.Nodup ∧
          (walkTable roles src p w (name d 2)).1.type =
            encode (walkTable roles src p w (name d 2)).1.levelParams _ ∧ _
        rw [ownSource, family]
        exact ⟨rfl, rfl, rfl, List.nodup_nil, rfl, Nat.le_refl 0⟩
      · change (walkTable roles src p w (name d 4)).1.name = _ ∧ (walkTable roles src p w (name d 4)).2 = _ ∧
          (walkTable roles src p w (name d 4)).1.levelParams.length = _ ∧
          (walkTable roles src p w (name d 4)).1.levelParams.Nodup ∧
          (walkTable roles src p w (name d 4)).1.type =
            encode (walkTable roles src p w (name d 4)).1.levelParams _ ∧ _
        rw [ownBlock, former]
        exact ⟨rfl, rfl, rfl, List.nodup_nil, rfl, Nat.le_refl 0⟩
    · intro i np cs sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl⟩ := eqs
      rw [container, Walk.readCtors, Walk.readNames, Replace.readNames, same, ctorsRead]
      change _ = some (_, [walkTable roles src p w (name d 2)])
      rw [ownSource]
      rfl

theorem premises_satisfiable (d : Decoders) (slots : Function.Injective d.slot) (roles : Roles)
    (w : RelaxedWitness) :
    ∃ (events : List Event) (traces : List (Option Trace)) (before : Context)
      (groups : List SourceGroup) (src : Sources before groups) (p : PublicBlock),
      Premises events (Arrays.withLevels d traces) traces roles src p w := by
  obtain ⟨events, before, groups, src, p, facts⟩ :=
    premises_at (Arrays.withLevels d stores) slots rfl rfl roles w
  exact ⟨events, stores, before, groups, src, p, facts⟩

end VLean.K.Nested.Formation.WalkView
