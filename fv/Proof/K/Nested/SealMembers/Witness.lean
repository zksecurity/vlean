import Proof.K.Nested.SealMembers

/-! The lookup premises of the member and constructor checks can hold
together, with a unit request on every bus that they interpret.

The block is `T : Type` with one constructor `mk : Prop → T` and the recursor
`∀ (m : T → Sort u) (h : ∀ x, m (mk x)) (t : T), m t`. The expression store
holds these terms and the opened field, and the array store holds the member
array and the array of opened fields. The field request is not empty: it asks
for the sort of `Prop`. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (level)
open Shift (readTerm readTerms)
open Typing (levelNames Request)

/-- An expression row of arity class 0: its sequence number, its kind and two
payload columns. -/
private def row (seq kind x y : F) : Array F := #[1, seq, 0, 0, 0, 0, 0, 0, 0, kind, x, y, 0]

/-- The stored terms. Row `j` has the identifier `4 * j`. The levels 0, 1 and
2 are `0`, `1` and the recursor's parameter. -/
private def terms : Trace := #[
  row 0 3 10 0,    -- T
  row 1 2 1 0,     -- Type
  row 2 2 0 0,     -- Prop
  row 3 2 2 0,     -- Sort u
  row 4 3 11 0,    -- mk
  row 5 6 8 0,     -- Prop → T
  row 6 6 0 12,    -- T → Sort u
  row 7 0 0 0,     -- the last binder
  row 8 0 1 0,     -- the binder before it
  row 9 4 16 28,   -- mk x
  row 10 4 32 36,  -- m (mk x)
  row 11 6 8 40,   -- ∀ x, m (mk x)
  row 12 0 2 0,    -- the third last binder
  row 13 4 48 28,  -- m t
  row 14 6 0 52,   -- ∀ t, m t
  row 15 6 44 56,  -- (∀ x, m (mk x)) → ∀ t, m t
  row 16 6 24 60,  -- the recursor type
  row 17 1 0 8]    -- the opened field of mk

/-- Array 10 is `[T]` and array 12 holds the opened field. -/
private def arrays : Trace :=
  #[#[1, 10, 0, 0, 0, 0, 0, 1, 5, 0, 1, 0, 0], #[1, 12, 0, 0, 0, 0, 0, 1, 5, 68, 1, 0, 1]]

private def store : List (Option Trace) :=
  List.replicate 9 none ++ some arrays :: List.replicate 36 none ++ [some terms]

private theorem rowAt_store (j : Fin 18) :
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
  have same : ∀ i k : Fin 18, ofNat i.val * 4 =
      Stores.Store.index (.expr 0) (cell (frameAt terms #[] k.val).cur 1) → i = k := by decide
  have := same j ⟨j', read.inBounds⟩ read.indexEq
  rw [this]

private theorem array_row {id : F} {a : Array F} :
    Arrays.Kind.expr.HasRow store id a ↔
      (id = 10 ∧ a = arrays[0]!) ∨ (id = 12 ∧ a = arrays[1]!) := by
  constructor
  · rintro ⟨trace, j, fields, found, rfl⟩
    have same : trace = arrays := (Option.some.inj (Option.some.inj found.traceAt)).symm
    subst same
    have inside : j < 2 := found.inBounds
    have index := found.indexEq
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact .inl ⟨index, rfl⟩
    · exact .inr ⟨index, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨arrays, 0, _, ⟨rfl, by decide, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨arrays, 1, _, ⟨rfl, by decide, rfl, rfl, rfl⟩, rfl⟩

private theorem array_at {id : F} {a : Array F} (row : Arrays.Kind.expr.HasRow store id a) :
    Arrays.Kind.expr.rowAt store id = a := by
  have ex : ∃ a, Arrays.Kind.expr.HasRow store id a := ⟨a, row⟩
  rw [Arrays.Kind.rowAt, dite_eq_left ex]
  have chosen := array_row.mp (Classical.choose_spec ex)
  have given := array_row.mp row
  rcases chosen with ⟨x, u⟩ | ⟨x, u⟩ <;> rcases given with ⟨y, v⟩ | ⟨y, v⟩
  · exact u.trans v.symm
  · exact ((by decide : (10 : F) ≠ 12) (x.symm.trans y)).elim
  · exact ((by decide : (12 : F) ≠ 10) (x.symm.trans y)).elim
  · exact u.trans v.symm

private theorem array_empty {id : F} (ten : id ≠ 10) (twelve : id ≠ 12) :
    Arrays.Kind.expr.read store id = [] := by
  have none : ¬ ∃ a, Arrays.Kind.expr.HasRow store id a := by
    rintro ⟨a, row⟩
    rcases array_row.mp row with ⟨same, _⟩ | ⟨same, _⟩
    · exact ten same
    · exact twelve same
  rw [Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right none]
  simp [cell]

private theorem read_members : Arrays.Kind.expr.read store 10 = [0] := by
  rw [Arrays.Kind.read, array_at (array_row.mpr (.inl ⟨rfl, rfl⟩))]
  change Arrays.Kind.expr.read store 5 ++ [0] = _
  rw [array_empty (by decide) (by decide), List.nil_append]

private theorem read_fields : Arrays.Kind.expr.read store 12 = [68] := by
  rw [Arrays.Kind.read, array_at (array_row.mpr (.inr ⟨rfl, rfl⟩))]
  change Arrays.Kind.expr.read store 5 ++ [68] = _
  rw [array_empty (by decide) (by decide), List.nil_append]

private def levels (id : F) : Level := if id = 1 then .succ .zero else if id = 2 then .param 0 else .zero

private def decoders (d : Decoders) : Decoders :=
  { d with readLevel := levels, readLevels := fun _ => [], slot := fun id => id.val }

private theorem read_store (d : Decoders) (j : Fin 18) :
    readExpr (decoders d) store (ofNat j.val * 4) =
      construct (decoders d) (fun child => if child.val < (ofNat j.val * 4 : F).val then
        readExpr (decoders d) store child else .bvar 0) (ofNat j.val * 4) (frameAt terms #[] j.val).cur := by
  rw [readExpr, rowAt_store]

private def ctorType : VLean.Expr := .pi (.sort .zero) (.const 10 [])
private def motive : VLean.Expr := .pi (.const 10 []) (.sort (.param 0))
private def minor : VLean.Expr := .pi (.sort .zero) (.app (.bvar 1) (.app (.const 11 []) (.bvar 0)))
private def recType : VLean.Expr := .pi motive (.pi minor (.pi (.const 10 []) (.app (.bvar 2) (.bvar 0))))
private def recRule : VLean.Expr := .lam motive (.lam minor (.lam (.sort .zero) (.app (.bvar 1) (.bvar 0))))

private theorem read_all (d : Decoders) :
    readExpr (decoders d) store 0 = .const 10 [] ∧
    readExpr (decoders d) store 4 = .sort (.succ .zero) ∧ readExpr (decoders d) store 20 = ctorType ∧
    readExpr (decoders d) store 64 = recType ∧
    readExpr (decoders d) store 68 = .fvar 0 (.sort .zero) := by
  have r0 : readExpr (decoders d) store 0 = .const 10 [] := read_store d 0
  have r1 : readExpr (decoders d) store 4 = .sort (.succ .zero) := read_store d 1
  have r2 : readExpr (decoders d) store 8 = .sort .zero := read_store d 2
  have r3 : readExpr (decoders d) store 12 = .sort (.param 0) := read_store d 3
  have r4 : readExpr (decoders d) store 16 = .const 11 [] := read_store d 4
  have r5 : readExpr (decoders d) store 20 = ctorType := by
    refine (read_store d 5).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 8) (readExpr (decoders d) store 0) = _
    rw [r2, r0]; rfl
  have r6 : readExpr (decoders d) store 24 = motive := by
    refine (read_store d 6).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 0) (readExpr (decoders d) store 12) = _
    rw [r0, r3]; rfl
  have r7 : readExpr (decoders d) store 28 = .bvar 0 := read_store d 7
  have r8 : readExpr (decoders d) store 32 = .bvar 1 := read_store d 8
  have r9 : readExpr (decoders d) store 36 = .app (.const 11 []) (.bvar 0) := by
    refine (read_store d 9).trans ?_
    change VLean.Expr.app (readExpr (decoders d) store 16) (readExpr (decoders d) store 28) = _
    rw [r4, r7]
  have r10 : readExpr (decoders d) store 40 = .app (.bvar 1) (.app (.const 11 []) (.bvar 0)) := by
    refine (read_store d 10).trans ?_
    change VLean.Expr.app (readExpr (decoders d) store 32) (readExpr (decoders d) store 36) = _
    rw [r8, r9]
  have r11 : readExpr (decoders d) store 44 = minor := by
    refine (read_store d 11).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 8) (readExpr (decoders d) store 40) = _
    rw [r2, r10]; rfl
  have r12 : readExpr (decoders d) store 48 = .bvar 2 := read_store d 12
  have r13 : readExpr (decoders d) store 52 = .app (.bvar 2) (.bvar 0) := by
    refine (read_store d 13).trans ?_
    change VLean.Expr.app (readExpr (decoders d) store 48) (readExpr (decoders d) store 28) = _
    rw [r12, r7]
  have r14 : readExpr (decoders d) store 56 = .pi (.const 10 []) (.app (.bvar 2) (.bvar 0)) := by
    refine (read_store d 14).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 0) (readExpr (decoders d) store 52) = _
    rw [r0, r13]
  have r15 : readExpr (decoders d) store 60 =
      .pi minor (.pi (.const 10 []) (.app (.bvar 2) (.bvar 0))) := by
    refine (read_store d 15).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 44) (readExpr (decoders d) store 56) = _
    rw [r11, r14]
  refine ⟨r0, r1, r5, ?_, ?_⟩
  · refine (read_store d 16).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 24) (readExpr (decoders d) store 60) = _
    rw [r6, r15]; rfl
  · refine (read_store d 17).trans ?_
    change VLean.Expr.fvar 0 (readExpr (decoders d) store 8) = _
    rw [r2]

private def block : PublicBlock :=
  ⟨⟨0, 0, [⟨⟨10, .anonymous, .sort (.succ .zero)⟩, 0,
    [{ index := 11, name := .anonymous, type := ctorType, numFields := 1, rhs := recRule }],
    ⟨12, .anonymous, recType⟩, false⟩], false, true⟩, []⟩

private def witness : RelaxedWitness :=
  { sort := .succ .zero, params := [], holes := [], read := default, classes := []
    gen := ⟨0, [], [], [], [], [], .zero, []⟩, tables := [], data := []
    gtys := [encode (recursorFormals block.original) recType], gens := [] }

/-- The sort of the field is at most the sort of the block. -/
private theorem reflexive : ConLeche.Level.leq (.succ .zero) (.succ .zero) = some true := by
  simp [ConLeche.Level.leq, ConLeche.Level.defaultFuel, ConLeche.Level.simplify, ConLeche.Level.leqCore,
    ConLeche.Level.rest]

private theorem not_prop : (0 : F) = Occur.bit (shape block (.succ .zero)).isProp := by
  have h : ConLeche.Level.isEquiv (.succ .zero) .zero = some false := by
    simp [ConLeche.Level.isEquiv, ConLeche.Level.leq, ConLeche.Level.defaultFuel, ConLeche.Level.simplify,
      ConLeche.Level.leqCore, ConLeche.Level.rest]
  simp only [shape, h]
  rfl

/-- The premises hold together at one certificate key, with a request on each
of the entry buses, the bus of the field sorts and the three closing buses.
The field premise holds at every bundle, and its request has one field. -/
theorem premises_satisfiable (d₀ : Decoders) :
    ∃ (events : List Event) (d : Decoders) (traces : List (Option Trace)) (p : PublicBlock)
      (w : RelaxedWitness),
      View.BlockTables events d traces 10 3 p w ∧ EntryReads events d traces 10 3 p w ∧
      (∀ source S, FieldReads events d traces 10 3 source p.original.large S) ∧ Closed events 10 3 ∧
      (∀ bus ∈ [222, 223, 226, 227, 228, 293, 406, 414, 415], ∃ message, Request events bus message) ∧
      (∃ s fvs idx, Request events 293 [10, 3, 1, 0, 1, s, 0, fvs, idx, 0] ∧
        readTerms (levelNames p.original.large) d traces fvs = [.fvar 0 (.sort .zero)]) ∧
      p.original.members.length = 1 := by
  obtain ⟨r0, r1, r5, r16, r17⟩ := read_all d₀
  have fvs : readTerms (levelNames block.original.large) (decoders d₀) store 12 = [.fvar 0 (.sort .zero)] := by
    rw [readTerms, Arrays.readArray, read_fields, List.map_singleton, r17]
    rfl
  refine ⟨[((222, [10,3,0,0,0,1,1,1,0,2,1,1,1,0,2,1,0,0]), 1),
    ((223, [10,3,0,0,0,0,0,0,0,0,0,0,0,0]), 1), ((226, [10,3,0,10,0,1,4,4]), 1),
    ((227, [10,3,0,0,11,1,20,20]), 1), ((228, [10,3,0,12,0,0,1,64,0,64]), 1),
    ((293, [10,3,1,0,1,1,0,12,0,0]), 1), ((406, [10,3,0,0,0]), 1), ((414, [10,3,1]), 1),
    ((415, [10,3,1,0]), 1)], decoders d₀, store, block, witness, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · constructor
    · intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      simp at sent
      obtain ⟨-, rfl, rfl, rfl, -⟩ := sent
      exact ⟨rfl, rfl, rfl⟩
    · intro i slot ni nc ty typer sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, rfl, rfl, rfl, rfl, r1.symm⟩
    · intro i j id nf ty typer sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, _, rfl, rfl, rfl, rfl, r5.symm⟩
    · intro i id ni tgt nr ty cls gty sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, rfl, rfl, rfl, by rw [r16]; rfl⟩
  · constructor
    · intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      simp [Request] at sent
      obtain ⟨-, -, -, -, rfl, -, -, -, -, -, -, -, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨rfl, rfl, rfl, not_prop, rfl⟩
    · intro ps holes tHoles phs chs idLv shLv recLv elim names recs apps sent
      simp [Request] at sent
      obtain ⟨rfl, -, -, -, -, rfl, rfl, -⟩ := sent
      refine ⟨?_, rfl, rfl⟩
      rw [readTerms, Arrays.readArray, array_empty (by decide) (by decide)]
      rfl
    · rw [Occur.readSlots, Arrays.readArray, read_members, List.map_singleton, r0]
      rfl
    · intro t slot ni nc ty tyR sent
      simp [Request] at sent
      obtain ⟨-, -, -, -, rfl, rfl⟩ := sent
      rw [r1]
      rfl
    · intro t j slot nf ty tyR sent
      simp [Request] at sent
      obtain ⟨-, -, -, -, rfl, rfl⟩ := sent
      rw [r5]
      rfl
    · intro t slot ni tgt nr ty cls gty m sent hit
      simp [Request] at sent
      obtain ⟨rfl, -, -, -, -, rfl, -⟩ := sent
      cases Option.some.inj hit
      exact r16.symm
  · intro source S isProp elim s np fvs' idx sent
    simp [Request] at sent
    obtain ⟨prop, -, rfl, rfl, rfl, rfl⟩ := sent
    have plain : isProp = false := by
      cases isProp with
      | false => rfl
      | true => exact absurd prop (by decide)
    subst plain
    rw [fvs]
    intro i fv hit
    rcases i with _ | i
    · cases Option.some.inj hit
      exact ⟨.succ .zero, .sort _ _, fun _ => reflexive, by simp⟩
    · simp at hit
  · exact ⟨⟨1, 0, ⟨0, 0, 0, 1, 1, 0, 2, 1, 1, 1, 0, 2, 1, 0, by simp [Request]⟩, by simp [Request]⟩,
      ⟨1, 0, ⟨0, 0, 0, 1, 1, 0, 2, 1, 1, 1, 0, 2, 1, 0, by simp [Request]⟩, by simp [Request],
        by simp [Request]⟩⟩
  · intro bus mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_, by simp [Request]; rfl⟩
  · exact ⟨1, 12, 0, by simp [Request], fvs⟩

end VLean.K.Nested.SealMembers
