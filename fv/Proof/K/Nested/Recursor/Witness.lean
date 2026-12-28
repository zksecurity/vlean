import Proof.K.Nested.Recursor

/-! The lookup premises of the recursor rules can hold together, with a unit
request on every bus that they interpret.

The block is one proposition `T` with one constructor `mk : T` and the
recursor `∀ (m : T → Prop) (h : m mk) (t : T), m t`, with the rule
`fun m h => h`. The expression store holds these terms, and the generator
input is the one with this layout, so the generated type and rule are computed
by `classGenRecTy` and `classGenRule`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Shift (readTerm readTerms)
open Typing (levelNames Request)

/-- An expression row of arity class 0: its sequence number, its kind and two
payload columns. -/
private def row (seq kind x y : F) : Array F := #[1, seq, 0, 0, 0, 0, 0, 0, 0, kind, x, y, 0]

/-- The stored terms. Row `j` has the identifier `4 * j`. -/
private def terms : Trace := #[
  row 0 3 10 0,    -- T
  row 1 2 0 0,     -- Prop
  row 2 6 0 4,     -- T → Prop
  row 3 3 11 0,    -- mk
  row 4 0 0 0,     -- the last binder
  row 5 4 16 12,   -- m mk
  row 6 0 2 0,     -- the third last binder
  row 7 4 24 16,   -- m t
  row 8 6 0 28,    -- ∀ t, m t
  row 9 6 20 32,   -- m mk → ∀ t, m t
  row 10 6 8 36,   -- the recursor type
  row 11 5 20 16,  -- fun h => h
  row 12 5 8 44]   -- the rule

private def store : List (Option Trace) := List.replicate 46 none ++ [some terms]

private theorem rowAt_store (j : Fin 13) :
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
  have same : ∀ i k : Fin 13, ofNat i.val * 4 =
      Stores.Store.index (.expr 0) (cell (frameAt terms #[] k.val).cur 1) → i = k := by decide
  have := same j ⟨j', read.inBounds⟩ read.indexEq
  rw [this]

private theorem read_nil (k : Arrays.Kind) (id : F) : k.read store id = [] := by
  have noRow : ¬ ∃ a, k.HasRow store id a := by
    rintro ⟨a, trace, j, fields, row, _⟩
    have h := row.traceAt
    cases k <;> simp [store, Arrays.Kind.store, Stores.Store.air] at h
  rw [Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right noRow]
  simp [show cell (#[] : Array F) 7 ≠ 1 by decide]

private def decoders (d : Decoders) : Decoders :=
  { d with readLevel := fun _ => .zero, readLevels := fun _ => [], slot := fun id => id.val }

private theorem read_store (d : Decoders) (j : Fin 13) :
    readExpr (decoders d) store (ofNat j.val * 4) =
      construct (decoders d) (fun child => if child.val < (ofNat j.val * 4 : F).val then
        readExpr (decoders d) store child else .bvar 0) (ofNat j.val * 4) (frameAt terms #[] j.val).cur := by
  rw [readExpr, rowAt_store]

private def motive : VLean.Expr := .pi (.const 10 []) (.sort .zero)
private def minor : VLean.Expr := .app (.bvar 0) (.const 11 [])
private def recType : VLean.Expr := .pi motive (.pi minor (.pi (.const 10 []) (.app (.bvar 2) (.bvar 0))))
private def recRule : VLean.Expr := .lam motive (.lam minor (.bvar 0))

private theorem read_all (d : Decoders) :
    readExpr (decoders d) store 0 = .const 10 [] ∧ readExpr (decoders d) store 4 = .sort .zero ∧
    readExpr (decoders d) store 40 = recType ∧ readExpr (decoders d) store 48 = recRule := by
  have r0 : readExpr (decoders d) store 0 = .const 10 [] := read_store d 0
  have r1 : readExpr (decoders d) store 4 = .sort .zero := read_store d 1
  have r2 : readExpr (decoders d) store 8 = motive := by
    refine (read_store d 2).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 0) (readExpr (decoders d) store 4) = _
    rw [r0, r1]; rfl
  have r3 : readExpr (decoders d) store 12 = .const 11 [] := read_store d 3
  have r4 : readExpr (decoders d) store 16 = .bvar 0 := read_store d 4
  have r5 : readExpr (decoders d) store 20 = minor := by
    refine (read_store d 5).trans ?_
    change VLean.Expr.app (readExpr (decoders d) store 16) (readExpr (decoders d) store 12) = _
    rw [r4, r3]; rfl
  have r6 : readExpr (decoders d) store 24 = .bvar 2 := read_store d 6
  have r7 : readExpr (decoders d) store 28 = .app (.bvar 2) (.bvar 0) := by
    refine (read_store d 7).trans ?_
    change VLean.Expr.app (readExpr (decoders d) store 24) (readExpr (decoders d) store 16) = _
    rw [r6, r4]
  have r8 : readExpr (decoders d) store 32 = .pi (.const 10 []) (.app (.bvar 2) (.bvar 0)) := by
    refine (read_store d 8).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 0) (readExpr (decoders d) store 28) = _
    rw [r0, r7]
  have r9 : readExpr (decoders d) store 36 =
      .pi minor (.pi (.const 10 []) (.app (.bvar 2) (.bvar 0))) := by
    refine (read_store d 9).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 20) (readExpr (decoders d) store 32) = _
    rw [r5, r8]
  have r11 : readExpr (decoders d) store 44 = .lam minor (.bvar 0) := by
    refine (read_store d 11).trans ?_
    change VLean.Expr.lam (readExpr (decoders d) store 20) (readExpr (decoders d) store 16) = _
    rw [r5, r4]
  refine ⟨r0, r1, ?_, ?_⟩
  · refine (read_store d 10).trans ?_
    change VLean.Expr.pi (readExpr (decoders d) store 8) (readExpr (decoders d) store 36) = _
    rw [r2, r9]; rfl
  · refine (read_store d 12).trans ?_
    change VLean.Expr.lam (readExpr (decoders d) store 8) (readExpr (decoders d) store 44) = _
    rw [r2, r11]; rfl

private def block : PublicBlock :=
  ⟨⟨0, 0, [⟨⟨10, .anonymous, .sort .zero⟩, 0,
    [{ index := 11, name := .anonymous, type := .const 10 [], numFields := 0, rhs := recRule }],
    ⟨12, .anonymous, recType⟩, false⟩], false, false⟩, []⟩

private def former : ConLeche.Name := indexNames.constant 10
private def ctor : ConLeche.ConstantVal := ⟨indexNames.constant 11, [], .const former []⟩
private def major : ConLeche.TargetMajor := ⟨former, [], [], 0, 0, [(ctor, 0)], some 0, [], []⟩
private def slots : List ConLeche.ClassSlot := [.motive ⟨former, [], []⟩, .minor 0 ctor.name []]

private def generatorInput : ConLeche.ClassGen :=
  { nP := 0, params := [], cls := [major], formerTys := [.sort .zero], slots
    ctors := [[⟨ctor, 0, [], .const former [], .const former []⟩]], elim := .zero
    pre := [.forallE (.const former []) (.sort .zero),
      .app (.fvar 0 (.sort .zero)) (.const ctor.name [])] }

private def witness : RelaxedWitness :=
  { sort := .zero, params := [], holes := [], read := ⟨slots, [0]⟩, classes := [major]
    gen := generatorInput, tables := [], data := []
    gtys := [encode [] recType], gens := [[encode [] recRule]] }

/-- The premises hold together at one certificate key, with a request on each
of the entry, slot and generator buses. The prefix of the generator input is
the one which con-leche computes. -/
theorem premises_satisfiable (d₀ : Decoders) :
    ∃ (events : List Event) (d : Decoders) (traces : List (Option Trace)) (p : PublicBlock)
      (w : RelaxedWitness),
      View.BlockTables events d traces 2 3 p w ∧ EntryReads events d traces 2 3 p w ∧
      GeneratorReads events d traces 2 3 p w ∧ ConstructorIds events d 2 3 ∧ GeneratorShape p w ∧
      w.gen.prefixBinders = some w.gen.pre ∧
      ∀ bus ∈ [7, 222, 223, 226, 227, 228, 229, 232, 233, 234, 365, 368],
        ∃ message, Request events bus message := by
  obtain ⟨r0, r1, r10, r12⟩ := read_all d₀
  refine ⟨[((7, [11]), 1), ((222, [2,3,0,0,0,0,1,1,0,2,1,1,0,0,2,0,1,0]), 1),
    ((223, [2,3,0,0,0,0,0,0,0,0,0,0,0,0]), 1), ((226, [2,3,0,10,0,1,4,4]), 1),
    ((227, [2,3,0,0,11,0,0,0]), 1), ((228, [2,3,0,12,0,0,1,40,0,40]), 1),
    ((229, [2,3,0,0,11,0,48,48]), 1), ((232, [2,3,0,10,0,0,0,0,1,1,4]), 1),
    ((233, [2,3,0,0,11,0]), 1), ((234, [2,3,0,0,11,0,0,0,1]), 1),
    ((365, [2,3,0,40]), 1), ((368, [2,3,0,0,0,48]), 1)], decoders d₀, store, block, witness,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      exact ⟨_, _, rfl, rfl, rfl, rfl, r0.symm⟩
    · intro i id ni tgt nr ty cls gty sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, rfl, rfl, rfl, by rw [r10]; rfl⟩
  · constructor
    · intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      simp [Request] at sent
      obtain ⟨-, -, -, -, rfl, rfl, -, rfl, rfl, -, -, -, rfl, -, rfl, -⟩ := sent
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, iff_of_true (by decide) rfl⟩
    · intro r id ni tgt nr ty cls gty sent
      simp [Request] at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, _, rfl, r10.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro r j id nf rhs gen sent
      simp [Request] at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, _, _, rfl, rfl, rfl, rfl, r12.symm, rfl, by rw [r12]; rfl⟩
    · intro i ind lvls ds npc ni member nc ty sent
      simp [Request] at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      refine ⟨_, rfl, rfl, ?_, rfl, rfl, rfl⟩
      simp [readTerms, Arrays.readArray, read_nil]
      rfl
    · intro i j id nf sent
      simp [Request] at sent
      obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, _, rfl, rfl, rfl, rfl⟩
    · intro i j id nf tyD tyN s sent
      simp [Request] at sent
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := sent
      exact ⟨_, rfl, rfl⟩
    · intros
      rfl
  · constructor
    · intro i out sent
      simp [Request] at sent
      obtain ⟨rfl, rfl⟩ := sent
      rw [readTerm, r10]
      decide
    · intro i j lvs out x sent at_
      simp [Request] at sent
      obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
      cases Option.some.inj at_
      rw [readTerm, r12]
      change ConLeche.classGenRule _ _ [] _ _ = _
      decide
  · intro r j j' id id' fields fields' xs ys first second _ _ _
    simp [Request] at first second
    exact first.2.2.1.trans second.2.2.1.symm
  · refine ⟨rfl, rfl, rfl, fun i => ?_⟩
    rcases i with _ | i <;> rfl
  · decide
  · intro bus mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_, by simp [Request]; rfl⟩

end VLean.K.Nested.Recursor
