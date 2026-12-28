import Proof.K.Nested.Walk.Premises

/-! The lookup premises `Outside` of the walk rules can hold, with a unit
request on each of the ten buses which they interpret. The expression store
holds one sort, and all arrays are empty. The positivity context has one
outside family without constructors, and the row predicate accepts one row.
Of the inference premises, only the head normal forms are requested. -/

set_option autoImplicit false
namespace VLean.K.Nested.Walk
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Infer (Bundle readE readA)
open Select (name readL)

private def sortRow : Array F := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]

private def sortTraces : List (Option Trace) := List.replicate 46 none ++ [some #[sortRow]]

private theorem only {id : F} {a : Array F} (row : HasRow sortTraces id a) : id = 0 ∧ a = sortRow := by
  obtain ⟨arity, trace, j, fields, read, eq⟩ := row
  have single : arity = 0 ∧ trace = #[sortRow] := by
    have h := read.traceAt
    fin_cases arity
    · exact ⟨rfl, (Option.some.inj (Option.some.inj h)).symm⟩
    all_goals exact absurd h (by simp [sortTraces, Stores.Store.air])
  obtain ⟨rfl, rfl⟩ := single
  have zero : j = 0 := by
    have h := read.inBounds
    simp only [List.size_toArray, List.length_cons, List.length_nil] at h
    omega
  subst zero
  exact ⟨read.indexEq, eq⟩

private theorem read_level : Levels.read sortTraces 0 = .zero := by
  have none' : ¬ Levels.Stored sortTraces 0 := by
    rintro ⟨trace, j, fields, row⟩
    have h := row.traceAt
    exact absurd h (by simp [sortTraces, Stores.Store.air])
  rw [Levels.read, Levels.decode, Levels.rowAt, dite_eq_right none']

private theorem read_sort (names : Names) (d : Decoders) :
    Shift.readTerm names (Arrays.withLevels d sortTraces) sortTraces 0 = .sort .zero := by
  have ex : ∃ a, HasRow sortTraces 0 a :=
    ⟨_, 0, #[sortRow], 0, _, ⟨rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  have row : rowAt sortTraces 0 = some sortRow := by
    rw [rowAt, dite_eq_left ex, (only (Classical.choose_spec ex)).2]
  rw [Shift.readTerm, readExpr, row]
  change ConLeche.Expr.sort (level names (Levels.read sortTraces 0)) = _
  rw [read_level]
  rfl

private theorem read_missing (d : Decoders) : readExpr d sortTraces 1 = .bvar 0 := by
  have none' : ¬ ∃ a, HasRow sortTraces 1 a := fun ⟨_, h⟩ => absurd (only h).1 (by decide)
  rw [readExpr, rowAt, dite_eq_right none']

private theorem read_nil (b : Arrays.Kind) (id : F) : b.read sortTraces id = [] := by
  have noRow : ¬ ∃ a, b.HasRow sortTraces id a := by
    rintro ⟨a, trace, j, fields, row, _⟩
    have h := row.traceAt
    cases b <;> simp [sortTraces, Arrays.Kind.store, Stores.Store.air] at h
  rw [Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right noRow]
  simp [show cell (#[] : Array F) 7 ≠ 1 by decide]

/-- An entry of the witness: a name, no universe parameters, and the raw
term which the store returns for a missing row. -/
private def entry (n : ConLeche.Name) : ConLeche.ConstantVal := ⟨n, [], encode [] (.bvar 0)⟩

private def requests : List (Nat × List F) :=
  [(222, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (223, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (226, [0, 0, 0, 0, 0, 0, 0, 0]),
   (241, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (245, [0, 0, 0, 0, 1, 0, 0]),
   (257, [0, 0, 1, 0, 0, 0, 0]), (260, [0, 0, 1, 0, 0, 0]), (286, [0, 0, 0, 0, 0]),
   (291, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (307, [0, 0, 0, 0, 0, 0])]

theorem premises_satisfiable (d : Decoders) :
    ∃ (events : List Event) (traces : List (Option Trace)) (B : Bundle) (ctx : ConLeche.NestCtx)
      (table : ConLeche.Name → ConLeche.ConstantVal × Nat) (P : ConLeche.NestCtorNf → Prop),
      (∀ bus ∈ [222, 223, 226, 241, 245, 257, 260, 286, 291, 307],
        ∃ message, Infer.Unit events bus message) ∧
      (∃ row, ¬ P row) ∧ Outside events d traces 0 0 B ctx table P := by
  let n0 := name d 0
  let caps : ConLeche.IndCaps := default
  let B : Bundle :=
    { source := Core.Admission.empty.1, stage := Core.Admission.empty, params := [],
      view := default, large := false }
  let ctx : ConLeche.NestCtx :=
    { names := [], lps := [], nP := 0, nIdxs := [0], params := [], sort := .zero,
      find? := fun _ => some (.indInfo (entry n0) caps), formers := [] }
  let table : ConLeche.Name → ConLeche.ConstantVal × Nat := fun n => (entry n, 0)
  let P : ConLeche.NestCtorNf → Prop := fun e => e = ⟨n0, [], [], .sort .zero⟩
  have sort : readE B d sortTraces 0 = .sort .zero := read_sort _ _
  have exprs (id : F) : readA B d sortTraces id = [] := by
    simp [readA, Shift.readTerms, Arrays.readArray, read_nil]
  have levels (id : F) : readL B sortTraces id = [] := by
    simp [readL, Arrays.readLevels, read_nil]
  have entries (id : F) : readNames B d sortTraces id = [] := by
    simp [readNames, Replace.readNames, Arrays.readArray, read_nil]
  have missing : Substitution.readTerm d sortTraces 1 = .bvar 0 := read_missing _
  have normal : HeadNormalAt B.stage B.params (.sort .zero) (.sort .zero) :=
    ⟨.refl _, .sort .zero, rfl, .sort _⟩
  have level' : level B.names (Levels.read sortTraces 0) = .zero := by rw [read_level]; rfl
  let events : List Event := requests.map (·, 1)
  have member {bus : Nat} {args : List F} (sent : Infer.Unit events bus args) :
      (bus, args) ∈ requests := by
    simpa [Infer.Unit, events] using sent
  have none' {bus : Nat} {args : List F} (sent : Infer.Unit events bus args)
      (other : bus ∉ requests.map Prod.fst) : False :=
    other (List.mem_map.mpr ⟨_, member sent, rfl⟩)
  refine ⟨events, sortTraces, B, ctx, table, P, ?_, ⟨⟨n0, [], [], .bvar 0⟩, by simp [P]⟩, ?_⟩
  · intro bus among
    have listed : ∀ bus ∈ [222, 223, 226, 241, 245, 257, 260, 286, 291, 307],
        bus ∈ requests.map Prod.fst := by decide
    obtain ⟨⟨_, message⟩, mem, rfl⟩ := List.mem_map.mp (listed bus among)
    exact ⟨message, List.mem_map.mpr ⟨_, mem, rfl⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      case head =>
        intro h e nf sent
        have eqs := member sent
        simp [requests] at eqs
        obtain ⟨_, _, _, rfl, rfl⟩ := eqs
        change HeadNormalAt B.stage B.params (readE B d sortTraces 0) (readE B d sortTraces 0)
        rw [sort]
        exact normal
      case natBound => exact fun sent _ => (none' sent (by decide)).elim
      case viewAny => exact fun sent _ => (none' sent (by decide)).elim
      all_goals
        intros
        rename_i sent
        exact (none' sent (by decide)).elim
    · intros
      rename_i sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨rfl, level'⟩
    · intros
      exact entries _
    · simp [ctx]
    · intros
      rename_i sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      rfl
    · intro i u ty np ni all ctors sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      rw [missing, entries]
      exact ⟨_, _, rfl, rfl, List.nodup_nil, rfl, Nat.zero_le _, rfl⟩
    · intro i u ty np nf sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eqs
      rw [missing]
      exact ⟨rfl, rfl, rfl, List.nodup_nil, rfl, Nat.zero_le _⟩
    · intro h e nf sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl⟩ := eqs
      rw [sort]
      exact .inl normal
    · intro i np cs sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl⟩ := eqs
      rw [readCtors, entries]
      rfl
    · intro pK pH pB hi us ds i nds cur rds rty sent _ cv named
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      simp only [ConLeche.nestCtorNf, exprs, levels, sort, named, List.map_nil]
      rfl
    · intro i us ds ty sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eqs
      simp only [P, exprs, levels, sort]
      rfl

end VLean.K.Nested.Walk
