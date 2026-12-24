import Proof.K.Nested.Select.Premises

/-! The lookup premises `Outside`, `Views`, `Rows` and `Generator` of the
selection rules can hold together, with a unit request on each of the
fourteen buses which they interpret directly. The expression store holds one
sort, and all arrays are empty. The class has three constructors: one without
fields, one with an ordinary and one with a recursive field. The inference
premises are used at no request here. -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Infer (Bundle readE readA)
open Apart (Header)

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

private theorem read_sort (names : Names) (d : Decoders) :
    ∃ u, Shift.readTerm names (Arrays.withLevels d sortTraces) sortTraces 0 = .sort u := by
  have ex : ∃ a, HasRow sortTraces 0 a :=
    ⟨_, 0, #[sortRow], 0, _, ⟨rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  have row : rowAt sortTraces 0 = some sortRow := by
    rw [rowAt, dite_eq_left ex, (only (Classical.choose_spec ex)).2]
  refine ⟨level names (Levels.read sortTraces 0), ?_⟩
  rw [Shift.readTerm, readExpr, row]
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

private def familyEnvironment : Core.Environment :=
  { Core.Admission.empty.1 with constType := fun _ _ _ _ => True }

private def familyDeclarations : Core.RecursorRows.Declarations :=
  { Core.Admission.empty.2 with isInd := fun _ => true }

/-- An entry of the witness: a name, no universe parameters, and the raw
term which the store returns for a missing row. -/
private def entry (n : ConLeche.Name) : ConLeche.ConstantVal := ⟨n, [], encode [] (.bvar 0)⟩

private def requests : List (Nat × List F) :=
  [(222, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (223, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (232, [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0]), (233, [0, 0, 0, 0, 0, 0]),
   (234, [0, 0, 0, 0, 0, 0, 0, 0, 0]), (235, [0, 0, 0, 1, 0, 0, 0, 0]),
   (235, [0, 0, 0, 2, 0, 1, 0, 0]), (241, [0, 0, 0, 1, 0, 1, 0, 0, 0, 0]),
   (243, [0, 0, 0, 0, 0, 1, 1]), (244, [0, 0, 1, 3]), (244, [0, 0, 0, 0]),
   (246, [0, 0, 2, 0, 1]), (261, [0, 0, 2, 0, 1]), (262, [0, 1]), (266, [0, 0]),
   (355, [0, 0, 0, 0, 0, 0, 0])]

theorem premises_satisfiable (d : Decoders) (slots : d.slot 0 ≠ d.slot 1) :
    ∃ (events : List Event) (traces : List (Option Trace)) (B : Bundle) (H : Header)
      (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead),
      (∀ bus ∈ [222, 223, 232, 233, 234, 235, 241, 243, 244, 246, 261, 262, 266, 355],
        ∃ message, Infer.Unit events bus message) ∧
      Outside events d traces 0 0 B H ∧ Views events (Arrays.withLevels d traces) traces 0 0 B.view ∧
      Rows events d traces 0 0 B H g rd ∧ Generator H g ∧
      H.formerTys = H.shape.formers.map (·.type) := by
  let n0 := name d 0
  let n1 := name d 1
  have ne : n0 ≠ n1 := by simpa [n0, n1, name, indexNames] using slots
  let caps : ConLeche.IndCaps := default
  let view : ConLeche.Env :=
    { (default : ConLeche.Env) with
      consts := [.defnInfo (entry n0) (encode [] (.bvar 0)) default, .indInfo (entry n1) caps] }
  let B : Bundle :=
    { source := Core.Admission.empty.1, stage := (familyEnvironment, familyDeclarations),
      params := [], view, large := false }
  obtain ⟨u, sort⟩ := read_sort B.names d
  have sort : readE B d sortTraces 0 = .sort u := sort
  let a : ConLeche.Name := .str .anonymous "a"
  let b : ConLeche.Name := .str .anonymous "b"
  let M : ConLeche.TargetMajor :=
    { (default : ConLeche.TargetMajor) with
      ind := n0, lvls := [], ds := [], pfvs := [], nPc := 0,
      ctors := [(entry n0, 0), (entry a, 1), (entry b, 1)] }
  let H : Header := ⟨{ (default : ConLeche.BlockShape) with members := [], large := false, nP := 0 },
    [], [], [M]⟩
  let g : ConLeche.ClassGen :=
    { nP := 0, params := [], cls := [M], formerTys := [], slots := [], elim := .zero
      ctors := [[⟨entry n0, 0, [], .sort u, .sort u⟩, ⟨entry a, 1, [.ordinary], .sort u, .sort u⟩,
        ⟨entry b, 1, [.recursive 0 0], .sort u, .sort u⟩]] }
  let rd : ConLeche.ClassRead := ⟨[.minor 0 n0 []], []⟩
  have exprs (id : F) : readA B d sortTraces id = [] := by
    simp [readA, Shift.readTerms, Arrays.readArray, read_nil]
  have levels (id : F) : readL B sortTraces id = [] := by
    simp [readL, Arrays.readLevels, read_nil]
  have entries (id : F) :
      Replace.readNames B.names (Arrays.withLevels d sortTraces) sortTraces id = [] := by
    simp [Replace.readNames, Arrays.readArray, read_nil]
  have minor : ConLeche.classMinorSlot (m := ConLeche.CheckM) rd 0 n0 = .ok (0, []) := by
    simp [ConLeche.classMinorSlot, rd, List.range_succ]
    rfl
  let events : List Event := requests.map (·, 1)
  have member {bus : Nat} {args : List F} (sent : Infer.Unit events bus args) : (bus, args) ∈ requests := by
    simpa [Infer.Unit, events] using sent
  refine ⟨events, sortTraces, B, H, g, rd, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro bus among
    have listed : ∀ bus ∈ [222, 223, 232, 233, 234, 235, 241, 243, 244, 246, 261, 262, 266, 355],
        bus ∈ requests.map Prod.fst := by decide
    obtain ⟨⟨_, message⟩, mem, rfl⟩ := List.mem_map.mp (listed bus among)
    exact ⟨message, List.mem_map.mpr ⟨_, mem, rfl⟩⟩
  · have none' {bus : Nat} {args : List F} (sent : Infer.Unit events bus args)
        (other : bus ∉ requests.map Prod.fst) : False :=
      other (List.mem_map.mpr ⟨_, member sent, rfl⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      case natBound => exact fun sent _ => (none' sent (by decide)).elim
      case viewAny => exact fun sent _ => (none' sent (by decide)).elim
      all_goals
        intros
        rename_i sent
        exact (none' sent (by decide)).elim
    · intros
      exact ⟨exprs _, exprs _, entries _, by simp [levels, H, ConLeche.BlockShape.lps]⟩
    · simp [H]
    · intro i ind lvls ds nPc nIdx mem nCtors formerTy sent
      have eqs := member sent
      simp only [requests, List.mem_cons, Prod.mk.injEq, List.cons.injEq] at eqs
      simp at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨M, rfl, rfl, levels _, exprs _, rfl, rfl, rfl⟩
    · intros
      exact ⟨0, .sort .zero, 0, trivial, rfl⟩
    · intro e sent
      have zero : e = 0 := by simpa [requests] using member sent
      rw [zero, sort]
      rfl
    · intro e sent
      have zero : e = 0 := by simpa [requests] using member sent
      rw [zero, sort]
      rfl
    · intro x y sent
      have zero : x = 0 ∧ y = 0 := by simpa [requests] using member sent
      rw [zero.1, zero.2]
      exact .refl _
  · have found0 : view.find? n0 = some (.defnInfo (entry n0) (encode [] (.bvar 0)) default) := by
      simp [view, ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal, entry]
    have found1 : view.find? n1 = some (.indInfo (entry n1) caps) := by
      simp [view, ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal, entry, ne]
    have missing : readExpr (Arrays.withLevels d sortTraces) sortTraces 1 = .bvar 0 := read_missing _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro lvl i u ty value sent _
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eqs
      rw [missing]
      exact ⟨_, _, found0, rfl, rfl, Nat.zero_le _⟩
    · intro lvl i u ty np ni all ctors sent _
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      rw [missing]
      exact ⟨_, _, found1, rfl, rfl, Nat.zero_le _⟩
    · intro i sent cv value hint found
      have one : i = 1 := by simpa [requests] using member sent
      subst one
      cases found1.symm.trans found
    · intro i sent cv caps' found
      have zero : i = 0 := by simpa [requests] using member sent
      subst zero
      cases found0.symm.trans found
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q nu np large members nr na ns nc nmin nrt nt rp sort' isProp rec sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨rfl, rfl, rfl⟩
    · intro i j slot nf sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨_, rfl, rfl⟩
    · intro i j slot nf tyD tyN s sent
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
      exact ⟨_, [], rfl, rfl, rfl, sort.symm, minor⟩
    · intro i j f code t tele sent
      have eqs := member sent
      simp [requests] at eqs
      rcases eqs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨_, rfl, fun _ => rfl, fun h => absurd h (by decide)⟩
      · exact ⟨_, rfl, fun h => absurd h (by decide), fun _ => rfl⟩
    · intro i j s fvs sent x ihs found _
      have eqs := member sent
      simp [requests] at eqs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eqs
      obtain rfl := Option.some.inj found
      rw [exprs]
      rfl
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · intro i
      cases i <;> rfl
    · intro i
      cases i with
      | zero => simp [g, a, b, entry, n0, name, indexNames]
      | succ i => exact List.nodup_nil
    · intro i x mem
      cases i with
      | zero =>
        simp only [g, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> rfl
      | succ i => cases mem

end VLean.K.Nested.Select
