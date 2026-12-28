import Proof.K.Nested.Apart.Premises

/-! The lookup premises of the apartness rules can hold together, with a unit
request on each of the seven buses which `Reads` interprets directly. The
expression store holds one sort, and all arrays are empty. The inference
premises are used at no request here. -/

set_option autoImplicit false
namespace VLean.K.Nested.Apart
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Infer (Bundle readE readA)

private def sortRow : Array F := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]

private def sortTraces : List (Option Trace) := List.replicate 46 none ++ [some #[sortRow]]

private theorem read_sort (names : Names) (d : Decoders) :
    ∃ u, Shift.readTerm names (Arrays.withLevels d sortTraces) sortTraces 0 = .sort u := by
  have found : HasRow sortTraces 0 sortRow :=
    ⟨0, #[sortRow], 0, _, ⟨rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  have row : rowAt sortTraces 0 = some sortRow := by
    have ex : ∃ a, HasRow sortTraces 0 a := ⟨_, found⟩
    rw [rowAt, dite_eq_left ex]
    obtain ⟨arity, trace, j, fields, read, eq⟩ := Classical.choose_spec ex
    rw [eq]
    have only : arity = 0 ∧ trace = #[sortRow] := by
      have h := read.traceAt
      fin_cases arity
      · exact ⟨rfl, (Option.some.inj (Option.some.inj h)).symm⟩
      all_goals exact absurd h (by simp [sortTraces, Stores.Store.air])
    obtain ⟨rfl, rfl⟩ := only
    have zero : j = 0 := by
      have h := read.inBounds
      simp only [List.size_toArray, List.length_cons, List.length_nil] at h
      omega
    subst zero
    rfl
  refine ⟨level names (Levels.read sortTraces 0), ?_⟩
  rw [Shift.readTerm, readExpr, row]
  rfl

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

theorem reads_satisfiable (d : Decoders) :
    ∃ (events : List Event) (traces : List (Option Trace)) (B : Bundle) (H : Header),
      ((223, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1 : F)) ∈ events ∧
      ((232, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1 : F)) ∈ events ∧
      ((246, [0, 0, 2, 0, 1]), (1 : F)) ∈ events ∧ ((261, [0, 0, 2, 0, 1]), (1 : F)) ∈ events ∧
      ((262, [0, 1]), (1 : F)) ∈ events ∧ ((266, [0, 0]), (1 : F)) ∈ events ∧
      ((314, [0, 0, 0, 0]), (1 : F)) ∈ events ∧ Reads events d traces 0 0 B H := by
  let B : Bundle :=
    { source := Core.Admission.empty.1, stage := (familyEnvironment, familyDeclarations),
      params := [], view := default, large := false }
  let H : Header := ⟨{ (default : ConLeche.BlockShape) with members := [], large := false }, [], [],
    [{ (default : ConLeche.TargetMajor) with lvls := [], ds := [], pfvs := [] }]⟩
  let events : List Event := [((223, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), 1),
    ((232, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), 1), ((246, [0, 0, 2, 0, 1]), 1),
    ((261, [0, 0, 2, 0, 1]), 1), ((262, [0, 1]), 1), ((266, [0, 0]), 1), ((314, [0, 0, 0, 0]), 1)]
  have exprs (id : F) : readA B d sortTraces id = [] := by
    simp [readA, Shift.readTerms, Arrays.readArray, read_nil]
  have levels (id : F) : Arrays.readLevels sortTraces id = [] := by
    simp [Arrays.readLevels, read_nil]
  have entries (id : F) :
      Replace.readNames B.names (Arrays.withLevels d sortTraces) sortTraces id = [] := by
    simp [Replace.readNames, Arrays.readArray, read_nil]
  obtain ⟨u, sort⟩ := read_sort B.names d
  have sort : readE B d sortTraces 0 = .sort u := sort
  refine ⟨events, sortTraces, B, H, by simp [events], by simp [events], by simp [events],
    by simp [events], by simp [events], by simp [events], by simp [events], ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have none {bus : Nat} {args : List F} (sent : ((bus, args), (1 : F)) ∈ events)
        (other : bus < 223) : False := by
      simp [events] at sent
      omega
    constructor
    case natBound => exact fun sent _ => (none sent (by decide)).elim
    case viewAny => exact fun sent _ => absurd sent (by simp [Infer.Unit, events])
    all_goals
      intros
      rename_i sent
      simp [Infer.Unit, events] at sent
  · intros
    exact ⟨exprs _, exprs _, entries _, by simp [levels, H, ConLeche.BlockShape.lps]⟩
  · simp [H]
  · intro i _ _ _ _ _ _ _ _ sent
    have zero : i = 0 := by simp [Infer.Unit, events] at sent; exact sent.1
    subst zero
    exact ⟨_, rfl, by simp [levels], exprs _, rfl⟩
  · intros
    exact ⟨0, .sort .zero, 0, trivial, rfl⟩
  · intro e sent
    have zero : e = 0 := by simpa [Infer.Unit, events] using sent
    rw [zero, sort]
    rfl
  · intro e sent
    have zero : e = 0 := by simpa [Infer.Unit, events] using sent
    rw [zero, sort]
    rfl
  · intro x y sent
    have zero : x = 0 ∧ y = 0 := by simpa [Infer.Unit, events] using sent
    rw [zero.1, zero.2]
    exact .refl _
  · intro a b sent
    have zero : a = 0 ∧ b = 0 := by simpa [Infer.Unit, events] using sent
    rw [zero.1, zero.2, sort]
    simp [ParamPairLit, ConLeche.Expr.bvarB_eq, ConLeche.Expr.fvarB_eq, ConLeche.Expr.bvarBound,
      ConLeche.Expr.fvarRange]

end VLean.K.Nested.Apart
