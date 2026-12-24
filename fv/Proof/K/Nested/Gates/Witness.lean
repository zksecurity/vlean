import Proof.K.Nested.Gates

/-! The hypotheses about the other rule families can hold together, with a
unit request on every bus that they interpret.

The block has the member `A` (slot 1) with the constructor `A → A` and one
auxiliary recursor. Its classes are `A` and the outside container `C`
(slot 30), a proposition without constructors in an earlier group. A second
earlier group has the member of slot 20 with the constructor of slot 21. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.Gates
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck

private def container : SourceMember := ⟨⟨30, .anonymous, .sort .zero⟩, 0, []⟩
private def pair : SourceMember := ⟨⟨20, .anonymous, .sort .zero⟩, 0, [⟨21, .anonymous, .const 20 []⟩]⟩
private def containerGroup : SourceGroup := ⟨0, 0, [container], false⟩
private def pairGroup : SourceGroup := ⟨0, 0, [pair], false⟩

private def prior (E : Environment) : Context :=
  ({ E with constType := fun i _ t _ => i = 30 ∧ t = .sort .zero },
    { RecursorRows.emptyDeclarations with
      indData := fun i _ _ _ _ => i = 30, ctorData := fun i _ _ _ => i = 21 })

private def sources (E : Environment) : Sources (prior E) [containerGroup, pairGroup] where
  entries := [.former containerGroup container]
  distinct := by simp
  valid := by
    intro e mem
    cases List.mem_singleton.mp mem
    exact ⟨⟨0, rfl, rfl⟩, ⟨rfl, rfl, Nat.le_refl _⟩, by simp, by simp [containerGroup], rfl⟩
  complete := by
    intro e mem g m same j x at_
    cases List.mem_singleton.mp mem
    cases same
    simp [container] at at_

private def block : PublicBlock :=
  ⟨⟨0, 0, [⟨⟨1, .anonymous, .sort .zero⟩, 0,
      [{ index := 2, name := .anonymous, type := .pi (.const 1 []) (.const 1 []), numFields := 1, rhs := .bvar 0 }],
      ⟨3, .anonymous, .sort .zero⟩, false⟩], true, false⟩,
    [⟨⟨4, .anonymous, .sort .zero⟩, 0, []⟩]⟩

private def own : ConLeche.TargetMajor := ⟨indexNames.constant 1, [], [], 0, 0, [], some 0, [], []⟩
private def outer : ConLeche.TargetMajor := ⟨indexNames.constant 30, [], [], 0, 0, [], none, [], []⟩

private def witness : RelaxedWitness :=
  { sort := .zero, params := [], holes := [], read := ⟨[], []⟩, classes := [own, outer]
    gen := ⟨0, [], [], [], [], [], .zero, []⟩, tables := [], data := [], gtys := [], gens := [] }

/-- The header columns that the hypotheses read: block 2, first rank 3 and
two classes. -/
private def frame : Frame :=
  ⟨((((Array.replicate 200 0).set! 56 2).set! 80 3).set! 115 2), #[], #[], false, false⟩

private theorem frame_block : cell frame.cur 56 = 2 := by simp [frame, cell]
private theorem frame_first : cell frame.cur 80 = 3 := by simp [frame, cell]
private theorem frame_count : (cell frame.cur 115).val = 2 := by
  have : cell frame.cur 115 = 2 := by simp [frame, cell]
  rw [this]
  rfl

private def requests : List Event :=
  [((406, [2, 3, 0, 0, 1]), 1), ((232, [2, 3, 0, 1, 0, 0, 0, 0, 1, 1, 0]), 1),
    ((232, [2, 3, 1, 30, 0, 0, 0, 0, 0, 0, 0]), 1), ((302, [2, 3, 1]), 1),
    ((238, [2, 3, 0, 20, 0, 1]), 1), ((238, [2, 3, 1, 30, 0, 0]), 1),
    ((84, [20, 0, 0, 1, 0, 1]), 1), ((84, [30, 0, 0, 0, 0, 1]), 1), ((86, [21, 20, 0]), 1),
    ((85, [21, 0, 0, 1]), 1), ((46, [20, 2, 0]), 1)]

private theorem read_nil (k : Arrays.Kind) (id : F) : k.read [] id = [] := by
  have noRow : ¬ ∃ a, k.HasRow [] id a := by
    rintro ⟨a, trace, j, fields, row, _⟩
    have h := row.traceAt
    simp at h
  rw [Arrays.Kind.read, Arrays.Kind.rowAt, dite_eq_right noRow]
  simp [show cell (#[] : Array F) 7 ≠ 1 by decide]

private theorem level_nil (id : F) : Levels.read [] id = .zero := by
  unfold Levels.read
  rw [Levels.decode]
  have none_ : Levels.rowAt [] id = none := by
    unfold Levels.rowAt
    rw [dite_eq_right]
    rintro ⟨trace, j, fields, found⟩
    have h := found.traceAt
    simp at h
  rw [none_]

/-- The seed of the container is a certificate: its frame has no constructor. -/
private theorem seed_certificate (E : Environment) (roles : Roles) :
    SeedCertAt (prior E).1 (formerBundle roles (sources E) block).stage
      (formerBundle roles (sources E) block).formals (formerBundle roles (sources E) block).view
      (RelaxedRows roles (sources E) block witness) (relaxedCtx (sources E) block witness)
      (classSeed (sources E) block witness outer) := by
  have lit : InstLit (relaxedCtx (sources E) block witness) ((relaxedCtx (sources E) block witness).hiAt 0)
      ⟨indexNames.constant 30, [], []⟩ 0 (.sort .zero) :=
    have equal : ConLeche.Level.isEquiv .zero .zero = some true := by decide
    ⟨_, _, .zero, rfl, rfl, rfl, rfl, rfl, rfl, rfl, equal, rfl⟩
  have other : [indexNames.constant 1].contains (indexNames.constant 30) = false := by decide
  refine ⟨0, .sort .zero, 0, [(indexNames.constant 30, .sort .zero)], lit, rfl, ?_, rfl, Nat.zero_le _⟩
  refine .frame (m := 0) (ctors := []) (by simp) ⟨other, by decide⟩ ⟨[], rfl⟩ (by simp) ?_ (by simp) ?_ ?_ ?_
    (Nat.le_refl _) .ctorsNil
  · intro q mem
    cases List.mem_singleton.mp mem
    exact ⟨0, lit⟩
  · rfl
  · rfl
  · intro q mem
    cases List.mem_singleton.mp mem
    exact ⟨_, _, rfl, rfl, rfl, .nil _⟩

/-- `Meanings` holds with a request on each of its buses, a member class, an
outside class with a true seed certificate and a constructor record. -/
theorem meanings_satisfiable (d₀ : Decoders) (E : Environment) (roles : Roles) :
    ∃ (events : List Event) (d : Decoders) (traces : List (Option Trace)) (r : Frame) (before : Context)
      (groups : List SourceGroup) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness)
      (ctors : Nat → List Constant) (arity : Nat → Nat),
      Meanings events d traces r roles src p w ctors arity ∧ p.original.members ≠ [] ∧ p.auxiliary ≠ [] ∧
      ∀ bus ∈ [46, 84, 85, 86, 232, 238, 302, 406], ∃ message, Sent events bus message := by
  refine ⟨requests, { d₀ with slot := fun id => id.val }, [], frame, prior E, _, sources E, block,
    witness,
    fun i => if i = 20 then pair.ctors else [], fun _ => 0,
    ⟨?_, ⟨?_, ?_, ?_⟩, ⟨frame_count.symm, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro s xs b sent
    simp [requests] at sent
    obtain ⟨-, -, rfl⟩ := sent
    simp only [Arrays.readArray, read_nil]
    rfl
  · intro a id np ni nc recursion rank _ sent _
    simp [requests] at sent
    rcases sent with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, pairGroup, by simp, pair, by simp [pairGroup], rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, containerGroup, by simp, container, by simp [containerGroup], rfl, rfl, rfl, rfl⟩
  · intro kid parent j sent
    simp [requests] at sent
    obtain ⟨rfl, rfl, rfl⟩ := sent
    exact ⟨_, rfl, rfl⟩
  · intro a m np nc id n nf rank _ _ sent _
    simp [requests] at sent
    obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
    exact ⟨0, rfl⟩
  · intro i ind lvls ds npc ni code nc ty sent
    rw [frame_block, frame_first] at sent
    simp [requests] at sent
    rcases sent with ⟨rfl, _, _, _, _, _, rfl, _, _⟩ | ⟨rfl, _, _, _, _, _, rfl, _, _⟩
    · exact ⟨own, rfl, rfl⟩
    · exact ⟨outer, rfl, rfl⟩
  · intro i M sent at_ _
    rw [frame_block, frame_first] at sent
    simp [requests] at sent
    subst sent
    cases Option.some.inj at_
    exact seed_certificate E roles
  · intro t n flag sent
    rw [frame_block, frame_first] at sent
    simp [requests] at sent
    obtain ⟨rfl, rfl, rfl⟩ := sent
    decide
  · exact ⟨indexNames, by simp [witness, Shift.readTerms, Arrays.readArray, read_nil]⟩
  · refine ⟨indexNames, fun _ _ h => (ConLeche.Name.num.inj h).2, ?_⟩
    rw [level_nil]
    rfl
  · simp [block]
  · simp [block]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨[20, 2, 0], by simp [requests]⟩, ⟨[20, 0, 0, 1, 0, 1], by simp [requests]⟩,
      ⟨[21, 0, 0, 1], by simp [requests]⟩, ⟨[21, 20, 0], by simp [requests]⟩,
      ⟨[2, 3, 1, 30, 0, 0, 0, 0, 0, 0, 0], by simp [requests]⟩,
      ⟨[2, 3, 0, 20, 0, 1], by simp [requests]⟩, ⟨[2, 3, 1], by simp [requests]⟩,
      ⟨[2, 3, 0, 0, 1], by simp [requests]⟩⟩

end VLean.K.Nested.Gates
