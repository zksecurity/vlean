import Proof.EndToEnd.BlockMembers.Parse

/-! The checks of the block parser on its recursors.

The interface of a recursor holds the difference of the major position and the
prefix, and not these two numbers. It also omits the firing modes of the rules.
The parser fixes both: the prefix is the sum of the three counts of the block,
and each rule is plain. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche
open BlockMembers (guard_of_success)

private theorem all_of_forIn {α : Type} {xs : List α} {f : α → PUnit → Option (ForInStep PUnit)}
    {P : α → Prop} (each : ∀ x step, f x PUnit.unit = some step → P x ∧ step = .yield PUnit.unit)
    {out : PUnit} (run : forIn xs PUnit.unit f = some out) : ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step, first, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨here, rfl⟩ := each x step first
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact here
    · exact ih rest y mem

/-- What the parser establishes for the numbers and the rules of a recursor. -/
structure RecursorShape (b : BlockShape) (major pre : Nat) (rules : List RecRule) : Prop where
  prefix_ : pre = b.params + b.recursors.length + b.minors
  major : pre ≤ major
  plain : ∀ rule ∈ rules, rule.fire = .plain

theorem inspectBlock_recursor {records : List ConstantInfo} {params : Nat} {b : BlockShape}
    (run : inspectBlock records params = some b) {m : Member} (mem : m ∈ b.recursors)
    {cv : ConstantVal} {major pre : Nat} {k : Bool} {rules : List RecRule}
    (kind : m.record = .recInfo cv major pre k rules) : RecursorShape b major pre rules := by
  unfold inspectBlock at run
  obtain ⟨first, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨cs, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨originals, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨extra, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, loop, out⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some b at out
  cases out
  refine all_of_forIn (P := fun m => ∀ {cv major pre k rules}, m.record = .recInfo cv major pre k rules →
    RecursorShape _ major pre rules) ?_ loop m mem kind
  clear loop kind mem m rules k pre major cv
  intro m step body
  cases kind : m.record <;> simp only [kind] at body <;> try contradiction
  obtain ⟨_, sizes, body⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_, _, body⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_, _, body⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_, plain, body⟩ := Option.bind_eq_some_iff.mp body
  constructor
  · intro cv major pre k rules eq
    cases eq
    have sizes := guard_of_success sizes
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at sizes
    exact ⟨sizes.1.1, sizes.1.2, fun rule mem =>
      beq_iff_eq.mp (List.all_eq_true.mp (guard_of_success plain) rule mem)⟩
  · split at body
    · obtain ⟨_, _, body⟩ := Option.bind_eq_some_iff.mp body
      obtain ⟨_, _, body⟩ := Option.bind_eq_some_iff.mp body
      split at body
      · obtain ⟨_, _, body⟩ := Option.bind_eq_some_iff.mp body
        exact (Option.some.inj body).symm
      · exact (Option.some.inj body).symm
    · obtain ⟨_, _, body⟩ := Option.bind_eq_some_iff.mp body
      obtain ⟨_, _, body⟩ := Option.bind_eq_some_iff.mp body
      exact (Option.some.inj body).symm

end VLean.EndToEnd.Encoder
