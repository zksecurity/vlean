import Proof.K.LevelNorm.Rows

/-! The four relations at every request, by induction on the rank of the
requested level. A list request also descends along the array, whose prefix
has a smaller identifier. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions Core

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- The list requests at one rank, by induction on the array identifier. -/
theorem list_step (s : Setting key params pvs heights traces events) {bound : Nat}
    (below : Below traces events bound) :
    ∀ (len : Nat) {u off args out first maxoff : F}, args.val < len →
      ((144, [u, off, args, out, first, maxoff]), (1 : F)) ∈ events →
      listRank (Levels.read traces u) ≤ bound →
      LNList (Levels.read traces u) off.val (Arrays.readLevels traces args)
        (Levels.read traces out) (Levels.read traces first) maxoff.val := by
  intro len
  induction len with
  | zero =>
    intro _ _ _ _ _ _ lt
    exact absurd lt (Nat.not_lt_zero _)
  | succ len ih =>
    intro u off args out first maxoff lt sent rank
    obtain ⟨m, row, live, bus, message⟩ :=
      provider_of_request s.batch s.inventory (by decide) sent
    have listed := live.listed
    simp only [members, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd bus (by decide)
      | exact listOne_sound s below live message rank
      | exact listSnoc_sound s below live message rank
          (fun sent' rank' smaller =>
            ih (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt)) sent' rank')

/-- Every request of the four buses states its relation. -/
theorem descent (s : Setting key params pvs heights traces events) (bound : Nat) :
    Below traces events bound := by
  induction bound with
  | zero =>
    exact ⟨fun _ lt => absurd lt (Nat.not_lt_zero _), fun _ lt => absurd lt (Nat.not_lt_zero _),
      fun _ lt => absurd lt (Nat.not_lt_zero _), fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  | succ bound ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u n sent rank
      have rank := Nat.le_of_lt_succ rank
      obtain ⟨m, row, live, bus, message⟩ :=
        provider_of_request s.batch s.inventory (by decide) sent
      have listed := live.listed
      simp only [members, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd bus (by decide)
        | exact normAtom_sound s live message
        | exact normIMax_sound s ih live message rank
        | exact normMax_sound s ih live message rank
    · intro u x sent rank
      have rank := Nat.le_of_lt_succ rank
      obtain ⟨m, row, live, bus, message⟩ :=
        provider_of_request s.batch s.inventory (by decide) sent
      have listed := live.listed
      simp only [members, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd bus (by decide)
        | exact normArg_sound s ih live message rank
    · intro u off args out first maxoff sent rank
      exact list_step s ih (args.val + 1) (Nat.lt_succ_self _) sent (Nat.le_of_lt_succ rank)
    · intro u args sent rank
      have rank := Nat.le_of_lt_succ rank
      obtain ⟨m, row, live, bus, message⟩ :=
        provider_of_request s.batch s.inventory (by decide) sent
      have listed := live.listed
      simp only [members, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd bus (by decide)
        | exact domMax_sound s ih live message rank
        | exact domLeaf_sound s ih live message rank

#print axioms descent

end VLean.K.LevelNorm
