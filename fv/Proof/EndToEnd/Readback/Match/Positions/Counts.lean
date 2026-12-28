import Proof.EndToEnd.Readback.Match.Block

/-! Counts and positions of the members of an inspected block.

The parser takes the number of minor premises from the lists of rules. The
metadata of the submitted recursors enters only as a check against it. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open private BlockShape.members rawRecursor from Proof.EndToEnd.Encoder.Declaration

/-- The number of rules of a recursor, and zero for other members. -/
def Member.ruleCount (m : Member) : Nat := match m.record with
  | .recInfo _ _ _ _ rules => rules.length
  | _ => 0

private theorem fold_ruleCount (xs : List Member) (start : Nat) :
    xs.foldl (fun k r => match r.record with
      | .recInfo _ _ _ _ rules => k + rules.length
      | _ => k) start = start + (xs.map Member.ruleCount).sum := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    congr 1
    unfold Member.ruleCount
    split <;> rfl

theorem inspectBlock_minors {records : List ConLeche.ConstantInfo} {params : Nat} {b : BlockShape}
    (run : inspectBlock records params = some b) :
    b.minors = (b.recursors.map Member.ruleCount).sum := by
  unfold inspectBlock at run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨originals, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨extra, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, out⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some b at out
  cases out
  exact (fold_ruleCount (originals ++ extra) 0).trans (Nat.zero_add _)

/-- A member of the block stands at its own numbers. -/
inductive BlockShape.Holds (b : BlockShape) (m : Member) : Prop where
  | former : m.role = 0 → m.j = 0 → b.formers[m.i]? = some m → b.Holds m
  | ctor {cs : List Member} : m.role = 1 → b.constructors[m.i]? = some cs →
      cs[m.j]? = some m → b.Holds m
  | recursor : m.role = 2 → m.j = 0 → b.recursors[m.i]? = some m → b.Holds m

theorem BlockShape.Numbered.holds {b : BlockShape} (h : b.Numbered) {m : Member}
    (mem : m ∈ BlockShape.members b) : b.Holds m := by
  change m ∈ b.formers ++ b.constructors.flatten ++ b.recursors at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨role, rfl, j⟩ := h.former found
      exact .former role j found
    · obtain ⟨cs, group, mem⟩ := List.mem_flatten.mp mem
      obtain ⟨i, group⟩ := List.mem_iff_getElem?.mp group
      obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨role, rfl, rfl⟩ := h.constructor group found
      exact .ctor role group found
  · obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨role, rfl, j⟩ := h.recursor found
    exact .recursor role j found

end VLean.EndToEnd.Encoder

#print axioms VLean.EndToEnd.Encoder.inspectBlock_minors
#print axioms VLean.EndToEnd.Encoder.BlockShape.Numbered.holds
