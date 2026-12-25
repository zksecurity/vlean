import Proof.EndToEnd.Selection.Pins.Check

/-! Address agreement propagates along the actual order checked by the
resolver. The external leaves of each comparison are names of earlier
entries, so no agreement is postulated about the submitted table. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open Swirl ConLeche
open private declNames declDeps matchesDeclaration from Proof.EndToEnd.Encoder

variable {rows : List Row} {arena : Nat → Vector F 8} {params : Array F}
  {log : J0.Log} {h : Hash} {names : Table} {ctx slice : List Declaration}

theorem faithful_of_functional (functional : J0.Functional log) : ∃ f, Faithful log f := by
  classical
  let P (x y z : J0.Digest) := (⟨x,y,z⟩ : J0.Call) ∈ log
  refine ⟨fun x y => if e : ∃ z, P x y z then e.choose else J0.zero, ?_⟩
  intro x y z path
  cases path with
  | step call rest =>
    cases rest
    have e : ∃ z, P x y z := ⟨_,call⟩
    simp only [dite_eq_left e]
    exact functional _ e.choose_spec _ call rfl rfl

/-- A matching declaration contributes the values of its symbolic addresses. -/
def Writes (h : Hash) (names : Table) (ctx : List Declaration) : Prop :=
  ∀ actual ∈ ctx, ∀ expected, matchesDeclaration actual expected = true →
    ∀ n c, (n,c) ∈ addresses expected → c.good = true → names n = c.value h names

private def Agrees (rows : List Row) (arena : Nat → Vector F 8) (names : Table)
    (d : Declaration) : Prop :=
  ∀ n ∈ declNames d, ∀ i, edge rows n i = true → names n = (arena i).toList

private theorem slice_prefix (setup : K.ExportCore.SetupReplay arena params log)
    (faithful : Faithful log h) (pins : PinSlice ctx slice)
    (checked : rows.all (checkRow rows) = true) (built : Writes h names ctx)
    (pre post : List Declaration) (split_ : slice = pre ++ post) :
    ∀ d ∈ pre, Agrees rows arena names d := by
  induction pre using List.reverseRecOn generalizing post with
  | nil => simp
  | append_singleton pre d ih =>
    rw [List.append_assoc, List.singleton_append] at split_
    have old := ih _ split_
    intro e mem
    rcases List.mem_append.mp mem with prev | now
    · exact old e prev
    obtain rfl := List.mem_singleton.mp now
    have present : e ∈ slice := split_ ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨actual, mem, _, matched⟩ := pins.matched _ present
    intro n owns i used
    obtain ⟨c, has, ok⟩ :=
      checked_entry checked pins.names (pins.mem_canonical present) owns used
    have earlier : ∀ a ∈ declDeps e, ∀ j, edge rows a j = true → names a = (arena j).toList := by
      intro a dep
      obtain ⟨other, prior, declared⟩ := pins.earlier _ _ _ split_ a dep
      exact old other prior a declared
    obtain ⟨good, eq⟩ := checkCode_sound setup faithful earlier ok
    exact (built actual mem e matched n c has good).trans eq

theorem slice_value (setup : K.ExportCore.SetupReplay arena params log)
    (faithful : Faithful log h) (pins : PinSlice ctx slice)
    (checked : rows.all (checkRow rows) = true) (built : Writes h names ctx)
    {n : Name} (pin : n ∈ pinNames) (owns : ∃ d ∈ ctx, n ∈ declNames d)
    {i : Nat} (used : edge rows n i = true) : names n = (arena i).toList := by
  obtain ⟨d,mem,declared⟩ := pins.roots n pin owns
  exact slice_prefix setup faithful pins checked built slice [] (List.append_nil _).symm d mem
    n declared i used

end VLean.EndToEnd.Encoder.Pin
