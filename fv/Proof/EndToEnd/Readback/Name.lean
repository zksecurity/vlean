import Proof.EndToEnd.Readback.Literals

/-! Each scope segment carries one parent reference. Read only the
announced number of fields and retain the distinction between numeral
and text components. The recursion below uses the finite input name. -/
namespace VLean.EndToEnd.Encoder
open Swirl
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule
open private decode_digits decode_string from Proof.EndToEnd.Readback.Literals
open private packed digits codePoints from Proof.EndToEnd.Encoder.Term

private def nameStep (read : J0.Digest → ConLeche.Name)
    (bs : List J0.Digest) : ConLeche.Name :=
  match bs with
  | (tag :: count :: inline) :: parent :: tail =>
    let fields := (inline ++ tail.flatten).take count.val
    match tag.val with
    | 33 => .str (read parent) (K.Literals.stringValue fields)
    | 34 => .num (read parent) (Core.Arithmetic.decode (K.Literals.natDigits fields))
    | _ => .anonymous
  | _ => .anonymous

private noncomputable def nameDepth (log : J0.Log) : Nat → J0.Digest → ConLeche.Name
  | 0, _ => .anonymous
  | fuel + 1, d => nameStep (nameDepth log fuel) (K.Expressions.blocks log d)

def ReadsName (log : J0.Log) (d : J0.Digest) (name : ConLeche.Name) : Prop :=
  ∃ k, ∀ n ≥ k, nameDepth log n d = name

noncomputable def nameAt (log : J0.Log) (d : J0.Digest) : ConLeche.Name := by
  classical
  exact if h : ∃ name, ReadsName log d name then h.choose else .anonymous

theorem ReadsName.eq {log : J0.Log} {d : J0.Digest} {name : ConLeche.Name}
    (read : ReadsName log d name) : nameAt log d = name := by
  have found : ∃ n, ReadsName log d n := ⟨_, read⟩
  rw [nameAt, dite_eq_left found]
  obtain ⟨k, hk⟩ := found.choose_spec
  obtain ⟨j, hj⟩ := read
  exact (hk _ (le_max_left k j)).symm.trans (hj _ (le_max_right k j))

theorem read_name {log : J0.Log} {ds : Array Digest} {s f : Schedule}
    {i : Ref} {name : ConLeche.Name} (good : ¬J0.Bad log)
    (built : (nameHash name).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ ReadsName log (digestAt ds i) name := by
  induction name generalizing s i f with
  | anonymous =>
    rw [nameHash] at built
    obtain ⟨before, opened⟩ := logged_hash built h
    refine ⟨before, 1, ?_⟩
    rintro (_|n) hn
    · omega
    rw [nameDepth, K.Expressions.blocks_of_absorb good opened]
    rfl
  | str p str ih =>
    rw [nameHash] at built
    obtain ⟨idx, _, parentRun, suffix⟩ := build_bind_iff.mp built
    obtain ⟨mid, _, inline, tail, opened, payload⟩ := logged_packed_refs suffix h
    obtain ⟨before, k, previous⟩ := ih parentRun mid
    refine ⟨before, k + 1, ?_⟩
    rintro (_|n) hn
    · omega
    rw [nameDepth, K.Expressions.blocks_of_absorb good opened]
    change ConLeche.Name.str (nameDepth log n (digestAt ds idx))
      (K.Literals.stringValue ((inline ++ tail.flatten).take (ofNat (codePoints str).length).val)) = _
    rw [payload, decode_string, previous _ (Nat.le_of_succ_le_succ hn)]
  | num p num ih =>
    rw [nameHash] at built
    obtain ⟨idx, _, parentRun, suffix⟩ := build_bind_iff.mp built
    obtain ⟨mid, _, inline, tail, opened, payload⟩ := logged_packed_refs suffix h
    obtain ⟨before, k, previous⟩ := ih parentRun mid
    refine ⟨before, k + 1, ?_⟩
    rintro (_|n) hn
    · omega
    rw [nameDepth, K.Expressions.blocks_of_absorb good opened]
    change ConLeche.Name.num (nameDepth log n (digestAt ds idx))
      (Core.Arithmetic.decode (K.Literals.natDigits
        ((inline ++ tail.flatten).take (ofNat (digits num).length).val))) = _
    rw [payload, decode_digits, previous _ (Nat.le_of_succ_le_succ hn)]

end VLean.EndToEnd.Encoder
