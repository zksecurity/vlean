import Proof.K.Encoding
import Batteries.Tactic.OpenPrivate
import Init.Data.Range.Lemmas

set_option autoImplicit false

namespace VLean.K.Load

open private Read readNat digit from Proof.K.Encoding

/-- A remaining byte stream paired with its offset in the original input. -/
abbrev Cursor := List UInt8 × Nat

private def scanDigits (fuel value factor : Nat) (cursor : Cursor) :
    Option (Nat × Cursor) :=
  match fuel, cursor with
  | fuel + 1, (byte :: rest, pos) => do
    let d ← digit byte
    let value := value + d % 32 * factor
    if d < 32 then
      return (value, rest, pos + 1)
    else
      scanDigits fuel value (factor * 32) (rest, pos + 1)
  | _, _ => none

/-- Read the same base-32 varint as the production decoder while consuming a
byte stream in order. The returned cursor can be passed directly to the next
read. -/
def scanNat (cursor : Cursor) : Option (Nat × Cursor) :=
  scanDigits 13 0 1 cursor

private theorem scanDigits_append (suffix : List UInt8) (fuel : Nat)
    (value factor : Nat) (bytes : List UInt8) (pos decoded : Nat) (rest : List UInt8)
    (stop : Nat) (h : scanDigits fuel value factor (bytes, pos) = some (decoded, rest, stop)) :
    scanDigits fuel value factor (bytes ++ suffix, pos) = some (decoded, rest ++ suffix, stop) := by
  induction fuel generalizing value factor bytes pos with
  | zero => simp [scanDigits] at h
  | succ fuel ih =>
    cases bytes with
    | nil => simp [scanDigits] at h
    | cons b bytes =>
      cases hd : digit b with
      | none => simp [scanDigits, hd] at h
      | some d =>
        by_cases small : d < 32
        · simp [scanDigits, hd, small] at h ⊢
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl, rfl⟩
        · simp [scanDigits, hd, small] at h ⊢
          exact ih _ _ _ _ h

/-- A successful stream read is unchanged by appending bytes after its
input, except that those bytes are appended to the remaining stream. -/
theorem scanNat_append (bytes suffix rest : List UInt8) (pos value stop : Nat)
    (h : scanNat (bytes, pos) = some (value, rest, stop)) :
    scanNat (bytes ++ suffix, pos) = some (value, rest ++ suffix, stop) :=
  scanDigits_append suffix 13 0 1 bytes pos value rest stop h

private abbrev Digits := Option Nat × Nat × Nat

private def digitStep (data : ByteArray) (acc : Digits) :
    Read (ForInStep Digits) := do
  let pos ← get
  let d ← liftM (data[pos]? >>= digit)
  set (pos + 1)
  let value := acc.2.1 + (d % 32) * acc.2.2
  if d < 32 then
    return .done (some value, value, acc.2.2)
  else
    return .yield (none, value, acc.2.2 * 32)

private def finishDigits (acc : Digits) : Read Nat :=
  match acc.1 with
  | none => failure
  | some value => pure value

private theorem byteAt (data : ByteArray) (pos : Nat) :
    data[pos]? = (data.data.toList.drop pos)[0]? := by
  rw [List.getElem?_drop, Nat.add_zero]
  change data[pos]? = data.data.toList[pos]?
  rw [Array.getElem?_toList]
  rw [getElem?_def, getElem?_def]
  rfl

private theorem scanDigits_eq (data : ByteArray) (indices : List Nat)
    (value factor pos : Nat) :
    ((forIn indices (none, value, factor) (fun _ => digitStep data)) >>= finishDigits).run pos =
      (scanDigits indices.length value factor (data.data.toList.drop pos, pos)).map
        (fun out => (out.1, out.2.2)) := by
  induction indices generalizing value factor pos with
  | nil => rfl
  | cons i indices ih =>
    rw [List.forIn_cons]
    have step_run :
        (digitStep data (none, value, factor)).run pos =
        (data[pos]? >>= digit).map (fun d =>
          let value' := value + (d % 32) * factor
          (if d < 32 then .done (some value', value', factor)
           else .yield (none, value', factor * 32), pos + 1)) := by
      unfold digitStep StateT.run
      simp only [Bind.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
        MonadStateOf.set, StateT.set, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
        StateT.lift, Pure.pure, Option.bind_some]
      cases data[pos]?.bind digit <;> simp only [Option.bind_none, Option.bind_some,
        Option.map_none, Option.map_some]
      split <;> rfl
    rw [bind_assoc]
    simp only [StateT.run, Bind.bind, StateT.bind] at step_run ⊢
    rw [step_run, byteAt]
    have hdrop : data.data.toList.drop (pos + 1) = (data.data.toList.drop pos).drop 1 := by
      rw [List.drop_drop]
    cases hs : data.data.toList.drop pos with
    | nil => rfl
    | cons b rest =>
      have htail : data.data.toList.drop (pos + 1) = rest := hdrop.trans (congrArg (List.drop 1) hs)
      cases hd : digit b with
      | none => simp [hd, scanDigits]
      | some d =>
        by_cases small : d < 32
        · simp [hd, small, scanDigits, finishDigits]
          rfl
        · simpa [hd, small, scanDigits, htail, StateT.run, Bind.bind, StateT.bind]
            using ih (value + (d % 32) * factor) (factor * 32) (pos + 1)

/-- The production reader and the stream reader agree on the decoded value
and the ending byte offset, including on failure. -/
theorem readNat_run_eq_scanNat (data : ByteArray) (pos : Nat) :
    (readNat data).run pos = (scanNat (data.data.toList.drop pos, pos)).map
      (fun out => (out.1, out.2.2)) := by
  unfold readNat
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  have eq := scanDigits_eq data (List.range' 0 13) 0 1 pos
  simp only [List.length_range'] at eq
  unfold scanNat
  refine Eq.trans ?_ eq
  congr 2
  funext acc
  unfold finishDigits
  cases acc.1 <;> rfl

/-- A proof about a bounded prefix suffices to check a production read at
the corresponding byte offset. -/
theorem readNat_run_of_prefix (data : ByteArray) (pos length : Nat)
    (bytes : List UInt8) (value stop : Nat)
    (prefix_eq : (data.data.toList.drop pos).take length = bytes)
    (scan : scanNat (bytes, pos) = some (value, [], stop)) :
    (readNat data).run pos = some (value, stop) := by
  rw [readNat_run_eq_scanNat]
  have h := scanNat_append _ ((data.data.toList.drop pos).drop length) _ _ _ _ scan
  rw [← prefix_eq, List.take_append_drop] at h
  rw [h]
  rfl

#print axioms scanNat_append
#print axioms readNat_run_eq_scanNat
#print axioms readNat_run_of_prefix

end VLean.K.Load
