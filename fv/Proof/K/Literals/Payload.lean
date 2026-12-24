import Proof.K.ClosedExpr.Literal

/-! Interpretation of the length-tagged literal block stream. -/

set_option autoImplicit false
namespace VLean.K.Literals
open Swirl J0

def payload (count : F) (bs : List Digest) : List F :=
  ((bs.headD []).drop 2 ++ bs.tail.flatten).take count.val

def natDigits (xs : List F) : Core.Arithmetic.Digits :=
  xs.map (fun x => Fin.ofNat Core.Arithmetic.base x.val)

def stringValue (xs : List F) : String :=
  String.ofList (xs.map (fun x => Char.ofNat x.val))

structure Opening (log : Log) (tag count : F) (digest : Digest) (xs : List F) : Prop where
  blocks : ∃ inline rest, Absorb log zero ((tag :: count :: inline) :: rest) digest ∧
    payload count ((tag :: count :: inline) :: rest) = xs
  length : xs.length = count.val

theorem Opening.payload_eq {log : Log} {tag count : F} {digest : Digest} {xs : List F}
    (h : Opening log tag count digest xs) (good : ¬Bad log) :
    payload count (Expressions.blocks log digest) = xs := by
  obtain ⟨inline, rest, opening, eq⟩ := h.blocks
  rw [Expressions.blocks_of_absorb good opening, eq]

theorem Opening.tagged {log : Log} {tag count : F} {digest : Digest} {xs : List F}
    (h : Opening log tag count digest xs) :
    ∃ tail rest, Absorb log zero ((tag :: tail) :: rest) digest := by
  obtain ⟨inline, rest, opening, _⟩ := h.blocks
  exact ⟨count :: inline, rest, opening⟩

private def countOf (bs : List Digest) : F := ((bs.headD [])[1]?).getD 0

noncomputable def natReference (log : Log) (digest : Digest) : Nat :=
  let bs := Expressions.blocks log digest
  Core.Arithmetic.decode (natDigits (payload (countOf bs) bs))

noncomputable def stringReference (log : Log) (digest : Digest) : String :=
  let bs := Expressions.blocks log digest
  stringValue (payload (countOf bs) bs)

theorem Opening.natReference_eq {log : Log} {count : F} {digest : Digest} {xs : List F}
    (h : Opening log 24 count digest xs) (good : ¬Bad log) :
    natReference log digest = Core.Arithmetic.decode (natDigits xs) := by
  obtain ⟨inline, rest, opening, eq⟩ := h.blocks
  rw [natReference, Expressions.blocks_of_absorb good opening]
  change Core.Arithmetic.decode (natDigits (payload count _)) = _
  rw [eq]

theorem Opening.stringReference_eq {log : Log} {count : F} {digest : Digest} {xs : List F}
    (h : Opening log 25 count digest xs) (good : ¬Bad log) :
    stringReference log digest = stringValue xs := by
  obtain ⟨inline, rest, opening, eq⟩ := h.blocks
  rw [stringReference, Expressions.blocks_of_absorb good opening]
  change stringValue (payload count _) = _
  rw [eq]

noncomputable def references (log : Log) (refs : Expressions.References) : Expressions.References :=
  { refs with nat := natReference log, string := stringReference log }

private def defaultNat (count : F) :
    {n : Core.Primitive.Literal // n.digits.length = count.val} :=
  ⟨⟨List.replicate count.val 1, by
    cases h : count.val with
    | zero => simp
    | succ k =>
      rw [List.replicate_succ, List.getLast?_cons]
      cases k <;> simp [List.getLast?_replicate] <;> decide⟩, by simp⟩

/-- Select a canonical natural payload only when the batch supplies one
for the exact constructor input. -/
noncomputable def readNat (source : F → F → Digest → List F → Prop)
    (id count : F) (commit : EndToEnd.Digest) :
    {n : Core.Primitive.Literal // n.digits.length = count.val} := by
  classical
  exact if h : ∃ xs, source id count commit.toList xs ∧ xs.length = count.val ∧
      (natDigits xs).getLast? ≠ some 0 then
    ⟨⟨natDigits h.choose, h.choose_spec.2.2⟩, by simpa [natDigits] using h.choose_spec.2.1⟩
  else defaultNat count

noncomputable def readString (source : F → F → Digest → List F → Prop)
    (id count : F) (commit : EndToEnd.Digest) :
    {s : String // s.toList.length = count.val} := by
  classical
  exact if h : ∃ xs, source id count commit.toList xs ∧ xs.length = count.val then
    ⟨stringValue h.choose, by simpa [stringValue] using h.choose_spec.2⟩
  else ⟨String.ofList (List.replicate count.val (Char.ofNat 0)), by simp⟩

theorem readNat_spec {source : F → F → Digest → List F → Prop} {id count : F}
    {commit : EndToEnd.Digest}
    (existsPayload : ∃ xs, source id count commit.toList xs ∧ xs.length = count.val ∧
      (natDigits xs).getLast? ≠ some 0) :
    ∃ xs, source id count commit.toList xs ∧ (readNat source id count commit).val.digits = natDigits xs := by
  rw [readNat, dite_eq_left existsPayload]
  exact ⟨existsPayload.choose, existsPayload.choose_spec.1, rfl⟩

theorem readString_spec {source : F → F → Digest → List F → Prop} {id count : F}
    {commit : EndToEnd.Digest}
    (existsPayload : ∃ xs, source id count commit.toList xs ∧ xs.length = count.val) :
    ∃ xs, source id count commit.toList xs ∧ (readString source id count commit).val = stringValue xs := by
  rw [readString, dite_eq_left existsPayload]
  exact ⟨existsPayload.choose, existsPayload.choose_spec.1, rfl⟩

end VLean.K.Literals
