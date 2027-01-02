import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Address.Member
import Proof.EndToEnd.Readback.Recursors.Link

/-! A computable reading of the generated setup. Each check follows the
compression edges of a node and compares the words found there with a name.
A check that succeeds gives the same reading of the shared log. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames.Catalog.Read
open Swirl K J0 Encoder
open K.Expressions (blocks blocks_of_absorb)
open private path_logged from Proof.EndToEnd.Readback.Pins.Paths
open private nameDepth from Proof.EndToEnd.Readback.Name
open private decode_string from Proof.EndToEnd.Readback.Literals
open private codePoints from Proof.EndToEnd.Encoder.Term

abbrev Next := Nat → Option (Nat × Nat)

/-- The inputs absorbed into a node, in order. -/
def route (next : Next) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, n, acc =>
    if n = 0 then some acc
    else if 460 ≤ n then
      match next (n - 460) with
      | some e => route next fuel e.1 (e.2 :: acc)
      | none => none
    else none

def inputs (next : Next) (n : Nat) : Option (List Nat) := route next 16 n []

def word (i : Nat) : Option J0.Digest := (SetupData.literals[i]?).map Vector.toList

def words : List Nat → Option J0.Digest
  | [] => some []
  | i :: is =>
    match word i, words is with
    | some x, some xs => some (x ++ xs)
    | _, _ => none

/-- The packed component announced by a header and its trailing literals. -/
def component (tag : F) (header : Nat) (tail : List Nat) : Option (List F) :=
  match word header, words tail with
  | some (t :: count :: inline), some rest =>
    if t = tag then some ((inline ++ rest).take count.val) else none
  | _, _ => none

def nameOk (next : Next) : ConLeche.Name → Nat → Bool
  | .anonymous, n =>
    match inputs next n with
    | some [_] => true
    | _ => false
  | .str p s, n =>
    match inputs next n with
    | some (header :: parent :: tail) =>
      decide (component 33 header tail = some ((codePoints s).map ofNat)) && nameOk next p parent
    | _ => false
  | .num p k, n =>
    match inputs next n with
    | some (header :: parent :: tail) =>
      (match component 34 header tail with
      | some fields => decide (Core.Arithmetic.decode (K.Literals.natDigits fields) = k)
      | none => false) && nameOk next p parent
    | _ => false

def infoOk (next : Next) (name : ConLeche.Name) (info : Nat) : Bool :=
  match inputs next info with
  | some (_ :: parent :: _) => nameOk next name parent
  | _ => false

/-- The first item with the given role and indices carries the name. -/
def itemsOk (next : Next) (key : J0.Digest) (name : ConLeche.Name) : List Nat → Bool
  | [] => false
  | x :: xs =>
    match inputs next x with
    | some (header :: info :: _) =>
      match word header with
      | some (_ :: other) => if other = key then infoOk next name info else itemsOk next key name xs
      | _ => false
    | _ => false

def memberOk (next : Next) (key : J0.Digest) (name : ConLeche.Name) (bound : Nat) : Bool :=
  match inputs next bound with
  | some (_ :: _ :: root :: _) =>
    match inputs next root with
    | some (_ :: items) => itemsOk next key name items
    | _ => false
  | _ => false

def addressOk (next : Next) (name : ConLeche.Name) (n : Nat) : Bool :=
  match inputs next n with
  | some (header :: arg :: _) =>
    match word header with
    | some [tag, a, b, c, v, role, i, j] =>
      if tag = 54 then decide ([a, b, c, v] = (address![54, 0, 0, 0].drop 1).take 4) &&
        decide (role ≠ 2) && memberOk next [role, i, j, 0, 0, 0, 0] name arg
      else decide (tag ∈ [48, 49, 50]) && nameOk next name arg
    | _ => false
  | _ => false

/-- The first recursor of the block bound at the address of its first former. -/
def linkOk (next : Next) (parent child : Nat) : Bool :=
  match inputs next parent, inputs next child with
  | some [former, bound], some [recursor, bound'] =>
    decide (bound = bound') && decide (word former = some address![54, 0, 0, 0]) &&
    decide (word recursor = some address![54, 2, 0, 0]) &&
    match inputs next bound with
    | some [header, block, _] =>
      decide (word header = some [58, 0, 0, 0, 0, 0, 0, 0]) &&
      match inputs next block with
      | some (root :: _) =>
        match word root with
        | some [tag, _, _, k, a, b, c, e] =>
          decide (tag = 52) && decide ([a, b, c, e] = [0, 0, 0, 0]) && decide (0 < k.val)
        | _ => false
      | _ => false
    | _ => false
  | _, _ => false

def generated : Next := fun i => SetupData.steps.toList[i]?

theorem route_checked {next : Next} {fuel n : Nat} {acc xs : List Nat}
    (found : route next fuel n acc = some xs) :
    ∃ ys, xs = ys.reverse ++ acc ∧ Pins.check next n ys = true := by
  induction fuel generalizing n acc with
  | zero => cases found
  | succ fuel ih =>
    rw [route] at found
    split at found
    · rename_i zero
      cases found
      exact ⟨[], rfl, by simp [Pins.check, zero]⟩
    · split at found
      · rename_i le
        split at found
        · rename_i e at_
          obtain ⟨ys, rfl, ok⟩ := ih found
          exact ⟨e.2 :: ys, by simp, by simp [Pins.check, le, at_, ok]⟩
        · cases found
      · cases found

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
local notation "d" n => Vector.toList (arena n)

theorem inputs_absorbed (replay : ExportCore.SetupReplay arena params log) {n : Nat} {xs : List Nat}
    (found : inputs generated n = some xs) : Absorb log J0.zero (xs.map fun i => d i) (d n) := by
  obtain ⟨ys, rfl, ok⟩ := route_checked found
  simpa using path_logged replay ok

theorem inputs_blocks (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {n : Nat} {xs : List Nat} (found : inputs generated n = some xs) :
    blocks log (d n) = xs.map fun i => d i :=
  blocks_of_absorb good (inputs_absorbed replay found)

theorem word_eq (replay : ExportCore.SetupReplay arena params log) {i : Nat} {x : J0.Digest}
    (found : word i = some x) : (d i) = x := by
  obtain ⟨v, at_, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [replay.literal i v at_]

theorem words_eq (replay : ExportCore.SetupReplay arena params log) {is : List Nat} {xs : J0.Digest}
    (found : words is = some xs) : (is.map fun i => d i).flatten = xs := by
  induction is generalizing xs with
  | nil => cases found; rfl
  | cons i is ih =>
    rw [words] at found
    split at found
    · rename_i x ys one many
      cases found
      rw [List.map_cons, List.flatten_cons, word_eq replay one, ih many]
    · cases found

theorem component_eq (replay : ExportCore.SetupReplay arena params log) {tag : F} {header : Nat}
    {tail : List Nat} {fields : List F} (found : component tag header tail = some fields) :
    ∃ count inline, (d header) = tag :: count :: inline ∧
      (inline ++ (tail.map fun i => d i).flatten).take count.val = fields := by
  unfold component at found
  split at found
  · rename_i t count inline rest one many
    split at found
    · rename_i same
      cases found
      subst same
      exact ⟨count, inline, word_eq replay one, by rw [words_eq replay many]⟩
    · cases found
  · cases found

theorem nameOk_reads (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {name : ConLeche.Name} {n : Nat} (ok : nameOk generated name n = true) :
    ReadsName log (d n) name := by
  induction name generalizing n with
  | anonymous =>
    rw [nameOk] at ok
    split at ok
    · rename_i header found
      refine ⟨1, ?_⟩
      rintro (_|k) hk
      · omega
      rw [nameDepth, inputs_blocks replay good found, List.map_singleton]
      rcases (d header) with _ | ⟨_, _ | _⟩ <;> rfl
    · cases ok
  | str p s ih =>
    rw [nameOk] at ok
    split at ok
    · rename_i header parent tail found
      rw [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨count, inline, head, fields⟩ := component_eq replay ok.1
      obtain ⟨k, previous⟩ := ih ok.2
      refine ⟨k + 1, ?_⟩
      rintro (_|m) hm
      · omega
      rw [nameDepth, inputs_blocks replay good found, List.map_cons, List.map_cons, head]
      change ConLeche.Name.str (nameDepth log m (d parent)) (K.Literals.stringValue
        ((inline ++ (tail.map fun i => d i).flatten).take count.val)) = _
      rw [fields, decode_string, previous _ (Nat.le_of_succ_le_succ hm)]
    · cases ok
  | num p s ih =>
    rw [nameOk] at ok
    split at ok
    · rename_i header parent tail found
      rw [Bool.and_eq_true] at ok
      obtain ⟨number, prior⟩ := ok
      split at number
      · rename_i fields read
        obtain ⟨count, inline, head, eq⟩ := component_eq replay read
        obtain ⟨k, previous⟩ := ih prior
        refine ⟨k + 1, ?_⟩
        rintro (_|m) hm
        · omega
        rw [nameDepth, inputs_blocks replay good found, List.map_cons, List.map_cons, head]
        change ConLeche.Name.num (nameDepth log m (d parent)) (Core.Arithmetic.decode
          (K.Literals.natDigits ((inline ++ (tail.map fun i => d i).flatten).take count.val))) = _
        rw [eq, of_decide_eq_true number, previous _ (Nat.le_of_succ_le_succ hm)]
      · cases number
    · cases ok

theorem itemsOk_selects (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {key : J0.Digest} {name : ConLeche.Name} {items : List Nat}
    (ok : itemsOk generated key name items = true) :
    ∃ item head info tail infoHead parent infoTail,
      Selects log key (items.map fun i => d i) item ∧
      blocks log item = head :: info :: tail ∧
      blocks log info = infoHead :: parent :: infoTail ∧ ReadsName log parent name := by
  induction items with
  | nil => cases ok
  | cons x xs ih =>
    rw [itemsOk] at ok
    split at ok
    · rename_i header info tail found
      split at ok
      · rename_i t other at_
        have opened := inputs_blocks replay good found
        rw [List.map_cons, word_eq replay at_] at opened
        split at ok
        · rename_i same
          subst same
          unfold infoOk at ok
          split at ok
          · rename_i infoHead parent infoTail record
            exact ⟨_, _, _, _, _, _, _, here opened, opened, inputs_blocks replay good record,
              nameOk_reads replay good ok⟩
          · cases ok
        · rename_i ne
          obtain ⟨item, head, info, tail, infoHead, parent, infoTail, selected, rest⟩ := ih ok
          exact ⟨item, head, info, tail, infoHead, parent, infoTail, skip opened ne selected, rest⟩
      · cases ok
    · cases ok

theorem memberOk_reads (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {role i j : F} {x : J0.Digest} {tail : List J0.Digest} {name : ConLeche.Name} {bound : Nat}
    (address : blocks log x = address![54, role, i, j] :: (d bound) :: tail) (kind : role ≠ 2)
    (ok : memberOk generated [role, i, j, 0, 0, 0, 0] name bound = true) : Reads log x name := by
  unfold memberOk at ok
  split at ok
  · rename_i family
    split at ok
    · rename_i table
      obtain ⟨_, _, _, _, _, _, _, selected, entry, record, named⟩ := itemsOk_selects replay good ok
      exact member address kind (inputs_blocks replay good family) (inputs_blocks replay good table)
        selected entry record named
    · cases ok
  · cases ok

theorem addressOk_reads (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {name : ConLeche.Name} {n : Nat} (ok : addressOk generated name n = true) :
    Reads log (d n) name := by
  unfold addressOk at ok
  split at ok
  · rename_i header arg tail found
    split at ok
    · rename_i t a b c v role i j at_
      have opened := inputs_blocks replay good found
      rw [List.map_cons, List.map_cons, word_eq replay at_] at opened
      split at ok
      · rename_i same
        subst same
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨scope, kind⟩, ok⟩ := ok
        obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 7760997 ∧ b = 6385249 ∧ c = 6579314 ∧ v = 17048576 := by
          simpa using scope
        exact memberOk_reads replay good opened kind ok
      · rw [Bool.and_eq_true, decide_eq_true_eq] at ok
        exact point opened ok.1 (nameOk_reads replay good ok.2)
    · cases ok
  · cases ok

theorem linkOk_link (replay : ExportCore.SetupReplay arena params log) {parent child : Nat}
    (ok : linkOk generated parent child = true) : Recursors.Link log (d parent) (d child) 0 := by
  unfold linkOk at ok
  split at ok
  · rename_i former bound recursor bound' first second
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl, zero⟩, two⟩, ok⟩ := ok
    split at ok
    · rename_i header block interfaces family
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨head, ok⟩ := ok
      split at ok
      · rename_i root specs opened
        split at ok
        · rename_i t u np k a b c e at_
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true] at ok
          obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, positive⟩ := ok
          have family := inputs_absorbed replay family
          have opened := inputs_absorbed replay opened
          have first := inputs_absorbed replay first
          have second := inputs_absorbed replay second
          simp only [List.map_cons, List.map_nil] at family opened first second
          rw [word_eq replay head] at family
          rw [word_eq replay at_] at opened
          rw [word_eq replay zero] at first
          rw [word_eq replay two] at second
          exact ⟨_, k, 0, 0, ⟨_, _, _, _, _, family, opened⟩, .inl ⟨positive, rfl, rfl⟩,
            first, second⟩
        · cases ok
      · cases ok
    · cases ok
  · cases ok

end VLean.EndToEnd.ReservedNames.Catalog.Read
