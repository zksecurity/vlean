import Proof.EndToEnd.Readback.Wrappers.Points
import Proof.EndToEnd.Readback.Reserved.Families

/-! Read the declaration types of a family from the setup graph.

`Logged` says that every row of a table is absorbed in the log. `typeAt`
decodes a node through such a table by evaluation. A reference whose preimage
is the block of the family means the slot of its former. A reference with any
other tag means its own slot. The whole header block is compared, so a decoded
node has exactly the preimage that `K.Family.Relative.Reads` demands. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl K J0
open K.History (Assignment)
open K.LevelHash (scalarHeader)
open Pins (Table Traced checkTable check levelAt levelsAt levelAt_reads levelsAt_reads)
open private path_logged from Proof.EndToEnd.Readback.Pins.Paths

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {table : Table}

def Logged (arena : Nat → Vector F 8) (log : J0.Log) (table : Table) : Prop :=
  ∀ n xs, table.lookup n = some xs →
    Absorb log J0.zero (xs.map fun i => (arena i).toList) (arena n).toList

theorem Logged.of_check (replay : ExportCore.SetupReplay arena params log)
    (checked : checkTable table = true) : Logged arena log table := by
  intro n xs found
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
  have opening := path_logged replay
    (List.all_eq_true.mp checked (n, xs) (by rw [eq]; simp))
  rwa [List.reverse_reverse] at opening

/-- The tag and the scalar of a literal block that has zeros after them. -/
def scalarAt (h : Nat) : Option (Nat × F) :=
  (SetupData.literals[h]?).bind fun v =>
    if v.toList = scalarHeader v[0] v[1] then some (v[0].val, v[1]) else none

theorem scalar_block (replay : ExportCore.SetupReplay arena params log) {h t : Nat} {s : F}
    (head : scalarAt h = some (t, s)) : ∃ tag : F, tag.val = t ∧ (arena h).toList = scalarHeader tag s := by
  obtain ⟨v, found, eq⟩ := Option.bind_eq_some_iff.mp head
  split at eq
  case isFalse => cases eq
  case isTrue shape =>
    cases eq
    exact ⟨v[0], rfl, by rw [replay.literal h v found]; exact shape⟩

theorem scalar_tag (replay : ExportCore.SetupReplay arena params log) {h t : Nat} {s : F}
    (tag : F) (head : scalarAt h = some (t, s)) (eq : tag.val = t) :
    (arena h).toList = scalarHeader tag s := by
  obtain ⟨u, same, block⟩ := scalar_block replay head
  rwa [Fin.ext (same.trans eq.symm)] at block

/-- The block has a tag other than the one of a relative address. -/
def notRelative (h : Nat) : Bool := (SetupData.literals[h]?).any fun v => v[0] != 60

theorem notRelative_tag (replay : ExportCore.SetupReplay arena params log) {h : Nat}
    (other : notRelative h = true) : (arena h).toList.head? ≠ some 60 := by
  obtain ⟨v, found, ne⟩ := (Option.any_eq_true _ _).mp other
  rw [replay.literal h v found, List.head?_eq_getElem?]
  simpa using ne

-- Keep the literal table folded while Lean derives the equations below.
attribute [local irreducible] scalarAt notRelative

/-- The slot of a reference: the former for the block of the family. -/
def refAt (slot : Nat → Nat) (former : Nat) (table : Table) (n : Nat) : Option Nat :=
  match table.lookup n with
  | some (h :: xs) =>
    match scalarAt h, xs with
    | some (60, 0), [] => some (slot former)
    | _, _ => if notRelative h then some (slot n) else none
  | _ => none

def typeAt (slot : Nat → Nat) (former : Nat) (table : Table) : Nat → Nat → Option VLean.Expr
  | 0, _ => none
  | k + 1, n =>
    let next := typeAt slot former table k
    match table.lookup n with
    | some (h :: xs) =>
      match scalarAt h, xs with
      | some (16, i), [] => some (.bvar i.val)
      | some (17, 0), [x] => (levelAt table k x).map .sort
      | some (18, 0), [x, y] => (refAt slot former table x).bind fun s => (levelsAt table k y).map (.const s)
      | some (19, 0), [x, y] => (next x).bind fun a => (next y).map (.app a)
      | some (21, 0), [x, y] => (next x).bind fun a => (next y).map (.pi a)
      | _, _ => none
    | _ => none

theorem refAt_reads (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (logged : Logged arena log table) {ids : Assignment} {former n i : Nat}
    (decoded : refAt (fun i => ids.slot (arena i).toList) former table n = some i) :
    Ref log ids (arena former).toList (arena n).toList i := by
  rw [refAt] at decoded
  split at decoded
  case h_2 => cases decoded
  case h_1 h xs found =>
    have opened := logged n _ found
    split at decoded
    · next head =>
      cases decoded
      rw [List.map_cons, List.map_nil, scalar_tag replay 60 head rfl] at opened
      exact .inl ⟨opened, rfl⟩
    · split at decoded
      · next other =>
        cases decoded
        refine .inr ⟨?_, rfl⟩
        rw [K.Expressions.blocks_of_absorb good opened, List.map_cons, List.headD_cons]
        exact notRelative_tag replay other
      · cases decoded

theorem typeAt_reads (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (logged : Logged arena log table) (traced : Traced arena log table)
    {ids : Assignment} {former k n : Nat} {e : VLean.Expr}
    (decoded : typeAt (fun i => ids.slot (arena i).toList) former table k n = some e) :
    Family.Relative.Reads log (Ref log ids (arena former).toList) (arena n).toList e := by
  induction k generalizing n e with
  | zero => simp [typeAt] at decoded
  | succ k ih =>
    rw [typeAt] at decoded
    split at decoded
    case h_2 => cases decoded
    case h_1 h xs found =>
      have opened := logged n _ found
      split at decoded
      all_goals try cases decoded
      · next i head =>
        rw [List.map_cons, scalar_tag replay 16 head rfl] at opened
        exact .bvar opened
      · next x head =>
        rw [List.map_cons, scalar_tag replay 17 head rfl] at opened
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp decoded
        rw [← (levelAt_reads replay traced hu).eq]
        exact .sort opened
      · next x y head =>
        rw [List.map_cons, scalar_tag replay 18 head rfl] at opened
        obtain ⟨s, hs, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp rest
        rw [← levelsAt_reads replay traced hus]
        exact .const opened (refAt_reads replay good logged hs)
      · next x y head =>
        rw [List.map_cons, scalar_tag replay 19 head rfl] at opened
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        exact .app opened (ih ha) (ih hb)
      · next x y head =>
        rw [List.map_cons, scalar_tag replay 21 head rfl] at opened
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        exact .pi opened (ih ha) (ih hb)

end VLean.EndToEnd.ReservedNames
