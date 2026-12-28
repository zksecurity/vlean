import Proof.EndToEnd.Readback.Reserved.Catalog
import Proof.EndToEnd.Readback.Reserved.Records.Family

/-! Read the declaration types of the catalog families from the setup graph.

`termAt` decodes a type node directly to the reference term of its record. It
extends `typeAt` in two ways. A reference may name a member with any address
header, for example `Nat.succ`, and a natural literal with an inline payload
has a value. The names come from the catalog table, so each decoding is a
closed computation, and `termAt_reads` transfers it to every assignment that
gives these names. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Core.Admission
open K.History (Assignment)
open Pins (Table Traced levelAt levelsAt levelAt_reads levelsAt_reads)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {table : Table}

/-- The names of the address nodes that a declaration type can mention. -/
def names : List (Nat × ConLeche.Name) := dependencies ++ extra

theorem Named.label {ids : Assignment} (named : Named arena log ids) {n : Nat} {name : ConLeche.Name}
    (found : names.lookup n = some name) : ids.name (ids.slot (arena n).toList) = name := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
  have mem : (n, name) ∈ names := by rw [eq]; simp
  exact (List.mem_append.mp mem).elim (named.basic n name) (named.added n name)

/-- The node of a reference: the former for the local reference of the block. -/
def refNode (former : Nat) (table : Table) (n : Nat) : Option Nat :=
  match table.lookup n with
  | some (h :: xs) =>
    match SetupData.literals[h]? with
    | some v =>
      if v[0] = 60 then
        if v.toList = [60, 0, 0, 0, 0, 0, 0, 0] ∧ xs = [] then some former else none
      else some n
    | none => none
  | _ => none

theorem refNode_reads (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (logged : Logged arena log table) {ids : Assignment} {former n i : Nat}
    (decoded : refNode former table n = some i) :
    Ref log ids (arena former).toList (arena n).toList (ids.slot (arena i).toList) := by
  rw [refNode] at decoded
  split at decoded
  case h_2 => cases decoded
  case h_1 h xs found =>
    have opened := logged n _ found
    split at decoded
    case h_2 => cases decoded
    case h_1 v literal =>
      rw [List.map_cons, replay.literal h v literal] at opened
      split at decoded
      case isTrue =>
        split at decoded
        case isFalse => cases decoded
        case isTrue shape =>
          cases decoded
          rw [shape.1, shape.2] at opened
          exact .inl ⟨opened, rfl⟩
      case isFalse other =>
        cases decoded
        refine .inr ⟨?_, rfl⟩
        rw [K.Expressions.blocks_of_absorb good opened, List.headD_cons]
        intro bad
        apply other
        rw [List.head?_eq_getElem?] at bad
        simpa using bad

/-- The value of a natural literal whose digits all lie in its header block. -/
def natAt (h : Nat) : Option Nat :=
  (SetupData.literals[h]?).bind fun v =>
    if v[0] = 24 then
      some (Core.Arithmetic.decode (Literals.natDigits (Literals.payload v[1] [v.toList])))
    else none

theorem natAt_reads (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {h n : Nat} {slot : J0.Digest → Nat → Prop} {d : J0.Digest}
    (decoded : natAt h = some n) (opened : Absorb log J0.zero [(arena h).toList] d) :
    Family.Relative.Reads log slot d (.natLit n) := by
  obtain ⟨v, literal, eq⟩ := Option.bind_eq_some_iff.mp decoded
  split at eq
  case isFalse => cases eq
  case isTrue tag =>
    cases eq
    rw [replay.literal h v literal] at opened
    have value : Literals.natReference log d =
        Core.Arithmetic.decode (Literals.natDigits (Literals.payload v[1] [v.toList])) := by
      rw [Literals.natReference, K.Expressions.blocks_of_absorb good opened]
      have count : (v.toList[1]?).getD 0 = v[1] := by simp
      rw [← count]
      rfl
    have split : v.toList = 24 :: v.toList.tail := by
      rw [← tag]
      apply List.ext_getElem?
      rintro (_ | i) <;> simp
    rw [← value]
    rw [split] at opened
    exact .natLit opened

-- Keep the literal table folded while Lean derives the equations below.
attribute [local irreducible] scalarAt natAt refNode names

def termAt (ps : List ConLeche.Name) (former : Nat) (table : Table) :
    Nat → Nat → Option ConLeche.Expr
  | 0, _ => none
  | k + 1, n =>
    let next := termAt ps former table k
    let read := CoreSoundness.level ⟨fun _ => .anonymous, fun i => ps[i]?.getD .anonymous⟩
    match table.lookup n with
    | some (h :: xs) =>
      match scalarAt h, xs with
      | some (16, i), [] => some (.bvar i.val)
      | some (17, 0), [x] => (levelAt table k x).map fun u => .sort (read u)
      | some (18, 0), [x, y] =>
        (refNode former table x).bind fun i => (names.lookup i).bind fun name =>
          (levelsAt table k y).map fun us => .const name (us.map read)
      | some (19, 0), [x, y] => (next x).bind fun a => (next y).map (.app a)
      | some (21, 0), [x, y] => (next x).bind fun a => (next y).map (.forallE a)
      | _, [] => (natAt h).map fun n => .lit (.natVal n)
      | _, _ => none
    | _ => none

/-- The level reader of a term uses only the names of the parameters. -/
private theorem level_eq (f g : Nat → ConLeche.Name) (ps : Nat → ConLeche.Name) (u : Level) :
    CoreSoundness.level ⟨f, ps⟩ u = CoreSoundness.level ⟨g, ps⟩ u := by
  induction u <;> simp_all [CoreSoundness.level]

set_option maxRecDepth 3000 in
theorem termAt_reads (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (logged : Logged arena log table) (traced : Traced arena log table) {ids : Assignment}
    (named : Named arena log ids) {ps : List ConLeche.Name} {former k n : Nat} {r : ConLeche.Expr}
    (decoded : termAt ps former table k n = some r) :
    ∃ e, Family.Relative.Reads log (Ref log ids (arena former).toList) (arena n).toList e ∧
      Reserved.namedTerm (fun i => some (ids.name i)) ps e = r := by
  induction k generalizing n r with
  | zero => simp [termAt] at decoded
  | succ k ih =>
    rw [termAt] at decoded
    split at decoded
    case h_2 => cases decoded
    case h_1 h xs found =>
      have opened := logged n _ found
      split at decoded
      all_goals try cases decoded
      · next i head =>
        rw [List.map_cons, scalar_tag replay 16 head rfl] at opened
        exact ⟨_, .bvar opened, rfl⟩
      · next x head =>
        rw [List.map_cons, scalar_tag replay 17 head rfl] at opened
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp decoded
        refine ⟨_, .sort opened, ?_⟩
        rw [(levelAt_reads replay traced hu).eq]
        exact congrArg ConLeche.Expr.sort (level_eq _ _ _ u)
      · next x y head =>
        rw [List.map_cons, scalar_tag replay 18 head rfl] at opened
        obtain ⟨i, hi, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨name, label, rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp rest
        refine ⟨_, .const opened (refNode_reads replay good logged hi), ?_⟩
        rw [levelsAt_reads replay traced hus]
        simp only [Reserved.namedTerm, CoreSoundness.term, Option.getD_some, named.label label]
        exact congrArg _ (List.map_congr_left fun u _ => level_eq _ _ _ u)
      · next x y head =>
        rw [List.map_cons, scalar_tag replay 19 head rfl] at opened
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨a', ra, rfl⟩ := ih ha
        obtain ⟨b', rb, rfl⟩ := ih hb
        exact ⟨_, .app opened ra rb, rfl⟩
      · next x y head =>
        rw [List.map_cons, scalar_tag replay 21 head rfl] at opened
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨a', ra, rfl⟩ := ih ha
        obtain ⟨b', rb, rfl⟩ := ih hb
        exact ⟨_, .pi opened ra rb, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp decoded
        exact ⟨_, natAt_reads replay good hv opened, rfl⟩

end VLean.EndToEnd.ReservedNames.Catalog
