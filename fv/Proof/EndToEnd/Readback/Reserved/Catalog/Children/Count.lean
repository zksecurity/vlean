import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Catalog.Read.Check
import Proof.K.History.Evidence.Fields

/-! The constructor count of the first former under a setup root.

The interface root lists the members of a block in order. When the first item
has the coordinates of the first former, its interface header holds the
number of constructors. The address of this former opens to no other
interface, so the count of any reading agrees. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames.Catalog.Read
open Swirl K J0
open K.Expressions (blocks_of_absorb)
open K.History (Assignment IndAt)

/-- The constructor count in the interface header of an inductive type. -/
def typeCount (next : Next) (info : Nat) : Option Nat :=
  match inputs next info with
  | some (header :: _) =>
    match word header with
    | some [tag, _, _, _, count, _, _, _] => if tag = 68 then some count.val else none
    | _ => none
  | _ => none

/-- The constructor count of the first former under a bound root. The first
item of the interface root must have the coordinates of this former. -/
def constructorCount (next : Next) (bound : Nat) : Option Nat :=
  match inputs next bound with
  | some [_, _, root] =>
    match inputs next root with
    | some (_ :: item :: _) =>
      match inputs next item with
      | some [header, info] =>
        if word header = some [59, 0, 0, 0, 0, 0, 0, 0] then typeCount next info else none
      | _ => none
    | _ => none
  | _ => none

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
local notation "d" n => Vector.toList (arena n)

private theorem typeCount_eq (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {info n u np ni nc rf : _} {rest : List J0.Digest} (found : typeCount generated info = some n)
    (opened : Absorb log J0.zero ([68, u, np, ni, nc, rf, 0, 0] :: rest) (d info)) : nc.val = n := by
  unfold typeCount at found
  split at found
  · rename_i header tail record
    split at found
    · rename_i at_
      split at found
      · cases found
        have eq := (blocks_of_absorb good opened).symm.trans (inputs_blocks replay good record)
        rw [List.map_cons, word_eq replay at_] at eq
        simp only [List.cons.injEq] at eq
        exact congrArg Fin.val eq.1.2.2.2.2.1
      · cases found
    · cases found
  · cases found

/-- The recorded constructor count of the first former under a setup root is
the count that the setup lists there. -/
theorem constructorCount_eq (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {bound n i p a c flag : Nat} (found : constructorCount generated bound = some n)
    (former : Absorb log J0.zero [address![54, 0, 0, 0], d bound] (ids.address i))
    (fields : IndAt ids log i p a c flag) : c = n := by
  obtain ⟨np, ni, nc, rf, ⟨info, exposed, u, rest, opened⟩, _, _, rfl, _⟩ := fields
  obtain ⟨⟨role, member, ordinal⟩, block, interfaces, bound', _, _, items, address, hashed, fold,
    x, among, at_, rfl⟩ := exposed
  have eq := (blocks_of_absorb good former).symm.trans (blocks_of_absorb good address)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := eq
  unfold constructorCount at found
  split at found
  · rename_i family
    split at found
    · rename_i table
      split at found
      · rename_i entry
        split at found
        · rename_i head
          have eq := (blocks_of_absorb good hashed).symm.trans (inputs_blocks replay good family)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
          obtain ⟨_, _, rfl⟩ := eq
          have eq := (blocks_of_absorb good fold.chain).symm.trans (inputs_blocks replay good table)
          rcases items with _ | ⟨y, items⟩
          · cases among
          simp only [List.map_cons, List.cons.injEq] at eq
          have first := fold.opens y List.mem_cons_self
          rw [K.Slot.FamilyIds.Item.Opens, eq.2.1] at first
          have eq := (blocks_of_absorb good first).symm.trans
            (inputs_blocks replay good entry)
          rw [List.map_cons, List.map_cons, List.map_nil, word_eq replay head] at eq
          simp only [List.cons.injEq, and_true, true_and] at eq
          obtain ⟨⟨r, m, o⟩, info⟩ := eq
          obtain rfl := fold.unique among List.mem_cons_self
            (at_.trans (Prod.ext r (Prod.ext m o)).symm)
          rw [info] at opened
          exact typeCount_eq replay good found opened
        · cases found
      · cases found
    · cases found
  · cases found

end VLean.EndToEnd.ReservedNames.Catalog.Read
