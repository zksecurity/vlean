import Proof.J0.AddressHeader
import Proof.K.Point.History

/-! The positions of the constants of a public block, and their addresses.

A package address opens to the tag 54, a role, two indices and one more digest.
In a log without collisions an address has one opening. So the addresses of two
constants at different positions differ, and an injective function gives them
different indices. No comparison of slot numbers is necessary. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Distinct
open Swirl J0 Expressions ExportCore Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open private preimages_eq from Proof.K.Point.Opening

/-! ## Positions -/

/-- The role and the two indices of a position. -/
def code : Position → Nat × Nat × Nat
  | .former i => (0, i, 0)
  | .ctor i n => (1, i, n)
  | .recursor i => (2, i, 0)

theorem code_injective : Function.Injective code := by
  intro x y same
  cases x <;> cases y <;> simp_all [code]

/-- The constants of a public block with their positions. The recursors of the
auxiliary types follow the recursors of the members. -/
def placements (p : PublicBlock) : List (Constant × Position) :=
  p.original.entries.map (fun e => (e.constant, e.position)) ++
    p.auxiliary.zipIdx.map fun (a, i) => (a.constant, .recursor (p.original.members.length + i))

theorem placements_constants (p : PublicBlock) : (placements p).map Prod.fst = p.constants := by
  have aux : p.auxiliary.zipIdx.map (fun x => x.1.constant) = p.auxiliary.map (·.constant) := by
    rw [← Function.comp_def (fun a : RecursorRecord => a.constant) Prod.fst, ← List.map_map, List.zipIdx_map_fst]
  simp only [placements, PublicBlock.constants, List.map_append, List.map_map, Function.comp_def, aux]

private theorem indexed_nodup {α β : Type} (l : List α) {f : Nat → β} (inj : Function.Injective f) :
    (l.zipIdx.map fun x => f x.2).Nodup := by
  rw [← Function.comp_def f Prod.snd, ← List.map_map, List.zipIdx_map_snd]
  exact List.Nodup.map inj (List.nodup_range' ..)

/-- No two constants of a block have the same position. -/
theorem positions_nodup (p : PublicBlock) : ((placements p).map Prod.snd).Nodup := by
  have formers := indexed_nodup p.original.members (f := Position.former) fun _ _ h => Position.former.inj h
  have recursors := indexed_nodup p.original.members (f := Position.recursor) fun _ _ h => Position.recursor.inj h
  have auxiliary := indexed_nodup p.auxiliary (f := fun i => Position.recursor (p.original.members.length + i))
    fun _ _ h => Nat.add_left_cancel (Position.recursor.inj h)
  have constructors : (p.original.members.zipIdx.flatMap fun x =>
      x.1.ctors.zipIdx.map fun y => Position.ctor x.2 y.2).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun x _ => indexed_nodup _ fun _ _ h => (Position.ctor.inj h).2, ?_⟩
    have order : (p.original.members.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    refine (List.pairwise_map.mp order).imp fun {x y} ne q left right => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp left
    obtain ⟨_, _, same⟩ := List.mem_map.mp right
    exact ne (Position.ctor.inj same).1.symm
  simp only [placements, Block.entries, Block.formers, Block.constructors, Block.recursors, List.map_append,
    List.map_map, List.map_flatMap, Function.comp_def]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨formers, constructors, ?_⟩,
    recursors, ?_⟩, auxiliary, ?_⟩
  · intro x hx y hy same
    subst same
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_, _, same⟩ := List.mem_map.mp hy
    cases same
  · intro x hx y hy same
    subst same
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, _, same⟩ := List.mem_map.mp hx
      cases same
    · obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨_, _, same⟩ := List.mem_map.mp hx
      cases same
  · intro x hx y hy same
    subst same
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨_, _, same⟩ := List.mem_map.mp hx
        cases same
      · obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨_, _, same⟩ := List.mem_map.mp hx
        cases same
    · obtain ⟨⟨m, i⟩, mem, same⟩ := List.mem_map.mp hx
      have below := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp mem)).1
      have := Position.recursor.inj same
      simp only at below this
      omega

/-! ## Addresses -/

/-- The address opens to the block tag, this role and these two indices. -/
def Opens (log : Log) (role i n : F) (address : Digest) : Prop :=
  ∃ bound, Absorb log zero [address![54, role, i, n], bound] address

theorem Opens.unique {log : Log} {role i n role' i' n' : F} {address : Digest} (good : ¬Bad log)
    (left : Opens log role i n address) (right : Opens log role' i' n' address) :
    role = role' ∧ i = i' ∧ n = n' := by
  obtain ⟨_, left⟩ := left
  obtain ⟨_, right⟩ := right
  have same := preimages_eq good left right
  simp only [List.cons.injEq, and_true, true_and] at same
  exact same.1

/-- The declaration index is the index of an address that opens to this position.
The indices of the position are below the field order. -/
def Located (log : Log) (slot : Digest → Nat) (index : Nat) (q : Position) : Prop :=
  (code q).2.1 < 2013265921 ∧ (code q).2.2 < 2013265921 ∧ ∃ address, index = slot address ∧
    Opens log (ofNat (code q).1) (ofNat (code q).2.1) (ofNat (code q).2.2) address

private theorem ofNat_inj {x y : Nat} (hx : x < 2013265921) (hy : y < 2013265921) (same : ofNat x = ofNat y) :
    x = y := by
  have := congrArg Fin.val same
  simp only [ofNat, Fin.val_ofNat] at this
  omega

/-- An index has one position. -/
theorem Located.unique {log : Log} {slot : Digest → Nat} (good : ¬Bad log) (inj : Function.Injective slot)
    {index : Nat} {q q' : Position} (left : Located log slot index q) (right : Located log slot index q') :
    q = q' := by
  obtain ⟨li, ln, a, rfl, left⟩ := left
  obtain ⟨ri, rn, a', same, right⟩ := right
  obtain rfl := inj same
  obtain ⟨role, i, n⟩ := left.unique good right
  have role_lt : ∀ q, (code q).1 < 2013265921 := by intro q; cases q <;> simp [code]
  exact code_injective (Prod.ext (ofNat_inj (role_lt q) (role_lt q') role)
    (Prod.ext (ofNat_inj li ri i) (ofNat_inj ln rn n)))

/-- The constants of a block have distinct indices when each index has an address
of the position of its constant. -/
theorem nodup_of_located {log : Log} {slot : Digest → Nat} {p : PublicBlock} (good : ¬Bad log)
    (inj : Function.Injective slot) (located : ∀ x ∈ placements p, Located log slot x.1.index x.2) :
    (p.constants.map (·.index)).Nodup := by
  rw [← placements_constants, List.map_map]
  refine List.pairwise_map.mpr ((List.pairwise_map.mp (positions_nodup p)).imp_of_mem ?_)
  intro x y hx hy ne same
  have at_ := located y hy
  rw [← show x.1.index = y.1.index from same] at at_
  exact ne ((located x hx).unique good inj at_)

/-- The same addresses are the evidence that a history records for the block. -/
theorem bound_of_located {log : Log} {refs : References} {p : PublicBlock}
    (located : ∀ x ∈ placements p, Located log refs.slot x.1.index x.2) :
    Point.BoundDeclaration log refs (.nested p) := by
  constructor
  · intro e mem
    obtain ⟨_, _, address, index, bound, opened⟩ :=
      located _ (List.mem_append_left _ (List.mem_map_of_mem mem))
    have role : Point.familyRole e = ofNat (code e.position).1 := by
      unfold Point.familyRole
      cases e.position <;> rfl
    exact ⟨address, index, _, _, role ▸ opened⟩
  · intro a mem
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨_, _, address, index, bound, opened⟩ := located _ (List.mem_append_right _
      (List.mem_map_of_mem ((List.mem_zipIdx_iff_getElem? (x := (a, i))).mpr at_)))
    exact ⟨address, index, _, _, opened⟩

#print axioms positions_nodup
#print axioms nodup_of_located
#print axioms bound_of_located

end VLean.K.Nested.Formation.Distinct
