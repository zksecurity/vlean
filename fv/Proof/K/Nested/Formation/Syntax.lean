import Proof.K.Nested.Formation.ClassTables.Reads

/-! The stored-term bounds of the block recovered from a header row.

The result is the `bounds` field of `RelaxedCertificate` for
`H.publicBlock d traces r names isK`. Each member, constructor and recursor row
reads the slot of its entry on bus 7 with the universe count and the type of the
entry, and a slot type is closed below its universe count (`slot_closed`). Each
rule row checks the bounds of its right-hand side in its own columns
(`Header.rule_facts`). The recursor and rule tables hold the original and the
auxiliary entries, so both kinds are covered.

The theorems do not assume `Typing.BlockScope`; `formation_syntax` gives its
`bounds` field. They do not use the publication rows. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Syntax
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open ClassTables (Checks slot_closed)
open Header (hdr)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {H : Header.Tables}

/-- The type of a slot lookup has the stored-term bounds at the universe count of the slot. -/
theorem slot_syntax (store : Store key params pvs heights traces events d)
    (slots : Slot.checkInventory key = true) {slot arity type : F} {kind rank : Option F}
    (read : Header.SlotRead events slot kind arity type rank) :
    Syntax arity.val (readExpr d traces type) :=
  have closed := slot_closed store slots read
  ⟨closed.2.1, closed.1, closed.2.2⟩

/-- The universe count of a recursor slot is that of the recursors of the block. -/
theorem recursor_arity (store : Store key params pvs heights traces events d)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (row : Header.Row key params pvs traces events hdr j r) :
    let p := H.publicBlock d traces r names isK
    p.original.large.toNat = (cell r.cur 102).val ∧
      (cell r.cur 102 + cell r.cur 136).val = p.original.numUniverses + p.original.large.toNat := by
  intro p
  have large : p.original.large.toNat = (cell r.cur 102).val := by
    change (cell r.cur 102 != 0).toNat = _
    rcases (Header.header_facts store row).large with zero | one
    · rw [show cell r.cur 102 = 0 from Fin.ext zero]
      rfl
    · rw [show cell r.cur 102 = 1 from Fin.ext one]
      rfl
  have small := row.active.natBound (col := 102) (by decide)
  have small' := row.active.natBound (col := 136) (by decide)
  refine ⟨large, ?_⟩
  change _ = (cell r.cur 136).val + p.original.large.toNat
  rw [large, Fin.val_add]
  omega

private theorem zipWith_mem {α β γ : Type} {f : α → β → γ} {xs : List α} {ys : List β} {z : γ}
    (mem : z ∈ List.zipWith f xs ys) : ∃ (i : Nat) (x : α) (y : β), xs[i]? = some x ∧ z = f x y := by
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨x, y, hx, _, eq⟩ := List.getElem?_zipWith_eq_some.mp at_
  exact ⟨i, x, y, hx, eq.symm⟩

/-- The types of the formers and the constructors of the block are closed and mention
only its universes. -/
theorem formation_syntax (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H) :
    let p := H.publicBlock d traces r names isK
    ∀ e ∈ p.original.formers ++ p.original.constructors,
      Syntax p.original.numUniverses e.constant.type := by
  intro p e mem
  have checked := HeaderRest.base_check checks.header
  change Syntax (cell r.cur 136).val _
  rcases List.mem_append.mp mem with former | constructor_
  · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp former
    obtain ⟨t, x, y, at_, rfl⟩ := zipWith_mem (List.fst_mem_of_mem_zipIdx listed)
    exact slot_syntax store checks.slots
      (Header.member_facts store checked checks.get reader row base at_).slot
  · obtain ⟨⟨m, i⟩, listed, inside⟩ := List.mem_flatMap.mp constructor_
    obtain ⟨⟨k, n⟩, ctor, rfl⟩ := List.mem_map.mp inside
    obtain ⟨t, x, y, at_, rfl⟩ := zipWith_mem (List.fst_mem_of_mem_zipIdx listed)
    obtain ⟨n', z, rule, ctorAt, rfl⟩ := zipWith_mem (List.fst_mem_of_mem_zipIdx ctor)
    exact slot_syntax store checks.slots
      (Header.ctor_facts store.batch checked row base at_ ctorAt).slot

/-- The type and every right-hand side of each recursor, original or auxiliary, are
closed and mention only the universes of the recursors. -/
theorem recursor_syntax (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H) :
    let p := H.publicBlock d traces r names isK
    ∀ x ∈ p.recursors, Syntax (p.original.numUniverses + p.original.large.toNat) x.constant.type ∧
      ∀ rule ∈ x.rules, Syntax (p.original.numUniverses + p.original.large.toNat) rule.rhs := by
  intro p x mem
  have checked := HeaderRest.base_check checks.header
  obtain ⟨large, arity⟩ := recursor_arity (H := H) store names isK row
  rw [Header.publicBlock_recursors names isK store checked checks.get reader row base] at mem
  obtain ⟨y, listed, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp listed
  constructor
  · rw [← arity]
    exact slot_syntax store checks.slots
      (Header.rec_facts store checked checks.get reader row base at_).slot
  · intro rule inside
    obtain ⟨z, ruleListed, rfl⟩ := List.mem_map.mp inside
    obtain ⟨n, ruleAt⟩ := List.mem_iff_getElem?.mp ruleListed
    have closed := (Header.rule_facts store checked row base at_ ruleAt).closed
    rw [← large, Nat.add_comm] at closed
    exact closed

/-- The `bounds` field of `RelaxedCertificate` for the block of a header row. -/
theorem bounds_of_header (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H) :
    let p := H.publicBlock d traces r names isK
    (∀ e ∈ p.original.formers ++ p.original.constructors,
      Syntax p.original.numUniverses e.constant.type) ∧
    ∀ r ∈ p.recursors, Syntax (p.original.numUniverses + p.original.large.toNat) r.constant.type ∧
      ∀ row ∈ r.rules, Syntax (p.original.numUniverses + p.original.large.toNat) row.rhs :=
  ⟨formation_syntax store checks reader names isK row base,
    recursor_syntax store checks reader names isK row base⟩

/-- A unit header read has a header row and tables behind it, and the block of these
tables has the stored-term bounds. -/
theorem bounds_of_read (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) {b f : F} {rest : List F}
    (sent : ((222, b :: f :: rest), (1 : F)) ∈ events) :
    ∃ j r H, Header.Row key params pvs traces events hdr j r ∧ cell r.cur 56 = b ∧ cell r.cur 80 = f ∧
      Header.Recovers key params pvs traces events r H ∧
      ∀ (names : Nat → ConLeche.Name) (isK : Nat → Bool),
        let p := H.publicBlock d traces r names isK
        (∀ e ∈ p.original.formers ++ p.original.constructors,
          Syntax p.original.numUniverses e.constant.type) ∧
        ∀ r ∈ p.recursors, Syntax (p.original.numUniverses + p.original.large.toNat) r.constant.type ∧
          ∀ row ∈ r.rules, Syntax (p.original.numUniverses + p.original.large.toNat) row.rhs := by
  obtain ⟨j, r, H, row, block, first, base, _⟩ :=
    Header.tables_of_read store.batch (HeaderRest.base_check checks.header) sent
  exact ⟨j, r, H, row, block, first, base, fun names isK =>
    bounds_of_header store checks reader names isK row base⟩

end VLean.K.Nested.Formation.Syntax
