import Proof.K.Nested.Header.Block

/-! The header tables of a nested public block.

A unit read of the scalar header (bus 222) at a block and first rank has
one header row behind it. This row has one pair of ordered tables: the
members with their constructors and the recursors with their rules. Every
unit read on buses 226 to 229 at the same key is the entry at its index.

The tables 4 to 13 of the contract (slots, classes, kinds, translation
tables, auxiliary rows) are not covered here. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.Header
open Swirl Expressions Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}

/-- A header read determines its row and its tables. -/
theorem tables_of_read (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f : F} {rest : List F}
    (sent : ((222, b :: f :: rest), (1 : F)) ∈ events) :
    ∃ j r T, Row key params pvs traces events hdr j r ∧ cell r.cur 56 = b ∧ cell r.cur 80 = f ∧
      Recovers key params pvs traces events r T ∧
      ∀ {j' r' T'}, Row key params pvs traces events hdr j' r' → cell r'.cur 80 = f →
        Recovers key params pvs traces events r' T' → j' = j ∧ r' = r ∧ T' = T := by
  obtain ⟨m, among, j, r, row, msg⟩ :=
    row_of_request batch checked (members := bus222) (by simp [buses]) (by decide) sent
  simp only [bus222, List.mem_singleton] at among
  subst among
  simp only [hdr, member, List.map_cons, total, List.cons.injEq] at msg
  obtain ⟨T, tables⟩ := tables_of_header batch checked row
  refine ⟨j, r, T, row, msg.1, msg.2.1, tables, ?_⟩
  intro j' r' T' row' first tables'
  have same := hdr_unique batch checked row' row (first.trans msg.2.1.symm)
  subst same
  have frame := row'.frame_eq row
  subst frame
  exact ⟨rfl, rfl, tables'.unique tables batch checked⟩

/-- At the key of a header read the view rules read the public block that
the tables determine. The names, the K flags and the generated types come
from other tables. -/
theorem blockTables_of_read (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) {b f : F} {rest : List F}
    (sent : ((222, b :: f :: rest), (1 : F)) ∈ events) :
    ∃ j r T, Row key params pvs traces events hdr j r ∧ Recovers key params pvs traces events r T ∧
      ∀ (names : Nat → ConLeche.Name) (isK : Nat → Bool) (w : RelaxedWitness),
        (w.gtys = T.recs.map fun x => encode
          (recursorFormals (T.publicBlock d traces r names isK).original) (readExpr d traces x.gty)) →
        View.BlockTables events d traces b f (T.publicBlock d traces r names isK) w := by
  obtain ⟨j, r, T, row, block, first, tables, _⟩ := tables_of_read store.batch checked sent
  refine ⟨j, r, T, row, tables, fun names isK w gtys => ?_⟩
  rw [← block, ← first]
  exact blockTables store.batch checked row tables
    (publicBlock_represents names isK store checked get reader row tables gtys)

end VLean.K.Nested.Header
