import Proof.K.Nested.HeaderRest.Selection

/-! The remaining header tables of a nested public block.

`Header` recovers the members and the recursors. This family recovers the
tables 4 to 13 and the generator header, from the same header row.

| bus | relation | read theorem |
| --- | --- | --- |
| 224 | `NpGenHdr` | `genHdr_read`, `genHdr_facts` |
| 230, 231 | `NpSlot`, `NpIh` | `Recovers.slot_read`, `Recovers.ih_read` |
| 232, 233 | `NpCls`, `NpClsCtor` | `Recovers.cls_read`, `Recovers.clsCtor_read` |
| 234, 235 | `NpGenCtor`, `NpKind` | `Recovers.genCtor_read`, `Recovers.kind_read` |
| 236, 237 | `NpTbl`, `NpTblBody` | `Recovers.tbl_read`, `Recovers.body_read` |
| 238 | `NpAux` | `Recovers.aux_read`, `aux_facts` |

The rule table of an auxiliary (13, bus 239) has no entry of its own. The
clause `AuxFacts.recursor` states what its rows check for every rule.

These parts of the consumer predicates are not checked by a header row, and
stay premises: the minor slot that a generated constructor names, the field
classification of bus 355, the former holes and the class openers, and the
universe scope of the stored constructor types. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.HeaderRest
open Swirl Expressions Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Header (hdr)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}

/-- A header read determines its row and all its ordered tables. -/
theorem tables_of_read (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f : F} {rest : List F}
    (sent : ((222, b :: f :: rest), (1 : F)) ∈ events) :
    ∃ j r H T, Header.Row key params pvs traces events hdr j r ∧ cell r.cur 56 = b ∧ cell r.cur 80 = f ∧
      Header.Recovers key params pvs traces events r H ∧ Recovers key params pvs traces events r T ∧
      ∀ {j' r' H' T'}, Header.Row key params pvs traces events hdr j' r' → cell r'.cur 80 = f →
        Header.Recovers key params pvs traces events r' H' → Recovers key params pvs traces events r' T' →
        j' = j ∧ r' = r ∧ H' = H ∧ T' = T := by
  obtain ⟨j, r, H, row, block, first, base, once⟩ := Header.tables_of_read batch (base_check checked) sent
  obtain ⟨T, tables⟩ := tables_of_header batch checked row
  refine ⟨j, r, H, T, row, block, first, base, tables, ?_⟩
  intro j' r' H' T' row' first' base' tables'
  obtain ⟨rfl, rfl, rfl⟩ := once row' first' base'
  exact ⟨rfl, rfl, rfl, tables'.unique tables batch checked⟩

/-- At the key of a header read, the public block and the witness of the
tables satisfy the entry predicates of the view and recursor families. The
names, the K flags and the declared constructor types come from other
tables, so they are arbitrary here. -/
theorem entries_of_read (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (take : ArrayOps.checkTake key = true)
    (concat : Judgment.Stuck.checkConcat key = true) (get : Arrays.checkGet key = true)
    (checks : LevelChecks key) (inventory : checkLevelParams key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (reader' : d.readLevel = Levels.read traces)
    {b f : F} {rest : List F} (sent : ((222, b :: f :: rest), (1 : F)) ∈ events) :
    ∃ j r H T, Header.Row key params pvs traces events hdr j r ∧
      Header.Recovers key params pvs traces events r H ∧ Recovers key params pvs traces events r T ∧
      Tables.EntriesUnique events b f ∧
      ∀ (names : Nat → ConLeche.Name) (isK : Nat → Bool) (decl : Nat → List ConLeche.Name × ConLeche.Expr),
        let p := H.publicBlock d traces r names isK
        let w := T.witness H d traces r p decl
        View.BlockTables events d traces b f p w ∧ Recursor.EntryReads events d traces b f p w := by
  obtain ⟨j, r, H, T, row, rfl, rfl, base, tables, _⟩ := tables_of_read store.batch checked sent
  refine ⟨j, r, H, T, row, base, tables, entriesUnique store.batch checked _ _, fun names isK decl => ?_⟩
  have rep := witness_represents d traces r H T (H.publicBlock d traces r names isK) decl
  exact ⟨Header.blockTables store.batch (base_check checked) row base
      (Header.publicBlock_represents names isK store (base_check checked) get reader row base rep.gtys),
    entryReads names isK store checked take concat get checks inventory reader reader' row base tables rep⟩

end VLean.K.Nested.HeaderRest
