import Proof.EndToEnd.Selection.Nested.Retention
import Proof.EndToEnd.Selection.Nested.Funding
import Proof.EndToEnd.Selection.Nested.Paid

/-! A sufficient subset of the literal funding facts for nested replay.
This concerns which facts the replay uses. It leaves the production inventory,
the ranked type premises and the full history checks unchanged. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Swirl K.History

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {bound : List J0.Digest}

/-- A natural request funds Nat. For strings the two conversions suffice. -/
structure LiteralRows (key : OracleCircuit) (params : Array F) (log : J0.Log) : Prop where
  nat : ∀ {b : Batch key params log} {block first id : F},
    ((248, [block, first, 0, id]), (1 : F)) ∈ b.events → Funded params b.events first 528 0
  str : ∀ {b : Batch key params log} {block first id : F},
    ((248, [block, first, 1, id]), (1 : F)) ∈ b.events →
      Funded params b.events first 720 0 ∧ Funded params b.events first 784 0

/-- The current inventory supplies the three facts. -/
theorem literal_rows (layout : Layout key) (checked : K.Nested.View.checkInventory key = true) :
    LiteralRows key params log where
  nat := fun {b} _ _ _ sent => nat_funded (b := b) layout checked sent
  str := by
    intro b block first id sent
    have funds := string_funded (b := b) layout checked sent
    exact ⟨funds (720,0) (by simp),funds (784,0) (by simp)⟩

/-- Reprove the full replay obligation using just the indicated funding
facts. When the certificate has a string request, the two selected
definitions also account for any natural literals in its terms. -/
theorem replay_of_literal_rows (env : SelectionSetup key params log ids)
    (logged : K.AxiomSets.SetupLogged params log) (rows : LiteralRows key params log) :
    NestedReplay key params log ids bound := by
  intro ds Ξ kept Δ p src full selected mem from_ past fresh terms
  obtain ⟨_, prior, Ω, inc, old, inputs, origin⟩ := from_
  cases origin with
  | @nested limit n j r H front row base cert rank facts =>
    have ready := past (.nested row base)
    by_cases str : ∃ id, ((248, [cell r.cur 56, cell r.cur 80, 1, id]), (1 : F)) ∈ src.events
    · obtain ⟨id,sent⟩ := str
      obtain ⟨list,nat⟩ := rows.str (b := src) sent
      obtain ⟨_,ol⟩ := list.typed env logged full selected inc front cert rank ready
      obtain ⟨_,onat⟩ := nat.typed env logged full selected inc front cert rank ready
      have pins := selected_pins env full selected
      exact replay_of_conversions env full selected mem fresh terms
        ⟨_,(pins_in_history selected.admitted).2 _ (pins.ofList ol)⟩
        ⟨_,(pins_in_history selected.admitted).2 _ (pins.charOfNat onat)⟩
    · obtain ⟨types,rules⟩ := safe_of_requests (b := src) (ids := ids) (Δ := Δ)
        env.layout env.setup env.rules.packages row base
        (fun _ sent => nat_paid env logged full selected inc front cert rank ready
          (rows.nat (b := src) sent))
        (fun id sent => (str ⟨id,sent⟩).elim)
      exact replay_of_safe env full selected mem fresh terms types rules

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.literal_rows
#print axioms VLean.EndToEnd.Selection.Nested.replay_of_literal_rows
