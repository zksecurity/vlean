import Proof.K.Family.Singleton.Elimination

/-! The only member of a sealed block. `Member.single_member` applies to its
row, because the seal concatenates the parameters, the one motive and the minor
premises into the prefix and orders them. The opening and the recursor shape
are restated at the columns of the seal, at which the constructor relations and
the elimination conditions hold too. -/

set_option autoImplicit false
namespace VLean.K.Family.Singleton
open Swirl Core Core.Families
open Expressions hiding childDifference
open Seal (Row)
open Member (Support KnownDomains)
open Decoded (block member)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {e : Seal.Entry} {j : Nat}
  {annotations : Nat → Option Nat} {roles : Roles} {before : Context}

section
variable (sup : Support key params pvs heights traces events d)
  (checked : Member.checkInventory key = true) (row : Row key params pvs traces events Seal.group j r)
  (sealed : Seal.Block key params pvs d traces events r [e])
include sup checked row sealed

/-- The opening of the type and the shape of the recursor, at the parameters 53,
the prefix 60 and the level 29 of the seal and the motive 166 of the member. -/
theorem shape (known : KnownDomains params traces events d annotations e.row.2)
    (formers : Point.Below key params pvs traces events (d.reading traces)
      (withTypes before (block d traces labels r [e]) roles (block d traces labels r [e]).formers)
      ((cell r.cur 74).val + 1))
    (entries : Point.Below key params pvs traces events (d.reading traces)
      (withTypes before (block d traces labels r [e]) roles (block d traces labels r [e]).entries)
      (cell r.cur 90).val) :
    ∃ (result : Level) (indices paramDomains indexDomains : List VLean.Expr)
      (motiveDepth majorDepth : Nat) (shifted terminal motiveType : VLean.Expr),
      let b := block d traces labels r [e]
      let m := member d traces labels e
      let ps := Arrays.readArray d traces (cell r.cur 53)
      let motive := VLean.Expr.fvar motiveDepth motiveType
      let majorType := apps (recursiveFamily b m) (ps ++ indices)
      readExpr d traces (cell e.row.2.cur 166) = motive ∧
      Arrays.readArray d traces (cell r.cur 60) = ps ++ motive :: minors d traces e ∧
      IndexedFormerOpening annotations (withTypes before b roles b.formers) b m ps indices
        paramDomains indexDomains shifted terminal result (d.readLevel (cell r.cur 29)) ∧
      IndexedRecursorShape (withTypes before b roles b.entries) b m
        (ps ++ motive :: minors d traces e) indices motive (.fvar majorDepth majorType) majorType
        motiveType := by
  have at_ : [e][0]? = some e := rfl
  have same := Decoded.shared_at sealed.rows at_
  have order := (Decoded.prefix_order sup row).last
  rw [motives_single sealed, minors_single sealed] at order
  obtain ⟨result, level, ps, indices, paramDomains, indexDomains, motiveDepth, majorDepth, shifted,
    terminal, motiveType, rfl, motive, rfl, opening, recursor⟩ :=
    Member.single_member (annotations := annotations) (roles := roles) (before := before)
      (minors := minors d traces e) sup
      (Decoded.active checked sup.tele.store.batch (sealed.rows.entry at_).1)
      (Decoded.reads_block (labels := labels) sealed at_)
      (Decoded.reads_member (labels := labels) sealed.rows at_) rfl
      (by rw [same.prefixVars, same.params]; exact prefix_single sup row sealed)
      (by rw [same.params]; exact order) known
      (by rw [Member.FormerBelow, same.ready]; exact formers)
      (by rw [Member.RecursorBelow, same.rank]; exact entries)
  rw [same.params, same.level] at opening
  rw [same.params] at recursor
  exact ⟨result, indices, paramDomains, indexDomains, motiveDepth, majorDepth, shifted, terminal,
    motiveType, motive.symm, by rw [motive]; exact prefix_single sup row sealed, opening, recursor⟩

end

/-- The seal's recursive flag is a bit. -/
theorem recursive_bit (row : Row key params pvs traces events Seal.group j r) :
    cell r.cur 120 = 0 ∨ cell r.cur 120 = 1 := by
  have zero := row.active.poly (e := .mul (.cur 120) (.add (.lit (-1)) (.cur 120))) (by decide)
  simp only [total] at zero
  exact ((babyBear_mul_eq_zero _ _).mp zero).imp_right fun h => by grind

/-- Every type of the block is closed at the universe count of its entry,
because the block's entries are stored in the slot table. -/
theorem types_closed {es : List Seal.Entry} (sup : Support key params pvs heights traces events d)
    (slots : Slot.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) :
    ∀ x ∈ (block d traces labels r es).entries, Closed x.universes x.constant.type := by
  intro x mem
  obtain ⟨s, universes, type, value, ax, tail, sent, _, arity, same⟩ := Decoded.stored sup sealed mem
  have store := sup.tele.store
  obtain ⟨_, balance, boundary⟩ := store.batch.balance
  rw [arity, same]
  exact (Slot.closure_of_lookup (Generated.decodeCheckedKernel_iff.mp store.batch.decoded).1 slots
    store.batch.evaluation balance boundary store.batch.bounds sent).1.closed
      (store.batch.slotReading store.expressions store.agrees) rfl

end VLean.K.Family.Singleton
