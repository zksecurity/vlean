import Proof.K.Family.Assembly.Rows

/-! What the key of a sealed block says about its decoded block: the arrays
list the slots of the members, the universe array is that of the block, and
the recorded counts are those of the members.

The count premises of the constructor rule speak about messages of the batch.
A slot record of a recursor is the record that the row of its member reads,
because the slot reader is injective and the slot store has one record for
each identifier. A `FamilyTarget` message with the key of the block comes from
the row that the seal lists at its index (`Decoded.target_of_request`). -/

set_option autoImplicit false
namespace VLean.K.Family.Assembly
open Swirl Core Core.Families
open Expressions hiding childDifference
open Seal (Row)
open Member (Support)
open Family.Recursive (Keyed SameHeads)
open Constructor (CountsUniverses CountsIndices)
open Decoded (block member layout)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry}
  {e : Seal.Entry} {i j : Nat}

/-- Constants of the same slots, listed over the same members. -/
theorem sameHeads {α : Type} {f g : α → VLean.Expr} {xs : List α}
    (same : ∀ x ∈ xs, Recursive.SameHead (f x) (g x)) : SameHeads (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (same x (List.mem_cons_self ..)) (ih fun y mem => same y (List.mem_cons_of_mem _ mem))

/-- The arrays 19, 77 and 84 of the seal describe the decoded block. -/
theorem keyed (sup : Support key params pvs heights traces events d)
    (checked : Member.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) :
    Keyed d traces (block d traces labels r es) (cell r.cur 19) (cell r.cur 77)
      (cell r.cur 84) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Decoded.reads_types (labels := labels) sealed, blockHeads]
    exact sameHeads fun m _ => ⟨_, _, _, rfl, rfl⟩
  · rw [Decoded.recursors_read (labels := labels) sealed]
    exact sameHeads fun m _ => ⟨_, _, _, rfl, rfl⟩
  · obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil es sealed.flags.nonempty
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    rw [← (Decoded.shared_at sealed.rows at_).universes]
    exact Member.universes_read sup
      (Decoded.active checked sup.tele.store.batch (sealed.rows.entry at_).1)
      (Decoded.reads_block sealed at_)

/-- Every slot record of a recursor of the block has its universe count. -/
theorem countsUniverses (sup : Support key params pvs heights traces events d)
    (injective : Function.Injective d.slot)
    (sealed : Seal.Block key params pvs d traces events r es) :
    CountsUniverses d events (block d traces labels r es) := by
  intro id kind arity rest sent m mem same
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨e, at_, rfl⟩ := Decoded.entry_of_member found
  obtain rfl : id = cell e.row.2.cur 233 := injective same
  have batch := sup.tele.store.batch
  obtain ⟨_, balance, ext⟩ := batch.balance
  have record := (sealed.rows.entry at_).1.active.record (bus := 7) (start := 233) (width := 24)
    (by decide)
  have fields := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide : 7 ∈ _) sent record
  have count : arity = cell e.row.2.cur 235 := (List.cons.inj (List.cons.inj fields).2).1
  rw [count]
  exact (Decoded.recursor_universes (labels := labels) sup sealed at_).symm

/-- Every `FamilyTarget` message with the key of the block has the index count
of the member at its index. -/
theorem countsIndices (sup : Support key params pvs heights traces events d)
    (sealChecked : Seal.checkInventory key = true) (checked : Member.checkInventory key = true)
    (applied : Decoded.checkApplied key = true)
    (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) :
    CountsIndices events (block d traces labels r es) (cell r.cur 19) (cell r.cur 77)
      (cell r.cur 53) (cell r.cur 84) (cell r.cur 60) (cell r.cur 46) := by
  intro t head motive appliedRec nidx sent m at_
  obtain ⟨e, target⟩ := Decoded.target_of_request (labels := labels)
    (rest := fun _ k => Constructor.layout d traces k.2 [] [])
    sup sealChecked checked applied row sealed sent
  obtain rfl := Option.some.inj ((Decoded.member_at (labels := labels) target.entry).symm.trans at_)
  exact target.numIndices.symm

/-- The index count 114 of a member row is that of its member. -/
theorem numIndices_read (sup : Support key params pvs heights traces events d)
    (checked : Member.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e) :
    (cell e.row.2.cur 114).val = (member d traces labels e).numIndices :=
  ((Decoded.active checked sup.tele.store.batch (sealed.rows.entry at_).1).arrayLength
    sup.tele.store (start := 110) (by decide)).1.symm

/-! ### Annotations -/

/-- The telescope that a member row opens itself has rank at most `ready`, so
the premise about all telescopes up to that rank covers its domains. -/
theorem knownDomains {annotations : Nat → Option Nat}
    (sup : Support key params pvs heights traces events d)
    (checked : Member.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es)
    (annotated : Constructor.Annotated params traces events d annotations (cell r.cur 74).val)
    (mem : e ∈ es) : Member.KnownDomains params traces events d annotations e.row.2 := by
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  have live := Decoded.active checked sup.tele.store.batch (sealed.rows.entry at_).1
  have sent := live.request (bus := 76)
    (message := [.cur 354, .cur 22, .cur 341, .lit 0, .add (.lit 1) (.cur 223), .cur 79, .cur 69,
      .cur 363, .cur 393]) (by decide)
  have rank := Member.telescope_ready sup live
  rw [(Decoded.shared_at sealed.rows at_).ready] at rank
  rw [Member.KnownDomains, ← Member.shared_length sup live]
  exact annotated sent rank

end VLean.K.Family.Assembly
