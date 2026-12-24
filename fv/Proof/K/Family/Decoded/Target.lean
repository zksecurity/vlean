import Proof.K.Family.Decoded.Mutual

/-! The target of a recursive field is a member of the same block.

A constructor row looks its target up on bus 74 with the block's array of
types, and the message has no rank. The array determines the slot of the
member at each index, and the slot holds the rank of its admission. So the
row that answers is the row that the seal lists at this index. -/

set_option autoImplicit false
namespace VLean.K.Family.Decoded
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active checkBus record)
open LevelNorm (eq need)
open Seal (Row)
open Member (Support)
open Nested.Header (RowAt emits_of_mem)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry}
  {i j : Nat}
  {rest : Seal.Entry → Nat × Frame → MutualConstructorLayout}

/-! ### The recursor at the shared prefix

The member inventory does not list the constraints and requests of the
recursor's constant 287, of its universe array 312 and of its application
269 to the prefix, which the message on bus 74 carries. -/

/-- The member row with the parts that fix its recursor at the prefix. -/
def applied : LevelNorm.Member :=
  { Member.member with
    zeros := [eq 0 288 (k 3), eq 0 289 (c 233), eq 0 290 (c 312), eq 0 316 (c 235)]
    reads := [Nested.Apps.exprRecord 0 287, record 0 6 312 6, need 0 48 [c 312, k 0],
      need 0 61 [c 287, c 226, c 269]]
    splits := [] }

def checkApplied (key : OracleCircuit) : Bool := (key.circuit.airs[212]?).any applied.matches

theorem active_applied (checked : checkApplied key = true)
    (batch : Batch key params pvs heights traces events) {j : Nat} {t : Frame}
    (row : Row key params pvs traces events Seal.member j t) : Active params events applied t := by
  obtain ⟨a, at_⟩ := row.place
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  have airAt : key.circuit.airs[212]? = some a := at_.1
  have shape : applied.matches a = true := by simpa only [checkApplied, airAt, Option.any_some] using checked
  exact ⟨row.active.live, fun mem => (row_total accepted).1 _ (LevelNorm.Member.zero_mem shape mem),
    fun mem => included _ (L.row_emit accepted (LevelNorm.Member.read_mem shape mem)),
    fun mem => absurd mem (List.not_mem_nil)⟩

/-- The recursor of a member, at its universe parameters and applied to the
prefix of the block. -/
theorem applied_read (sup : Support key params pvs heights traces events d)
    (checked : Member.checkInventory key = true) (appliedChecked : checkApplied key = true)
    (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e) :
    readExpr d traces (cell e.row.2.cur 269) =
      apps (recursorHead (block d traces labels r es) (member d traces labels e))
        (layout d traces rest r es).prefixVars := by
  have store := sup.tele.store
  have live := active_applied appliedChecked store.batch (sealed.rows.entry at_).1
  have joined := sup.apps (live.request (bus := 61) (message := [c 287, c 226, c 269]) (by decide))
  have head := Judgment.Normal.const_read store (live.expr (start := 287) (by decide))
    (live.column (rhs := k 3) (by decide))
  have slot : cell e.row.2.cur 289 = cell e.row.2.cur 233 := live.column (rhs := c 233) (by decide)
  have us : cell e.row.2.cur 290 = cell e.row.2.cur 312 := live.column (rhs := c 312) (by decide)
  have size : cell e.row.2.cur 316 = cell e.row.2.cur 235 := live.column (rhs := c 235) (by decide)
  have consecutive := sup.consecutive (live.request (bus := 48) (message := [c 312, k 0]) (by decide))
  have length := (Arrays.view (b := .level) store.batch store.arrays
    (live.record (bus := 6) (start := 312) (width := 6) (by decide))).length
  replace length : (d.readLevels (cell e.row.2.cur 312)).length = (cell e.row.2.cur 235).val := by
    rw [sup.levels, ← size]
    simpa [Arrays.readLevels] using length
  simp only [total, length] at consecutive
  simp only [total] at joined
  simp only [Nat.reduceAdd, slot, us, consecutive] at head
  rw [joined, head, (shared_at sealed.rows at_).prefixVars, prefixVars_read sup row checked sealed,
    ← recursor_universes (labels := labels) sup sealed at_]
  rfl

/-! ### The rows that answer -/

/-- The selected row that answers a unit request, with its place. -/
theorem place_of_request (batch : Batch key params pvs heights traces events) {bus : Nat}
    {members : List LevelNorm.Member} {message : List F} (routes : checkBus key bus members = true)
    (internal : bus ≠ 2) (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ m ∈ members, ∃ j a t, RowAt key pvs traces m.air j a t ∧ cell t.cur m.selector = 1 ∧
      m.message.map (total params t) = message := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨s, site⟩ := emits_of_mem batch.evaluation matched
  obtain ⟨a, t, it, place, id, mem, itAt, eq⟩ := site.origin batch
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have countEq : total params t it.count = count := congrArg Prod.snd eq
  obtain ⟨out, accepted, _⟩ := place.checked batch.evaluation
  have classified := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).1 a mem) it (List.fst_mem_of_mem_zipIdx itAt)
  simp only [busEq, bne_self_eq_false, Bool.false_or] at classified
  split at classified
  · have bit := Range.requestCountBit_sound classified (row_total accepted).1
    rw [countEq] at bit
    exact (bit.elim notZero notOne).elim
  · obtain ⟨m, among, hm⟩ := List.any_eq_true.mp classified
    obtain ⟨idAt, itEq⟩ := Bool.and_eq_true_iff.mp hm
    obtain rfl := beq_iff_eq.mp itEq
    have air : s.air = m.air := id.symm.trans (beq_iff_eq.mp idAt)
    rw [air] at place
    have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 m among
    have shape : m.matches a = true := by simpa only [place.1, Option.any_some] using check
    have nonzero : cell t.cur m.mult ≠ 0 := by
      intro z
      have : -cell t.cur m.mult = count := countEq
      rw [z] at this
      exact notZero this.symm
    exact ⟨m, among, s.row, a, t, place, m.selected ((row_total accepted).1 m.off (m.off_mem shape)) nonzero,
      congrArg (fun e : Event => e.1.2) eq⟩

/-- A member row with the types array of a sealed block has its rank. -/
theorem rank_of_types (sup : Support key params pvs heights traces events d)
    (sealed : Seal.Block key params pvs d traces events r es) {j : Nat} {t : Frame}
    (row : Row key params pvs traces events Seal.member j t) (types : cell t.cur 22 = cell r.cur 19) :
    cell t.cur 372 = cell r.cur 90 := by
  have store := sup.tele.store
  have read := (Seal.member_reads store sup.tele.gets sup.levels row).former_at
  rw [types, sealed.lists.formers, List.getElem?_map, Option.map_eq_some_iff] at read
  obtain ⟨e, at_, entry⟩ := read
  have own := (sealed.rows.entry at_).1
  obtain ⟨_, balance, ext⟩ := store.batch.balance
  have agree {bus : Nat} {index : F} {fields fields' : List F} (kind : bus ∈ Stores.storeBuses)
      (left : ((bus, index :: fields), (1 : F)) ∈ events)
      (right : ((bus, index :: fields'), (1 : F)) ∈ events) : fields = fields' :=
    Stores.lookup_agree store.batch.decoded store.batch.stores store.batch.evaluation balance ext
      kind left right
  have constants := agree (by decide : 3 ∈ _) (own.active.expr (start := 101) (by decide)).fields
    (entry ▸ (row.active.expr (start := 101) (by decide)).fields)
  have slot : cell e.row.2.cur 29 = cell t.cur 29 :=
    (own.active.column (col := 103) (rhs := c 29) (by decide)).symm.trans
      ((List.cons.inj (List.cons.inj constants).2).1.trans
        (row.active.column (col := 103) (rhs := c 29) (by decide)))
  have left := own.active.record (bus := 7) (start := 29) (width := 24) (by decide)
  have right := row.active.record (bus := 7) (start := 29) (width := 24) (by decide)
  rw [show ∀ f : Frame, L.cols f.cur 29 24 = cell f.cur 29 :: L.cols f.cur 30 23 from fun _ => rfl]
    at left right
  have records := agree (by decide : 7 ∈ _) (slot ▸ left) right
  have ranks : cell e.row.2.cur 36 = cell t.cur 36 :=
    Option.some.inj (congrArg (fun l : List F => l[6]?) records)
  exact (row.active.column (col := 36) (rhs := c 372) (by decide)).symm.trans (ranks.symm.trans
    ((own.active.column (col := 36) (rhs := c 372) (by decide)).trans (shared_at sealed.rows at_).rank))

/-- What a request for the target of a recursive field says when it names the
types array of the block: the member at the index `i`, its type at the
block's universes, its motive, its recursor at the shared prefix, and its
number of indices. -/
structure Target (d : Decoders) (traces : List (Option Trace)) (labels : Nat → ConLeche.Name)
    (rest : Seal.Entry → Nat × Frame → MutualConstructorLayout) (r : Frame) (es : List Seal.Entry)
    (recursors ps us prefixVars motives i head motive applied count : F) (e : Seal.Entry) : Prop where
  entry : es[i.val]? = some e
  recursors : recursors = cell r.cur 77
  params : ps = cell r.cur 53
  universes : us = cell r.cur 84
  prefixVars : prefixVars = cell r.cur 60
  motives : motives = cell r.cur 46
  head : readExpr d traces head = recursiveFamily (block d traces labels r es) (member d traces labels e)
  motive : readExpr d traces motive = (memberLayout d traces rest e).motive
  applied : readExpr d traces applied =
    apps (recursorHead (block d traces labels r es) (member d traces labels e))
      (layout d traces rest r es).prefixVars
  numIndices : (member d traces labels e).numIndices = count.val

theorem target_of_request (sup : Support key params pvs heights traces events d)
    (sealChecked : Seal.checkInventory key = true) (checked : Member.checkInventory key = true)
    (appliedChecked : checkApplied key = true) (block_ : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es)
    {recursors ps us prefixVars motives i head motive applied count : F}
    (sent : ((74, [cell r.cur 19, recursors, ps, us, prefixVars, motives, i, head, motive, applied, count]),
      (1 : F)) ∈ events) :
    ∃ e, Target d traces labels rest r es recursors ps us prefixVars motives i head motive applied
      count e := by
  have batch := sup.tele.store.batch
  obtain ⟨m, among, j', a, t, place, live, message⟩ := place_of_request batch
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1 (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  simp only [Member.member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨types, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  have row := Seal.row_of_selected batch sealChecked (m := Seal.member) (by simp [Seal.rows]) place live
  obtain ⟨e, at_, eq⟩ := sealed.member_listed row (rank_of_types sup sealed row types)
  obtain rfl : e.row.2 = t := congrArg Prod.snd eq
  have same := shared_at sealed.rows at_
  have active := active checked batch row
  exact ⟨e, at_, same.recursors, same.params, same.universes, same.prefixVars, same.motives,
    Member.family_read sup active (reads_block sealed at_) (reads_member sealed.rows at_),
    Member.motive_read sup active,
    applied_read sup checked appliedChecked block_ sealed at_,
    (active.arrayLength sup.tele.store (start := 110) (by decide)).1⟩

end VLean.K.Family.Decoded
