import Proof.K.Family.Direct.Shape
import Proof.K.GroupedExport.Opening
import Proof.K.Point.History
import Proof.K.Privacy
import Proof.K.Slot.PublicNames
import Proof.EndToEnd.Readback.Pins.Name

/-! The entries of the block are distinct. Their addresses open to headers
with the role of the entry and, for a constructor, its ordinal, so the
indices differ. The slots are public, and the slot table gives distinct
public slots distinct name digests. The recursor's name digest absorbs the
former's name digest after the header of the string `rec`. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl J0 Core Core.Families ExportCore
open Expressions hiding childDifference
open Judgment.Normal (Active)
open EndToEnd.Encoder (ReadsName nameAt)
open private read_string from Proof.EndToEnd.Readback.Pins.Name

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {t : Kind} {r : Frame} {log : Log} {arena : Nat → Vector F 8} {slot : Digest → Nat}
  {name : Digest → ConLeche.Name}

/-- The setup's signed state at `slot` is the state after its header. -/
structure Header (params : Array F) (log : Log) (slot : Nat) (words : Digest) : Prop where
  call : (⟨zero, words, paramDigest params (16 * slot)⟩ : Call) ∈ log
  negated : ∀ i < 8, cell params (16 * slot + (2 * i + 1)) = -cell params (16 * slot + 2 * i)

private theorem header_of {slot : Nat} {words : Vector F 8} (replay : SetupReplay arena params log)
    (zeroLit : SetupData.literals[0]? = some (#v[0, 0, 0, 0, 0, 0, 0, 0] : Vector F 8))
    (size : SetupData.literals.size = 459)
    (lit : SetupData.literals[slot + 1]? = some words)
    (edge : SetupData.steps[slot]? = some (0, slot + 1))
    (root : SetupData.roots[slot]? = some (459 + slot)) : Header params log slot words.toList := by
  constructor
  · have call := replay.step _ _ _ edge
    rw [size, replay.literal _ _ zeroLit, replay.literal _ _ lit, ← root_digest replay root] at call
    exact call
  · intro i hi
    obtain ⟨pos, neg⟩ := replay.root _ _ root ⟨i, hi⟩
    simp only [cell, pos, neg, Option.getD_some]

/-- The setup headers used here: the string `rec` and the two addresses. -/
structure Headers (params : Array F) (log : Log) : Prop where
  recName : Header params log 12 [33, 3, 114, 101, 99, 0, 0, 0]
  former : Header params log 14 [54, 0, 0, 0, 0, 0, 0, 0]
  recursor : Header params log 15 [54, 2, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 20000 in
theorem headers_of_replay (replay : SetupReplay arena params log) : Headers params log := by
  constructor
  · exact header_of (words := #v[33, 3, 114, 101, 99, 0, 0, 0]) replay rfl rfl rfl
      (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) rfl
  · exact header_of (words := #v[54, 0, 0, 0, 0, 0, 0, 0]) replay rfl rfl rfl
      (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) rfl
  · exact header_of (words := #v[54, 2, 0, 0, 0, 0, 0, 0]) replay rfl rfl rfl
      (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) rfl

/-- A counted compression from a setup header opens its result. -/
theorem open_setup {count : Swirl.Expr} {slot out : Nat} {right : List Swirl.Expr} {words : Digest}
    (header : Header params log slot words) (compress : UnitCompressLogged log events)
    (width : right.length = 8) (counted : total params r count = 1)
    (sent : emit params r (setupStep count slot right out) ∈ events) :
    Absorb log zero [words, right.map (total params r)] (rowDigest r out) := by
  let raw := (List.range 8).map fun i =>
    cell params (16 * slot + (2 * i + 1)) + cell r.cur (out + i)
  have event : ((2, paramDigest params (16 * slot) ++ right.map (total params r) ++ raw),
      (1 : F)) ∈ events := by
    simpa only [emit, setupStep, List.map_append, List.map_map, Function.comp_def, total, counted,
      paramDigest, raw] using sent
  have call := compress _ _ _ (by simp [paramDigest]) (by simp [width]) (by simp [raw]) event
  have feed : List.zipWith (· + ·) raw (paramDigest params (16 * slot)) = rowDigest r out := by
    apply List.ext_getElem (by simp [raw, paramDigest, rowDigest])
    intro i hi _
    have bound : i < 8 := by simpa [raw, paramDigest] using hi
    simp only [List.getElem_zipWith, raw, paramDigest, rowDigest, List.getElem_map,
      List.getElem_range, header.negated i bound]
    grind
  rw [feed] at call
  exact .step header.call (.step call .done)

/-- What the row hashes say about the two slots: the name of the recursor,
and the roles in both addresses. -/
structure Commitment (log : Log) (r : Frame) : Prop where
  name : Absorb log zero [[33, 3, 114, 101, 99, 0, 0, 0], rowDigest r 16] (rowDigest r 56)
  former : ∃ payload, Absorb log zero [[54, 0, 0, 0, 0, 0, 0, 0], payload] (rowDigest r 24)
  recursor : ∃ payload, Absorb log zero [[54, 2, 0, 0, 0, 0, 0, 0], payload] (rowDigest r 64)

theorem commitment_of_active (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (h : Active params events (rule t) r) :
    Commitment log r := by
  have headers := headers_of_replay replay
  have counted : total params r (c t.selector) = 1 := h.live
  have name := open_setup headers.recName compress rfl counted
    (h.send (show setupStep (c t.selector) 12 (cols 16) (155 + t.early) ∈ (rule t).reads by
      cases t <;> decide))
  have former := open_setup headers.former compress rfl counted
    (h.send (show setupStep (c t.selector) 14 (shifted (310 + t.late) (318 + t.late)) (326 + t.late) ∈
      (rule t).reads by cases t <;> decide))
  have recursor := open_setup headers.recursor compress rfl counted
    (h.send (show setupStep (c t.selector) 15 (shifted (378 + t.late) (386 + t.late)) (394 + t.late) ∈
      (rule t).reads by cases t <;> decide))
  have colsRead : (cols 16).map (total params r) = rowDigest r 16 := by simp [cols, rowDigest, total]
  rw [colsRead] at name
  have nameSlot : rowDigest r 56 = rowDigest r (155 + t.early) := recursor_name h
  have formerSlot : rowDigest r (326 + t.late) = rowDigest r 24 := former_address h
  have recursorSlot : rowDigest r (394 + t.late) = rowDigest r 64 := recursor_address h
  exact ⟨nameSlot ▸ name, ⟨_, formerSlot ▸ former⟩, ⟨_, recursorSlot ▸ recursor⟩⟩

/-- An entry of the block as the slot table has it. -/
structure Item where
  id : F
  name : Digest
  address : Digest
  header : Digest

/-- The slot of an item is public, and its address opens to its header. -/
structure Item.Read (events : List Event) (log : Log) (x : Item) : Prop where
  slot : ∃ fields, ((7, x.id :: fields), (1 : F)) ∈ events ∧ (fields.drop 7).take 8 = x.name ∧
    fields.drop 15 = x.address
  isPublic : ((127, [x.id, 0]), (1 : F)) ∈ events
  address : ∃ payload, Absorb log zero [x.header, payload] x.address

/-- The items of the block, in the order of its entries. The header of a
constructor has its ordinal. -/
def items (r : Frame) (cs : List Record) : List Item :=
  ⟨cell r.cur 8, rowDigest r 16, rowDigest r 24, [54, 0, 0, 0, 0, 0, 0, 0]⟩ ::
    cs.zipIdx.map (fun x => ⟨x.1.id, x.1.name, x.1.address, [54, 1, 0, Fin.ofNat _ x.2, 0, 0, 0, 0]⟩) ++
    [⟨cell r.cur 48, rowDigest r 56, rowDigest r 64, [54, 2, 0, 0, 0, 0, 0, 0]⟩]

/-- Distinct ordinals below the modulus give distinct headers. -/
theorem headers_nodup {cs : List Record} (small : cs.length < 2 ^ 28) :
    ((items r cs).map (·.header)).Nodup := by
  have ctors : ((cs.zipIdx.map fun x => (Item.mk x.1.id x.1.name x.1.address
      [54, 1, 0, Fin.ofNat _ x.2, 0, 0, 0, 0])).map (·.header)).Nodup := by
    have ordinals : (cs.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    rw [List.map_map]
    refine List.Nodup.map_on ?_ (List.Nodup.of_map _ ordinals)
    rintro ⟨x, i⟩ hx ⟨y, j⟩ hy same
    simp only [Function.comp_apply, List.cons.injEq, true_and, and_true] at same
    have hx := List.mem_zipIdx' hx
    have hy := List.mem_zipIdx' hy
    have eq : i = j := by
      have vals := congrArg Fin.val same
      simp only [Fin.ofNat] at vals
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at vals
    subst eq
    rw [Prod.mk.injEq]
    exact ⟨hx.2.trans hy.2.symm, rfl⟩
  have apart : ∀ h ∈ (cs.zipIdx.map fun x => (Item.mk x.1.id x.1.name x.1.address
      [54, 1, 0, Fin.ofNat _ x.2, 0, 0, 0, 0])).map (·.header), h.getD 1 0 = 1 := by
    intro h mem
    simp only [List.map_map, List.mem_map, Function.comp_apply] at mem
    obtain ⟨x, _, rfl⟩ := mem
    rfl
  simp only [items, List.map_append, List.map_cons, List.map_nil, List.cons_append,
    List.nodup_cons, List.mem_append, List.mem_singleton, not_or, List.nodup_append]
  refine ⟨⟨fun mem => absurd (apart _ mem) (by decide), by decide⟩, ctors, by simp, ?_⟩
  intro x hx y hy same
  rw [same, hy] at hx
  exact absurd (apart _ hx) (by decide)

variable {cs : List Record}

/-- Items with distinct headers have distinct addresses, hence distinct slots. -/
theorem ids_nodup (batch : Batch key params pvs heights traces events) (good : ¬Bad log)
    (small : cs.length < 2 ^ 28) (read : ∀ x ∈ items r cs, x.Read events log)
    (distinct : Function.Injective slot) :
    ((items r cs).map fun x => slot (Address.read traces x.id)).Nodup := by
  refine List.Nodup.map_on ?_ (List.Nodup.of_map _ (headers_nodup (r := r) small))
  intro x hx y hy same
  have address (z : Item) (hz : z ∈ items r cs) : Address.read traces z.id = z.address := by
    obtain ⟨fields, sent, _, eq⟩ := (read z hz).slot
    rw [Address.read_slot batch sent, eq]
  have eq : x.address = y.address := by
    rw [← address x hx, ← address y hy]
    exact distinct same
  obtain ⟨p, px⟩ := (read x hx).address
  obtain ⟨q, qy⟩ := (read y hy).address
  have blocksEq := (blocks_of_absorb good px).symm.trans
    ((congrArg (blocks log) eq).trans (blocks_of_absorb good qy))
  exact List.inj_on_of_nodup_map (headers_nodup (r := r) small) hx hy (List.cons.inj blocksEq).1

/-- The digest is the name of a public slot that the batch reads. -/
def PublicName (events : List Event) (digest : Digest) : Prop :=
  ∃ id fields, ((7, id :: fields), (1 : F)) ∈ events ∧ ((127, [id, 0]), (1 : F)) ∈ events ∧
    (fields.drop 7).take 8 = digest

theorem Item.Read.publicName {x : Item} (h : x.Read events log) : PublicName events x.name :=
  let ⟨_, sent, eq, _⟩ := h.slot
  ⟨x.id, _, sent, h.isPublic, eq⟩

/-- A slot record with a public flag is a live public row of the slot store. -/
theorem publicRead (batch : Batch key params pvs heights traces events)
    (privacy : Privacy.checkInventory key = true) {id : F} {fields : List F}
    (sent : ((7, id :: fields), (1 : F)) ∈ events) (isPublic : ((127, [id, 0]), (1 : F)) ∈ events) :
    Slot.PublicNames.PublicRead traces id fields := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, u, i, bus, found⟩ := Stores.lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) sent
  have isSlot : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  obtain ⟨s, v, j, bus', other, flag⟩ := Privacy.lookup batch privacy (.inl rfl) isPublic
  cases s with
  | expr _ => simp [Privacy.Source.bus] at bus'
  | slot =>
    obtain ⟨_, rfl, rfl, _⟩ := found.unique batch.stores batch.evaluation batch.bounds rfl other
    exact ⟨_, _, found, flag⟩

/-- Public slots with the same name digest are the same slot. So the names
of the block are distinct if `name` tells the name digests of public slots
apart. -/
theorem names_nodup (batch : Batch key params pvs heights traces events)
    (privacy : Privacy.checkInventory key = true)
    (publicNames : Slot.PublicNames.checkInventory key = true) (good : ¬Bad log)
    (small : cs.length < 2 ^ 28) (read : ∀ x ∈ items r cs, x.Read events log)
    (apart : Set.InjOn name {x | PublicName events x}) :
    ((items r cs).map fun x => name x.name).Nodup := by
  have ids := ids_nodup (slot := Encodable.encode) batch good small read Encodable.encode_injective
  refine List.Nodup.map_on ?_ (List.Nodup.of_map _ ids)
  intro x hx y hy same
  have eq := apart (read x hx).publicName (read y hy).publicName same
  obtain ⟨xs, xSent, xName, _⟩ := (read x hx).slot
  obtain ⟨ys, ySent, yName, _⟩ := (read y hy).slot
  have id := Slot.PublicNames.public_reads_same_id batch publicNames
    (publicRead batch privacy xSent (read x hx).isPublic)
    (publicRead batch privacy ySent (read y hy).isPublic) (xName.trans (eq.trans yName.symm))
  exact List.inj_on_of_nodup_map ids hx hy (by simp only [id])

/-- If the former's name digest denotes `n`, the recursor's denotes `n.rec`. -/
theorem Commitment.reads_name (h : Commitment log r) (good : ¬Bad log) {n : ConLeche.Name}
    (former : ReadsName log (rowDigest r 16) n) : ReadsName log (rowDigest r 56) (.str n "rec") :=
  read_string (inline := [114, 101, 99, 0, 0, 0]) (count := 3) (tail := []) former
    (blocks_of_absorb good h.name) rfl

theorem Commitment.nameAt (h : Commitment log r) (good : ¬Bad log)
    (former : ∃ n, ReadsName log (rowDigest r 16) n) :
    EndToEnd.Encoder.nameAt log (rowDigest r 56) =
      .str (EndToEnd.Encoder.nameAt log (rowDigest r 16)) "rec" := by
  obtain ⟨n, read⟩ := former
  rw [(h.reads_name good read).eq, read.eq]

end VLean.K.Family.Direct
