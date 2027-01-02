import Proof.J0.AddressHeader
import Proof.K.Slot.FamilyIds.Members
import Proof.K.Nested.Publication.Address
import Proof.K.Family.Direct.Commitment

/-! The address of a public member names its slot.

The address commits to the role and the indices of the member and to the
interface root of its rank. The member is in this root under its own
coordinates, and no other member has them. So an address opens to at most
one interface, and this interface has one name and one universe count. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open LevelNorm (Member need on)
open Judgment.Normal (Active)
open Nested.Publication (digest_total digest headerCall logged_header setup_bound flag_unique)
open Family.Seal (Row)
open Family.Direct (Header Headers headers_of_replay open_setup setupStep shifted)
open GroupedExport (compressStep logged_compressStep)

open private setup_negative from Proof.K.Nested.Publication.Address

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The address opens to coordinates and to an interface root, where the
interface at these coordinates has this name. -/
def Names (log : Log) (address name : Digest) : Prop :=
  ∃ (at_ : Coords) (block interfaces bound : Digest) (total : F) (last : Coords) (items : List Item),
    Absorb log zero [address![54, at_.1, at_.2.1, at_.2.2], bound] address ∧
    Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], block, interfaces] bound ∧
    Fold log total total last interfaces items ∧
    ∃ x ∈ items, x.coords = at_ ∧ Named log x.info name

/-- The address opens to coordinates and to an interface root, with this
interface at these coordinates. -/
def Exposes (log : Log) (address info : Digest) : Prop :=
  ∃ (at_ : Coords) (block interfaces bound : Digest) (total : F) (last : Coords) (items : List Item),
    Absorb log zero [address![54, at_.1, at_.2.1, at_.2.2], bound] address ∧
    Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], block, interfaces] bound ∧
    Fold log total total last interfaces items ∧
    ∃ x ∈ items, x.coords = at_ ∧ x.info = info

theorem names_iff {log : Log} {address name : Digest} :
    Names log address name ↔ ∃ info, Exposes log address info ∧ Named log info name := by
  constructor
  · rintro ⟨at_, block, interfaces, bound, total, last, items, addr, root, fold, x, mem, eq, named⟩
    exact ⟨x.info, ⟨at_, block, interfaces, bound, total, last, items, addr, root, fold, x, mem, eq, rfl⟩, named⟩
  · rintro ⟨_, ⟨at_, block, interfaces, bound, total, last, items, addr, root, fold, x, mem, eq, rfl⟩, named⟩
    exact ⟨at_, block, interfaces, bound, total, last, items, addr, root, fold, x, mem, eq, named⟩

theorem Item.Opens.eq {log : Log} (good : ¬Bad log) {x y : Item} (h : x.Opens log)
    (h' : y.Opens log) (same : x.digest = y.digest) : x = y := by
  unfold Item.Opens at h h'
  rw [same] at h
  have eq := (blocks_of_absorb good h).symm.trans (blocks_of_absorb good h')
  obtain ⟨⟨a, b, e⟩, _, _⟩ := x
  obtain ⟨⟨a', b', e'⟩, _, _⟩ := y
  simp only [List.cons.injEq, and_true, true_and] at eq same
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := eq
  subst same
  rfl

theorem Fold.eq {log : Log} (good : ¬Bad log) {t t' n n' : F} {x x' : Coords} {state : Digest}
    {xs ys : List Item} (h : Fold log t n x state xs) (h' : Fold log t' n' x' state ys) : xs = ys := by
  have digests := (List.cons.inj
    ((blocks_of_absorb good h.chain).symm.trans (blocks_of_absorb good h'.chain))).2
  have left := h.opens
  have right := h'.opens
  clear h h'
  induction xs generalizing ys with
  | nil => exact (List.map_eq_nil_iff.mp digests.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd digests (by simp)
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at digests
      rw [(left x List.mem_cons_self).eq good (right y List.mem_cons_self) digests.1,
        ih digests.2 (fun x mem => left x (List.mem_cons_of_mem _ mem))
          (fun y mem => right y (List.mem_cons_of_mem _ mem))]

/-- The members of a fold are determined by their coordinates. -/
theorem Fold.unique {log : Log} {t n : F} {last : Coords} {state : Digest} {items : List Item}
    (h : Fold log t n last state items) {x y : Item} (hx : x ∈ items) (hy : y ∈ items)
    (same : x.coords = y.coords) : x = y := by
  have apart : (items.map Item.coords).Nodup := List.pairwise_map.mpr (h.sorted.imp Before.ne)
  exact List.inj_on_of_nodup_map apart hx hy same

/-- An address opens to one interface. -/
theorem Exposes.eq {log : Log} (good : ¬Bad log) {address info info' : Digest}
    (h : Exposes log address info) (h' : Exposes log address info') : info = info' := by
  obtain ⟨⟨a, b, e⟩, block, interfaces, bound, _, _, _, addr, root, fold, x, hx, atx, rfl⟩ := h
  obtain ⟨⟨a', b', e'⟩, block', interfaces', bound', _, _, _, addr', root', fold', y, hy, aty, rfl⟩ := h'
  have eq := (blocks_of_absorb good addr).symm.trans (blocks_of_absorb good addr')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := eq
  have eq := (blocks_of_absorb good root).symm.trans (blocks_of_absorb good root')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  cases fold.eq good fold'
  rw [fold.unique hx hy (atx.trans aty.symm)]

theorem Names.eq {log : Log} (good : ¬Bad log) {address name name' : Digest}
    (h : Names log address name) (h' : Names log address name') : name = name' := by
  obtain ⟨_, opened, named⟩ := names_iff.mp h
  obtain ⟨_, opened', named'⟩ := names_iff.mp h'
  cases opened.eq good opened'
  exact named.eq good named'

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {arena : Nat → Vector F 8} {p : Place}

private theorem place_zero (h : Active params events p.rule r) {e : Swirl.Expr}
    (mem : on p.gate e ∈ p.zeros) : total params r e = 0 := h.poly mem

private theorem place_send (h : Active params events p.rule r) {it : Interaction}
    (mem : it ∈ p.reads) : emit params r it ∈ events := h.send mem

/-- A public row has opened its fields and its interface root, and the mask of
the bound root is zero. -/
theorem place_open (batch : Batch key params pvs heights traces events)
    (privacy : Privacy.checkInventory key = true) (h : Active params events p.rule r)
    (isPublic : ((127, [cell r.cur p.slot, 0]), (1 : F)) ∈ events) :
    cell r.cur p.sent = 1 ∧ cell r.cur (p.flag + 1) = 1 ∧
      ∀ n < 8, cell r.cur (p.state + 16 + n) = 0 := by
  have live : cell r.cur p.gate = 1 := h.live
  have flag := place_send h (it := need p.gate 127 [c p.slot, c p.flag]) (by simp [Place.reads])
  simp only [emit, need, List.map_cons, List.map_nil, total, live] at flag
  have closed : cell r.cur p.flag = 0 := flag_unique batch privacy flag isPublic
  refine ⟨?_, ?_, ?_⟩
  · have asked := place_send h (it := p.isPublic.1) (by simp [Place.reads])
    have zero := h.zero (e := p.isPublic.2) (show _ ∈ p.zeros by simp [Place.zeros])
    unfold Place.isPublic at asked zero
    cases hidden : p.hidden with
    | none =>
      simp only [hidden, on, total, live] at zero
      grind
    | some col =>
      simp only [hidden, emit, need, List.map_cons, List.map_nil, total, live] at asked
      have off : cell r.cur col = 0 := flag_unique batch privacy asked isPublic
      simp only [hidden, on, total, live, off] at zero
      grind
  · have zero := place_zero h (e := .sub (.add (k 1) (.mul (c p.flag) (k (-1)))) (c (p.flag + 1)))
      (by simp [Place.zeros])
    simp only [total, closed] at zero
    grind
  · intro n hn
    have zero := place_zero h (e := .sub (.mul (c p.flag) (.add (c (p.root + n))
      (.mul (c (p.state + 8 + n)) (k (-1))))) (c (p.state + 16 + n)))
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hn)))
    simp only [total, closed] at zero
    grind

theorem places_headers : places.all (fun p => match p.header with
    | none => true
    | some slot => decide (p.index = none ∧ p.ordinal.expr = k 0 ∧
        ((slot = 14 ∧ p.role = 0) ∨ (slot = 15 ∧ p.role = 2)))) = true := by decide

/-- The compressions of a public address. -/
theorem place_address (listed : p ∈ places) (batch : Batch key params pvs heights traces events)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (h : Active params events p.rule r)
    (isPublic : ((127, [cell r.cur p.slot, 0]), (1 : F)) ∈ events) :
    ((139, cell r.cur p.rank :: rowDigest r p.interfaces), (1 : F)) ∈ events ∧
      ∃ bound, Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], rowDigest r p.root, rowDigest r p.interfaces] bound ∧
        Absorb log zero [address![54, (p.at params r).1, (p.at params r).2.1, (p.at params r).2.2], bound]
          (rowDigest r p.address) := by
  have live : cell r.cur p.gate = 1 := h.live
  obtain ⟨_, opened, mask⟩ := place_open batch privacy h isPublic
  have counted : total params r p.opened = 1 := by
    simp only [Place.opened, total, live, opened, Fin.one_mul]
  have block : (shifted (p.state + 8) (p.state + 16)).map (total params r) = rowDigest r (p.state + 8) := by
    simp only [shifted, rowDigest, List.map_map, Function.comp_def, total]
    exact List.map_congr_left fun n hn => by rw [mask n (List.mem_range.mp hn), Fin.add_zero]
  constructor
  · have sent := place_send h (it := ⟨139, c p.rank :: digest p.interfaces, p.opened, 1⟩) (by simp [Place.reads])
    simpa only [emit, List.map_cons, digest_total, total, counted] using sent
  refine ⟨rowDigest r (p.state + 8), ?_, ?_⟩
  · have header : Header params log 17 [58, 0, 0, 0, 0, 0, 0, 0] :=
      ⟨setup_bound replay, fun i hi => by
        simpa only [show 16 * 17 + (2 * i + 1) = 272 + 1 + 2 * i by omega,
          show 16 * 17 + 2 * i = 272 + 2 * i by omega] using setup_negative replay i hi⟩
    have first := open_setup header compress (by simp [digest, Limbs.exprs]) counted
      (place_send h (it := setupStep p.opened 17 (digest p.root) p.state) (by simp [Place.reads]))
    rw [digest_total] at first
    have second := logged_compressStep (gate := p.gate) (left := p.state) (right := p.interfaces)
      (out := p.state + 8) compress live (by
        have sent := place_send h (it := { compressStep p.gate p.state p.interfaces (p.state + 8) with
          count := p.opened }) (by simp [Place.reads])
        simpa only [emit, compressStep, counted, total, live] using sent)
    exact Literals.absorb_snoc first second
  · have closing : ∀ it ∈ p.closing, emit params r it ∈ events := fun it mem =>
      place_send h (List.mem_append_left _ (List.mem_append_right _ mem))
    have shape := List.all_eq_true.mp places_headers p listed
    unfold Place.closing at closing
    unfold Place.address
    cases header : p.header with
    | some slot =>
      simp only [header, decide_eq_true_eq] at shape closing
      obtain ⟨index, ordinal, role⟩ := shape
      have sent := closing _ (List.mem_singleton.mpr rfl)
      have at_ : p.at params r = (p.role, 0, 0) := by
        simp only [Place.at, Place.member, index, ordinal, Option.map_none, Option.getD_none, total]
      have headers := headers_of_replay replay
      rw [at_, Option.isSome_some, ite_eq_left rfl, ← block]
      rcases role with ⟨rfl, role⟩ | ⟨rfl, role⟩ <;> rw [role]
      · exact open_setup headers.former compress (by simp [shifted]) (show total params r (c p.gate) = 1 from live) sent
      · exact open_setup headers.recursor compress (by simp [shifted]) (show total params r (c p.gate) = 1 from live) sent
    | none =>
      simp only [header] at closing
      have first := logged_header (by rfl) compress live (closing _ List.mem_cons_self)
      have second := logged_compressStep (params := params) (gate := p.gate) (left := p.state + 24)
        (right := p.state + 8) (out := p.state + 32) compress live (by
          have sent := closing _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [emit, need, List.map_append, digest_total, block, total, live] at sent
          simpa only [emit, compressStep, List.map_append, List.map_map, Function.comp_def, total,
            Limbs.exprs, rowDigest, live] using sent)
      exact .step first (.step second .done)

/-- A public address opens to an interface with the universe count and the
name of its slot. -/
theorem place_signed (listed : p ∈ places) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (header : Nested.Header.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (h : Active params events p.rule r)
    (isPublic : ((127, [cell r.cur p.slot, 0]), (1 : F)) ∈ events) {u : F} {name : Digest}
    (record : HasRecord events (cell r.cur p.slot) u name) :
    ∃ info, Exposes log (rowDigest r p.address) info ∧ Signed log info u name := by
  have live : cell r.cur p.gate = 1 := h.live
  obtain ⟨sent, _, _⟩ := place_open batch privacy h isPublic
  obtain ⟨request, bound, root_, address⟩ := place_address listed batch privacy replay compress h isPublic
  have give := place_send h (it := p.fieldsGive) (by simp [Place.reads])
  obtain ⟨j, s, row, rank, last, items, fold, x, mem, at_, info⟩ :=
    member_signed batch checked get compress (q := cell r.cur p.rank) (at_ := p.at params r)
      (fields := p.fields.map (total params r)) record (by
        simpa only [emit, Place.fieldsGive, Place.coordinates, List.map_append, List.map_cons,
          List.map_nil, total, live, sent, Fin.one_mul, Place.at] using give)
  have ports := bus_checked checked (bus := 139) (ports := roots) (by simp [buses])
  obtain ⟨port, among, flow, t, uses⟩ := provider_of_request batch ports (by decide) request
  rw [roots, List.mem_cons] at among
  rcases among with rfl | among
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among
    exact (flow rfl).elim
  obtain ⟨j', row'⟩ := uses.row
  have text := uses.message
  simp only [List.map_cons, total, digest_total, List.cons.injEq] at text
  have content : (key.circuit.airs[70]?).any (Nested.Header.contains root) = true := by
    simp only [checkPorts, Bool.and_eq_true] at ports
    have at_ := List.all_eq_true.mp ports.2 _ List.mem_cons_self
    change (key.circuit.airs[70]?).any _ = true at at_
    cases found : key.circuit.airs[70]? with
    | none =>
      rw [found] at at_
      contradiction
    | some a =>
      rw [found, Option.any_some, Port.check, Bool.and_eq_true] at at_
      exact at_.2
  have eq := root_unique batch header row row' (rank.trans text.1.symm) content
  subst eq
  rw [text.2] at fold
  exact ⟨x.info, ⟨_, _, _, bound, _, _, items, address, root_, fold, x, mem, at_, rfl⟩, info⟩

/-- A public address names its slot. -/
theorem place_names (listed : p ∈ places) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (header : Nested.Header.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (h : Active params events p.rule r)
    (isPublic : ((127, [cell r.cur p.slot, 0]), (1 : F)) ∈ events) {name : Digest}
    (named : HasName events (cell r.cur p.slot) name) : Names log (rowDigest r p.address) name := by
  obtain ⟨_, record⟩ := named.record batch
  obtain ⟨info, opened, signed⟩ :=
    place_signed listed batch checked get header privacy replay compress h isPublic record
  exact names_iff.mpr ⟨info, opened, signed.named⟩

end VLean.K.Slot.FamilyIds
