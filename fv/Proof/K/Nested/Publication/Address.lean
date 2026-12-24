import Proof.K.Nested.Publication.Rows

/-! The address of a published slot. It commits to the role and the two
indices of the member, to the block root, and to the interface root of the
admission rank. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (on need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame}

/-- The logged blocks of the address of the member with this role and these
indices, in the block with this root at admission rank `q`. -/
def AddressOpens (log : Log) (events : List Event) (q : F) (root : Digest) (role i j : F)
    (address : Digest) : Prop :=
  ∃ interfaces bound : Digest, ((139, q :: interfaces), (1 : F)) ∈ events ∧
    Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], root, interfaces] bound ∧
    Absorb log zero [[54, role, i, j, 0, 0, 0, 0], bound] address

section Setup
variable {arena : Nat → Vector F 8}

set_option maxRecDepth 4096 in
/-- The setup state of the `BLOCK_INTERFACE` header, tag 58. -/
theorem setup_bound (replay : SetupReplay arena params log) :
    (⟨zero, [58, 0, 0, 0, 0, 0, 0, 0], paramDigest params 272⟩ : Call) ∈ log := by
  have root := root_digest replay (i := 17) (node := SetupData.literals.size + 17) (by rfl)
  rw [show (272 : Nat) = 16 * 17 from rfl, root]
  have logged := replay.step 17 0 18 (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl)
  rw [replay.literal 0 #v[0, 0, 0, 0, 0, 0, 0, 0] (by rfl),
    replay.literal 18 #v[58, 0, 0, 0, 0, 0, 0, 0] (by rfl)] at logged
  exact logged

set_option maxRecDepth 4096 in
private theorem setup_negative (replay : SetupReplay arena params log) :
    ∀ i < 8, cell params (272 + 1 + 2 * i) = -cell params (272 + 2 * i) := by
  intro i hi
  obtain ⟨pos, neg⟩ := replay.root 17 (SetupData.literals.size + 17) (by rfl) ⟨i, hi⟩
  rw [show 272 + 1 + 2 * i = 16 * 17 + (2 * i + 1) by omega, show 272 + 2 * i = 16 * 17 + 2 * i by omega]
  simp [cell, pos, neg]
end Setup

/-- A slot has one public flag. -/
theorem flag_unique (batch : Batch key params pvs heights traces events)
    (stores : Stores.checkInventory key = true) (privacy : Privacy.checkInventory key = true) {id x y : F}
    (left : ((127, [id, x]), (1 : F)) ∈ events) (right : ((127, [id, y]), (1 : F)) ∈ events) : x = y := by
  obtain ⟨s, trace, j, bus, found, rfl⟩ := Privacy.lookup batch privacy (.inl rfl) left
  obtain ⟨s', trace', j', bus', found', rfl⟩ := Privacy.lookup batch privacy (.inl rfl) right
  cases s with
  | expr _ => simp [Privacy.Source.bus] at bus
  | slot =>
    cases s' with
    | expr _ => simp [Privacy.Source.bus] at bus'
    | slot =>
      obtain ⟨_, rfl, rfl, _⟩ := found.unique stores batch.evaluation batch.bounds rfl found'
      rfl

/-- A row with these registers logs the opening of its slot's address, and
the slot is public. -/
theorem Addressing.opens {x : Addressing} {arena : Nat → Vector F 8}
    (batch : Batch key params pvs heights traces events)
    (stores : Stores.checkInventory key = true) (privacy : Privacy.checkInventory key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (live : cell r.cur x.gate = 1) (zeros : ∀ e ∈ x.zeros, total params r e = 0)
    (reads : ∀ it ∈ x.reads, emit params r it ∈ events) :
    ((127, [cell r.cur x.slot, 0]), (1 : F)) ∈ events ∧
    AddressOpens log events (cell r.cur x.rank) (rowDigest r x.root) x.role (total params r x.i)
      (total params r x.j) (rowDigest r x.address) := by
  have public_ := reads _ (List.mem_of_getElem? (i := 0) rfl)
  have flag := reads _ (List.mem_of_getElem? (i := 1) rfl)
  have interfaces := reads _ (List.mem_of_getElem? (i := 2) rfl)
  have seed := reads _ (List.mem_of_getElem? (i := 3) rfl)
  have bind := reads _ (List.mem_of_getElem? (i := 4) rfl)
  have head := reads _ (List.mem_of_getElem? (i := 5) rfl)
  have last := reads _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [emit, need, List.map_cons, List.map_nil, total, live] at public_ flag
  have closed : cell r.cur x.flag = 0 := flag_unique batch stores privacy flag public_
  have opened : cell r.cur (x.flag + 1) = 1 := by
    have z := zeros _ (List.mem_append_left _ List.mem_cons_self)
    simp only [on, total, live, closed, Fin.one_mul] at z
    grind
  have count : total params r x.open_ = 1 := by
    simp only [Addressing.open_, total, live, opened, Fin.one_mul]
  have mask : ∀ n < 8, cell r.cur (x.state + 16 + n) = 0 := by
    intro n hn
    have z := zeros _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_range.mpr hn))))
    simp only [on, total, live, closed, Fin.one_mul] at z
    grind
  refine ⟨public_, rowDigest r x.interfaces, rowDigest r (x.state + 8), ?_, ?_, ?_⟩
  · simpa only [emit, List.map_cons, digest_total, total, count] using interfaces
  · have first := logged_seedStep (route := RecItem.seedRoute x.gate) 272 (.row x.root) x.state
      (setup_negative replay) compress live (by
        simpa only [emit, Addressing.seed, digest, count, Route.seedStep, RecItem.seedRoute, total, live] using seed)
    have second := logged_compressStep (gate := x.gate) (left := x.state) (right := x.interfaces)
      (out := x.state + 8) compress live (by
        simpa only [emit, Addressing.bind, compressStep, count, total, live] using bind)
    rw [read_row] at first
    exact .step (setup_bound replay) (.step first (.step second .done))
  · have first := logged_header (by rfl) compress live head
    have block : (List.range 8).map (fun n => cell r.cur (x.state + 8 + n) + cell r.cur (x.state + 16 + n)) =
        rowDigest r (x.state + 8) :=
      List.map_congr_left fun n hn => by rw [mask n (List.mem_range.mp hn), Fin.add_zero]
    have second := logged_compressStep (params := params) (gate := x.gate) (left := x.state + 24) (right := x.state + 8)
      (out := x.state + 32) compress live (by
        simpa only [emit, Addressing.last, compressStep, List.map_append, List.map_map, Function.comp_def,
          total, digest, block, Limbs.exprs, rowDigest] using last)
    rw [copied live fun e he => zeros e (List.mem_append_right _ he)] at second
    exact .step first (.step second .done)

end VLean.K.Nested.Publication
