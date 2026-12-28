import Proof.K.AxiomSets.Direct.Layout
import Proof.K.AxiomSets.Expression
import Proof.K.Family.Constructors.Step
import Proof.K.Family.Empty.Rows

/-! The sets that the rows of the direct rules fix as empty. A published
member's slot carries a set whose digest is that of the reserved set 0. The
members of a block are found from the request that closes its constructor
loop: the loop rows give the slots in the constructor array, and each of them
requests the header row, which gives the former and the recursor. -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace VLean.K.AxiomSets.DirectSupport
open Swirl Expressions Core
open LevelNorm (Member on eq need)
open Judgment.Normal (Active provider_of_request)
open Family.Constructors (Setting StepShape node_const list_nil list_snoc fields_of_live)
open Expression (SlotRecord)
open VLean.K.AxiomSets.Union (OpensBelow)
open ExportCore (paramDigest rowDigest)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The set opens to the empty list. It is below every bound. -/
def EmptySet (events : List Event) (log : J0.Log) (ax : F) : Prop :=
  ∃ len opened digest, Reads events ax len opened digest ∧ Opens log [] digest

/-- A slot record whose set is empty. -/
def EmptySlot (events : List Event) (log : J0.Log) (id : F) : Prop :=
  ∃ kind ax, SlotRecord events id kind ax ∧ EmptySet events log ax

theorem EmptySet.below {events : List Event} {log : J0.Log} {ax : F} (h : EmptySet events log ax)
    (bound : List J0.Digest) : OpensBelow events log ax bound := by
  obtain ⟨len, opened, digest, read, empty⟩ := h
  exact ⟨len, opened, digest, [], read, empty, .nil, List.nil_subset _⟩

theorem EmptySlot.below {events : List Event} {log : J0.Log} {id : F} (h : EmptySlot events log id)
    (d : Decoders) (bound : List J0.Digest) : Expression.SlotBelow d events log bound (d.slot id) := by
  obtain ⟨kind, ax, record, empty⟩ := h
  exact ⟨id, kind, ax, record, rfl, empty.below bound⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {d : Decoders} {r : Frame} {m : Member} {sites : List Site}

/-- A row with its sites is a row of the original inventory. -/
theorem row_of_publishing (h : Active params events (publishing m sites) r) :
    Active params events m r :=
  ⟨h.live, fun mem => h.zero (List.mem_append_left _ mem),
    fun mem => h.send (List.mem_append_left _ mem), h.bound⟩

theorem read_of_live (live : Active params events m r) {id : Swirl.Expr} {start : Nat}
    (mem : setAt m.selector id start ∈ m.reads) :
    Reads events (total params r id) (cell r.cur start) (cell r.cur (start + 1))
      (rowDigest r (start + 2)) := by
  simpa only [Reads, List.map_cons, total, words_eval] using live.request mem

/-- The slot's set at a site has the digest of the reserved empty set. -/
theorem empty_of_site (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (setup : SetupLogged params log)
    (h : Active params events (publishing m sites) r) {s : Site} (site : s ∈ sites) :
    EmptySet events log (cell r.cur s.ax) := by
  have reads {it : Interaction} (mem : it ∈ s.reads m.selector) : it ∈ (publishing m sites).reads :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, site, mem⟩)
  have own := read_of_live h (id := c s.ax) (start := s.own) (reads List.mem_cons_self)
  have empty := read_of_live h (id := k 0) (start := s.empty)
    (reads (List.mem_cons_of_mem _ List.mem_cons_self))
  have same : rowDigest r (s.own + 2) = rowDigest r (s.empty + 2) :=
    equalWords_sound (params := params) (gate := c m.selector) (rhs := fun i => c (s.empty + 2 + i)) h.live
      (fun poly mem => h.zero (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, site, mem⟩)))
  exact ⟨_, _, _, own, same ▸ (empty_of_read batch inventory setup empty).2⟩

/-- The slot read at `start` whose set is at a site. -/
theorem emptySlot_of_site (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (setup : SetupLogged params log)
    (h : Active params events (publishing m sites) r) {s : Site} (site : s ∈ sites) {id start : Nat}
    (mem : Family.Constructors.slot m.selector id start ∈ m.reads) (col : s.ax = start + 5) :
    EmptySlot events log (cell r.cur id) := by
  refine ⟨cell r.cur start, cell r.cur s.ax, ?_, empty_of_site batch inventory setup h site⟩
  rw [col]
  exact ⟨cell r.cur (start+1), cell r.cur (start+2), cell r.cur (start+3), cell r.cur (start+4),
    cell r.cur (start+6), L.cols r.cur (start+7) 16, fields_of_live (row_of_publishing h) mem⟩

theorem loop_checked (rows : checkInventory key = true) : Judgment.Normal.checkBus key 51 loop = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rows).1).1).1

theorem headers_checked (rows : checkInventory key = true) :
    Judgment.Normal.checkBus key 52 headers = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rows).1).1).2

theorem field_checked (rows : checkInventory key = true) :
    Judgment.Normal.checkBus key 54 [fieldType] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rows).1).2

theorem empty_matches (rows : checkInventory key = true) {a : Air} (member : a ∈ key.circuit.airs)
    (id : a.id = 213) : emptyRule.matches a = true := by
  have at_air := List.all_eq_true.mp (Bool.and_eq_true_iff.mp rows).2 a member
  simpa [id] using at_air

/-- The former and the recursor of the header at one key are published with
the empty set. -/
theorem ends_of_request (batch : Batch key params pvs heights traces events)
    (rows : checkInventory key = true) (inventory : AxiomSets.checkInventory key = true)
    (setup : SetupLogged params log) {K : Family.Constructors.Key} {rest : List F}
    (sent : ((52, K.fields ++ rest), (1 : F)) ∈ events) :
    EmptySlot events log K.former ∧ EmptySlot events log K.recursor := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request batch (headers_checked rows) (by decide) sent
  obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
  simp only [headers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    simp only [publishing, Family.Constructors.admDirect, Family.Constructors.admProp, List.map_cons, total,
      Family.Constructors.Key.fields, List.cons_append, List.nil_append, List.cons.injEq] at message <;>
    obtain ⟨rfl, rfl, _⟩ := message
  · exact ⟨emptySlot_of_site batch inventory setup live (s := ⟨14, 272, 282⟩) (start := 9)
        List.mem_cons_self (by decide) rfl,
      emptySlot_of_site batch inventory setup live (s := ⟨54, 358, 282⟩) (start := 49)
        (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) rfl⟩
  · exact ⟨emptySlot_of_site batch inventory setup live (s := ⟨14, 275, 285⟩) (start := 9)
        List.mem_cons_self (by decide) rfl,
      emptySlot_of_site batch inventory setup live (s := ⟨54, 361, 285⟩) (start := 49)
        (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) rfl⟩

/-- **The empty rule.** An export row publishes both of its slots with the
empty set. -/
theorem ends_of_empty (batch : Batch key params pvs heights traces events)
    (rows : checkInventory key = true) (inventory : AxiomSets.checkInventory key = true)
    (setup : SetupLogged params log) {route : ExportCore.Route} {a : Air} {out : List Event}
    (member : a ∈ key.circuit.airs) (provider : ExportCore.ActiveRow route a params r out events)
    (own : Family.Empty.IsRoute route) :
    EmptySlot events log (cell r.cur 8) ∧ EmptySlot events log (cell r.cur 35) := by
  have ok := empty_matches rows member (provider.airId.trans own.1)
  have on := provider.live
  rw [own.2] at on
  have live : Active params events (publishing Family.Empty.rule emptySites) r :=
    ⟨on, fun mem => (row_total provider.accepted).1 _ (emptyRule.zero_mem ok mem),
      fun mem => provider.included _ (L.row_emit provider.accepted (emptyRule.read_mem ok mem)),
      fun mem gate => (Range.split_of_row batch.bounds provider.accepted provider.included
        (emptyRule.split_mem ok mem) gate).2⟩
  have slots := Family.Empty.slots_of_active (row_of_publishing live)
  exact ⟨⟨_, _, ⟨_, _, _, _, _, _, slots.former⟩,
      empty_of_site batch inventory setup live (s := ⟨14, 266, 276⟩) List.mem_cons_self⟩,
    ⟨_, _, ⟨_, _, _, _, _, _, slots.recursor⟩,
      empty_of_site batch inventory setup live (s := ⟨41, 352, 276⟩)
        (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩

/-- An entry of the constructor array names a slot with the empty set. -/
def EmptyEntry (events : List Event) (log : J0.Log) (d : Decoders) (e : VLean.Expr) : Prop :=
  ∃ id us, EmptySlot events log id ∧ e = .const (d.slot id) us

local macro "listed" shape:ident : tactic => `(tactic| (cases $shape:ident <;> decide))

/-- One constructor row: it requests the header at its key and the loop
before it, and it adds one entry at the slot in column 13. -/
theorem entry_of_row (set : Setting key params pvs heights traces events d) {s l isK flag : Nat}
    {out count : Swirl.Expr} (shape : StepShape m s l isK flag out count) (live : Active params events m r)
    (own : EmptySlot events log (cell r.cur 13)) :
    let fields := [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8, cell r.cur 12,
      cell r.cur 11]
    (∃ rest, ((52, fields ++ rest), (1 : F)) ∈ events) ∧
      (∃ rest, ((51, fields ++ cell r.cur isK :: cell r.cur 9 :: rest), (1 : F)) ∈ events) ∧
      (cell r.cur 9).val < (cell r.cur 16).val ∧ ∃ e, EmptyEntry events log d e ∧
        Arrays.readArray d traces (cell r.cur 16) = Arrays.readArray d traces (cell r.cur 9) ++ [e] := by
  intro fields
  have store := set.store
  have grown := list_snoc store live (id := 16) (start := l) (by listed shape) (by listed shape)
  rw [show cell r.cur (l+1) = cell r.cur 9 from live.column (rhs := c 9) (by listed shape),
    show cell r.cur (l+2) = cell r.cur 14 from live.column (rhs := c 14) (by listed shape)] at grown
  have entry := node_const store live (id := 14) (start := 151+s) (by listed shape) (by listed shape)
  rw [show cell r.cur (151 + s + 1) = cell r.cur 13 from live.column (rhs := c 13) (by listed shape)] at entry
  refine ⟨?_, ?_, grown.1, _, ⟨_, _, own, entry⟩, grown.2⟩
  · cases shape
    · exact ⟨_, live.request (bus := 52) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 21, c 20,
        c 267, c 268, c 269, c 270, c 271, c 272, c 273, c 274]) (by decide)⟩
    · exact ⟨_, live.request (bus := 52) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 21, c 20,
        c 379, c 380, c 381, c 382, c 383, c 384, c 385, c 386]) (by decide)⟩
    · exact ⟨_, live.request (bus := 52) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 22, c 20,
        c 353, c 354, c 355, c 356, c 357, c 358, c 359, c 360]) (by decide)⟩
  · cases shape
    · exact ⟨_, live.request (bus := 51) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 234, c 9,
        c 10, c 18, c 217, c 218, c 219, c 220, c 221, c 222, c 223, c 224, c 225, c 226, c 227, c 228,
        c 229, c 230, c 231, c 232, c 233]) (by decide)⟩
    · exact ⟨_, live.request (bus := 51) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 330, c 9,
        c 10, c 18, c 313, c 314, c 315, c 316, c 317, c 318, c 319, c 320, c 321, c 322, c 323, c 324,
        c 325, c 326, c 327, c 328, c 329]) (by decide)⟩
    · exact ⟨_, live.request (bus := 51) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 296, c 9,
        c 10, c 18, c 279, c 280, c 281, c 282, c 283, c 284, c 285, c 286, c 287, c 288, c 289, c 290,
        c 291, c 292, c 293, c 294, c 295]) (by decide)⟩

/-- **The members of a loop.** Every entry in the array of a loop request has
a slot with the empty set. If there is an entry, so do the former and the
recursor of the key. -/
theorem members_of_loop (set : Setting key params pvs heights traces events d)
    (rows : checkInventory key = true) (inventory : AxiomSets.checkInventory key = true)
    (setup : SetupLogged params log) {K : Family.Constructors.Key} {isK xs : F} {rest : List F}
    (sent : ((51, K.fields ++ isK :: xs :: rest), (1 : F)) ∈ events) :
    (∀ e ∈ Arrays.readArray d traces xs, EmptyEntry events log d e) ∧
      (Arrays.readArray d traces xs ≠ [] →
        EmptySlot events log K.former ∧ EmptySlot events log K.recursor) := by
  have batch := set.store.batch
  induction rank : xs.val using Nat.strong_induction_on generalizing isK xs rest with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request batch (loop_checked rows) (by decide) sent
    have grow {base : Member} {s l isK' flag : Nat} {out count : Swirl.Expr}
        (shape : StepShape base s l isK' flag out count) (live : Active params events base r)
        (own : EmptySlot events log (cell r.cur 13))
        (fields : K.fields = [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
          cell r.cur 12, cell r.cur 11]) (array : xs = cell r.cur 16) :
        (∀ e ∈ Arrays.readArray d traces xs, EmptyEntry events log d e) ∧
          (Arrays.readArray d traces xs ≠ [] →
            EmptySlot events log K.former ∧ EmptySlot events log K.recursor) := by
      obtain ⟨⟨_, header⟩, ⟨_, prior⟩, smaller, e, entry, grown⟩ := entry_of_row set shape live own
      rw [← fields] at header prior
      rw [← array] at smaller grown
      refine ⟨?_, fun _ => ends_of_request batch rows inventory setup header⟩
      rw [grown]
      intro x mem
      rcases List.mem_append.mp mem with old | new
      · exact (ih _ (rank ▸ smaller) prior rfl).1 x old
      · exact List.mem_singleton.mp new ▸ entry
    obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
    simp only [loop, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl <;>
      simp only [publishing, Family.Constructors.nullary, Family.Constructors.unary,
        Family.Constructors.field, Family.Constructors.start, List.map_cons, total,
        Family.Constructors.Key.fields, List.cons_append, List.nil_append, List.cons.injEq] at message <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := message
    · exact grow .nullary (row_of_publishing live) (emptySlot_of_site batch inventory setup live
        (s := ⟨77, 341, 351⟩) (start := 72) List.mem_cons_self (by decide) rfl) rfl rfl
    · exact grow .unary (row_of_publishing live) (emptySlot_of_site batch inventory setup live
        (s := ⟨77, 453, 463⟩) (start := 72) List.mem_cons_self (by decide) rfl) rfl rfl
    · exact grow .field (row_of_publishing live) (emptySlot_of_site batch inventory setup live
        (s := ⟨78, 427, 437⟩) (start := 73) List.mem_cons_self (by decide) rfl) rfl rfl
    · have empty := list_nil set.store live (id := 13) (start := 16) (by decide) (by decide)
      rw [empty]
      exact ⟨by simp, fun some => absurd rfl some⟩

/-- **The field type.** The row that checks a field reads the record of the
field's type with an empty set. -/
theorem domain_of_request (batch : Batch key params pvs heights traces events)
    (rows : checkInventory key = true) (setup : SetupLogged params log) {former ctor domain rank : F}
    (sent : ((54, [former, ctor, domain, rank]), (1 : F)) ∈ events) :
    ∃ kind x y z lbr fvb lpb ax,
      ((3, [domain, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events ∧ EmptySet events log ax := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request batch (field_checked rows) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  simp only [fieldType, Family.Constructors.ctorField, List.map_cons, List.map_nil, total,
    List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl⟩ := message
  have own := read_of_live live (id := c 12) (start := 124) List.mem_cons_self
  have same : rowDigest r 126 = paramDigest params 352 :=
    equalWords_sound (params := params) (gate := c 3) (rhs := fun i => .param (352 + 2 * i)) live.live
      (fun poly mem => live.zero ((by decide :
        ∀ p ∈ equalWords (c 3) 126 fun i => .param (352 + 2 * i), p ∈ fieldType.zeros) poly mem))
  exact ⟨_, _, _, _, _, _, _, _, fields_of_live live (bus := 3) (width := 8) (id := 4) (start := 5) (by decide),
    _, _, _, own, same ▸ setup.empty⟩

end VLean.K.AxiomSets.DirectSupport
