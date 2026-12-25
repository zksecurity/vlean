import Proof.K.Family.Common.Inventory
import Proof.K.Family.Relative.Roots
import Proof.K.Family.Parent

/-! One admission for each rank, and one block root for each admission.

The interface roots request each rank at most once, because their ranks increase
along the trace. Every count on bus 131 is zero, one or minus one, so one site at
most provides a rank. A site of AIR 213 determines its row, and the register
determines the rule and the columns of the root. A site of AIR 242 determines the
row of the certificate. This row has the span of the block, and the first rank of
the span determines the header row and its tables. The root opens to the names and
to the relative type digests of these tables, so it is unique too. -/

set_option autoImplicit false
namespace VLean.K.Family.Common
open Swirl J0 Expressions ExportCore
open Nested.Header (Site RowAt Emits hdr adm Recovers Tables Single provider_unique)
open Nested.Publication (RootOpens)

open private admission_request_unique anchor_event from Proof.K.Nested.Header.Anchor
open private admission_check from Proof.K.Family.Seal.Rows

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {arena : Nat → Vector F 8} {q : F} {root root' : Digest} {s s' : Site}

/-- The site admits the rank `q` for a block with this root. -/
inductive Admits (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (log : Log) (q : F) (root : Digest) : Site → Prop
  /-- A direct family or the seal of a staged block, with the root in its own row. -/
  | row {x : Port} {j : Nat} {a : Air} {r : Frame} : x ∈ ports → RowAt key pvs traces 213 j a r →
      Emits key params pvs traces ⟨213, j, x.register⟩ ((131, [q]), -1) → rowDigest r x.root = root →
      Admits key params pvs traces events log q root ⟨213, j, x.register⟩
  /-- The certificate of a nested block. The root opens to the tables of its header. -/
  | nested {j i : Nat} {r h : Frame} {T : Tables} {axioms : F} :
      Nested.Header.Row key params pvs traces events adm j r →
      Emits key params pvs traces ⟨242, j, 1799⟩ ((131, [q]), -1) →
      Nested.Header.Row key params pvs traces events hdr i h → cell h.cur 80 = cell r.cur 74 →
      Recovers key params pvs traces events h T → RootOpens log events h T root axioms →
      Admits key params pvs traces events log q root ⟨242, j, 1799⟩

theorem Admits.emits (h : Admits key params pvs traces events log q root s) :
    Emits key params pvs traces s ((131, [q]), -1) := by
  cases h with
  | row _ _ give _ => exact give
  | nested _ give _ _ _ _ => exact give

theorem admission_single (batch : Batch key params pvs heights traces events)
    (header : Nested.Header.checkInventory key = true) : Single events 131 := by
  simp only [Nested.Header.checkInventory, Nested.Header.checkAdmission, Bool.and_eq_true] at header
  exact Nested.Header.single_of_check batch header.1.2.1.1.1

/-- One site at most admits a rank, whatever the kind of the block. -/
theorem admission_unique (batch : Batch key params pvs heights traces events)
    (header : Nested.Header.checkInventory key = true)
    (h : Emits key params pvs traces s ((131, [q]), -1))
    (h' : Emits key params pvs traces s' ((131, [q]), -1)) : s = s' :=
  provider_unique batch (admission_single batch header) (by decide)
    (fun _ _ => admission_request_unique batch header) h h'

/-- A rank has one block root. -/
theorem Admits.root_eq (batch : Batch key params pvs heights traces events)
    (header : Nested.Header.checkInventory key = true) (typed : Nested.Publication.BlockHashes events)
    (functional : Functional log) (h : Admits key params pvs traces events log q root s)
    (h' : Admits key params pvs traces events log q root' s') : root = root' := by
  have site := admission_unique batch header h.emits h'.emits
  cases h with
  | row listed at_ _ eq =>
    cases h' with
    | row listed' at' _ eq' =>
      simp only [Site.mk.injEq, true_and] at site
      obtain ⟨rfl, register⟩ := site
      obtain rfl := port_eq listed listed' register
      obtain ⟨_, rfl⟩ := at_.unique at'
      exact eq.symm.trans eq'
    | nested => simp at site
  | nested own _ block first tables opened =>
    cases h' with
    | row => simp at site
    | nested own' _ block' first' tables' opened' =>
      simp only [Site.mk.injEq, true_and, and_true] at site
      subst site
      obtain rfl := own.frame_eq own'
      obtain rfl := Nested.Header.hdr_unique batch header block block' (first.trans first'.symm)
      obtain rfl := block.frame_eq block'
      obtain rfl := tables.unique tables' batch header
      exact opened.same batch typed functional opened'

/-! ## The admitting rows -/

/-- A selected row of a direct rule admits its rank. -/
theorem admits_direct (checked : checkInventory key = true) {x : Port} (listed : x ∈ directs) {j : Nat} {a : Air}
    {r : Frame} (at_ : RowAt key pvs traces 213 j a r) (live : cell r.cur x.gate = 1) :
    Admits key params pvs traces events log (cell r.cur x.rank) (rowDigest r x.root) ⟨213, j, x.register⟩ := by
  refine .row (List.mem_cons_of_mem _ listed) at_ ?_ rfl
  have give := Seal.emits_register (params := params) at_ (List.all_eq_true.mp checked x listed)
  simpa only [emit, Port.interaction, List.map_cons, List.map_nil, total, live] using give

/-- The seal of a staged block admits its rank. Every seal is public. -/
theorem admits_seal (batch : Batch key params pvs heights traces events)
    (checked : Seal.checkInventory key = true) {j : Nat} {r : Frame}
    (h : Seal.Row key params pvs traces events Seal.group j r) :
    Admits key params pvs traces events log (cell r.cur 90) (rowDigest r 101) ⟨213, j, 302⟩ := by
  obtain ⟨a, at_⟩ := h.place
  refine .row (x := sealed) List.mem_cons_self at_ ?_ rfl
  have give := Seal.emits_register (params := params) (i := 213) at_ (admission_check checked)
  have live : cell r.cur 4 = 1 := h.active.live
  have opened := h.active.poly (e := .sub (.add (k 1) (.mul (c 117) (k (-1)))) (c 118)) (by decide)
  simp only [total, Seal.seal_public batch checked h] at opened
  have one : cell r.cur 118 = 1 := by grind
  simp only [emit, Seal.admissionGive, total, live, one, List.map_cons, List.map_nil, Fin.mul_one] at give
  exact give

/-- The header of a nested block has its certificate at the same rank. -/
theorem certificate_of_header (batch : Batch key params pvs heights traces events)
    (header : Nested.Header.checkInventory key = true) {i : Nat} {h : Frame}
    (block : Nested.Header.Row key params pvs traces events hdr i h) :
    ∃ j r, Nested.Header.Row key params pvs traces events adm j r ∧ cell r.cur 56 = cell h.cur 56 ∧
      cell r.cur 74 = cell h.cur 80 ∧ cell r.cur 132 = cell h.cur 167 := by
  have sent := block.active.request (bus := 402) (message := [c 56, c 80, c 167]) (by decide)
  obtain ⟨s, asked⟩ := Nested.Header.emits_of_mem batch.evaluation sent
  have list := header
  simp only [Nested.Header.checkInventory, Nested.Header.checkAnchor, Bool.and_eq_true] at list
  obtain ⟨s', give⟩ := Nested.Header.provided_of_requested batch
    (Nested.Header.single_of_check batch list.1.1.2.1.1) (by decide) asked
  obtain ⟨r, one | ⟨_, _, row, msg⟩⟩ := anchor_event batch header give (by decide)
  · exact absurd one.1 (by decide)
  simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  exact ⟨_, r, row, msg.1.symm, msg.2.1.symm, msg.2.2.symm⟩

/-- The rank in the header of a nested block is admitted for every root that opens
to the tables of the header. -/
theorem admits_nested (batch : Batch key params pvs heights traces events)
    (header : Nested.Header.checkInventory key = true) {i : Nat} {h : Frame} {T : Tables} {axioms : F}
    (block : Nested.Header.Row key params pvs traces events hdr i h)
    (tables : Recovers key params pvs traces events h T) (opened : RootOpens log events h T root axioms) :
    ∃ s, Admits key params pvs traces events log (cell h.cur 167) root s := by
  obtain ⟨j, r, row, _, first, rank⟩ := certificate_of_header batch header block
  refine ⟨_, .nested row ?_ block first.symm tables opened⟩
  simp only [Nested.Header.checkInventory, Nested.Header.checkAdmission, Bool.and_eq_true] at header
  have give := row.emits (n := 1799) (it := Nested.Header.admissionGive) header.1.2.2
  have live : cell r.cur 51 = 1 := row.active.live
  simpa only [emit, Nested.Header.admissionGive, List.map_cons, List.map_nil, total, live, rank] using give

end VLean.K.Family.Common
