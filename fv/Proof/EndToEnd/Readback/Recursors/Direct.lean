import Proof.EndToEnd.Readback.Recursors.Direct.Row

/-! The recursor names of the blocks of AIR 213 and AIR 214. In a decoded
block of the empty rule or of a direct rule, the address of the recursor is
linked to the address of the former with suffix number zero. If every link of
the log is a name extension by its suffix, the blocks satisfy the premise
`suffix` of `K.History.Direct.Inputs`.

A decoded direct block does not record its header row. The request that closes
its constructor loop is answered by a constructor row, since the block has a
constructor, and each constructor row requests the header of its key. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Recursors.Direct
open Swirl J0 K K.Expressions K.ExportCore
open K.Judgment.Normal (Active provider_of_request)
open K.Family.DirectBatch (DirectBlock)
open K.History.Direct (Decoded Checks)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : History.Batch key params log}
  {ids : History.Assignment}

/-- Some constructor row of a direct block requests the header at its key. -/
theorem header_requested (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) {K : Family.Constructors.Key} {last first : F}
    (x : DirectBlock b ids K last first) :
    ∃ rest, ((52, K.fields ++ rest), (1 : F)) ∈ b.events := by
  have set := checks.direct.setting layout setup b ids
  obtain ⟨_, close⟩ := x.decoded.closing
  obtain ⟨_, sent⟩ := close.loop
  have nonempty := x.decoded.header.nonempty
  obtain ⟨m, among, r, live, message⟩ := provider_of_request b.evaluated
    (Family.Constructors.bus_of_inventory set.checked (bus := 51)
      (members := Family.Constructors.loopMembers) (by simp [Family.Constructors.buses])) (by decide) sent
  obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
  simp only [Family.Constructors.loopMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl <;>
    simp only [Family.Constructors.nullary, Family.Constructors.unary, Family.Constructors.field,
      Family.Constructors.start, List.map_cons, total, Family.Constructors.Key.fields, List.cons_append,
      List.nil_append, List.cons.injEq] at message <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, array, _⟩ := message
  · exact ⟨_, live.request (bus := 52) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 21, c 20,
      c 267, c 268, c 269, c 270, c 271, c 272, c 273, c 274]) (by decide)⟩
  · exact ⟨_, live.request (bus := 52) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 21, c 20,
      c 379, c 380, c 381, c 382, c 383, c 384, c 385, c 386]) (by decide)⟩
  · exact ⟨_, live.request (bus := 52) (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 22, c 20,
      c 353, c 354, c 355, c 356, c 357, c 358, c 359, c 360]) (by decide)⟩
  · have empty := Family.Constructors.list_nil set.store live (id := 13) (start := 16) (by decide)
      (by decide)
    rw [array] at empty
    dsimp only at nonempty
    rw [empty] at nonempty
    exact absurd nonempty (Nat.lt_irrefl 0)

/-- **The header row of a direct block.** It is a row of one of the two rules
at the two slots of the block. -/
theorem header_row (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (rows : checkInventory key = true) {K : Family.Constructors.Key}
    {last first : F} (x : DirectBlock b ids K last first) :
    ∃ t r, Active params b.events (header t) r ∧ cell r.cur 8 = K.former ∧
      cell r.cur 48 = K.recursor := by
  obtain ⟨rest, sent⟩ := header_requested layout setup checks x
  obtain ⟨m, among, r, live, message⟩ := provider_of_request b.evaluated rows (by decide) sent
  simp only [headers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    simp only [header, List.map_cons, List.cons_append, total, Family.Constructors.Key.fields,
      List.cons.injEq] at message
  · exact ⟨_, r, live, message.1, message.2.1⟩
  · exact ⟨_, r, live, message.1, message.2.1⟩

/-- **The link of every member.** In a decoded block of the empty rule or of a
direct rule, the former and the recursor of each member have addresses that
the log links with suffix number zero. -/
theorem links (layout : History.Layout key) (setup : History.Setup params log) (checks : Checks key)
    (rows : checkInventory key = true) (s : Decoded b ids) :
    ∀ m ∈ s.block.members, ∃ p q : J0.Digest,
      ids.slot p = m.former.index ∧ ids.slot q = m.recursor.index ∧ Link log p q 0 := by
  intro m mem
  cases s with
  | empty y own =>
    obtain ⟨_, replay⟩ := setup.replay
    have active := Decoded.active checks y own
    have hashes := Family.Empty.commitment_of_active replay setup.functional b.logged b.evaluated
      checks.empty.privacy active
    cases List.mem_singleton.mp mem
    refine ⟨Address.read b.w.traces (cell y.frame.cur 8), Address.read b.w.traces (cell y.frame.cur 35),
      rfl, rfl, ?_⟩
    rw [Family.Empty.former_read b.evaluated active, Family.Empty.recursor_read b.evaluated active]
    exact link_of_root hashes.root hashes.interface hashes.former hashes.recursor
  | direct x =>
    obtain ⟨t, r, live, former, recursor⟩ := header_row layout setup checks rows x
    cases List.mem_singleton.mp mem
    refine ⟨Address.read b.w.traces _, Address.read b.w.traces _, rfl, rfl, ?_⟩
    rw [← former, ← recursor]
    exact link_of_row setup b.logged b.evaluated layout.privacy live

/-- **The premise `suffix` of `K.History.Direct.Inputs`.** The assignment
names both constants of a member, so it is enough that each link of the log
extends the name of the parent by the suffix of its number. -/
theorem suffix_of_links (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (rows : checkInventory key = true)
    (extends_ : ∀ p q n, Link log p q n →
      ids.name (ids.slot q) = .str (ids.name (ids.slot p)) (suffix n)) (s : Decoded b ids) :
    ∀ m ∈ s.block.members, m.recursor.name = .str m.former.name "rec" := by
  intro m mem
  obtain ⟨p, q, former, recursor, link⟩ := links layout setup checks rows s m mem
  obtain ⟨raw, _, rfl⟩ := List.mem_map.mp mem
  have named := extends_ p q 0 link
  rw [former, recursor] at named
  exact named

end VLean.EndToEnd.Recursors.Direct

#print axioms VLean.EndToEnd.Recursors.Direct.link_of_row
#print axioms VLean.EndToEnd.Recursors.Direct.header_row
#print axioms VLean.EndToEnd.Recursors.Direct.links
#print axioms VLean.EndToEnd.Recursors.Direct.suffix_of_links
