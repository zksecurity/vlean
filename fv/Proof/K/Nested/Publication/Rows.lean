import Proof.K.Nested.Publication.Inventory

/-! The rows behind the requests on buses 402 and 409 to 413, and the compressions
that a selected row logs. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (Member on eq need natural)
open Judgment.Normal (Active)
open Header (contains)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {a : Air} {r : Frame} {out : List Event} {m : Member}

/-- An accepted row with a set selector carries the listed content. This does
not need a nonzero multiplicity of any of its providers. -/
theorem active_of_row (batch : Batch key params pvs heights traces events) (content : contains m a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur m.selector = 1) : Active params events m r := by
  simp only [contains, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at content
  obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := content
  exact ⟨live, fun mem => (row_total accepted).1 _ (zeros _ mem),
    fun mem => included _ (L.row_emit accepted (reads _ mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included (splits _ mem) gate).2⟩

theorem publisher_active (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (listed : m ∈ publishers) (member : a ∈ key.circuit.airs)
    (airId : a.id = 242) (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur m.selector = 1) : Active params events m r := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  have content := List.all_eq_true.mp checked.1.1.2 a member
  simp only [airId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at content
  exact active_of_row batch (List.all_eq_true.mp content.1 m listed) accepted included live

theorem header_checked (checked : checkInventory key = true) : Header.checkInventory key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.1.2

theorem privacy_checked (checked : checkInventory key = true) : Privacy.checkInventory key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.2

/-- The provider of a unit request on one of the listed buses. -/
private theorem site_of_sent (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {bus : Nat} {listed : List GroupedExport.Site} {message : List F}
    (at_ : (bus, listed) ∈ sites) (internal : bus ≠ 2) (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ s ∈ listed, ∃ a r out, Answer key params events s a r out ∧
      s.provider.message.map (total params r) = message := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact site_of_request batch (List.all_eq_true.mp checked.1.1.1 _ at_) internal sent

private theorem answer_active (batch : Batch key params pvs heights traces events) {it : Interaction}
    (h : Answer key params events ⟨242, m.selector, it, contains m⟩ a r out) : Active params events m r :=
  active_of_row batch h.checked h.accepted h.included h.live

theorem member_state (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {message : List F} (sent : ((409, message), (1 : F)) ∈ events) :
    ∃ m ∈ [specNil, specMember], ∃ r, Active params events m r ∧ m.message.map (total params r) = message := by
  obtain ⟨s, among, a, r, out, h, eq⟩ := site_of_sent batch checked (listed := [shared specNil, shared specMember])
    (by simp [sites]) (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · exact ⟨_, by simp, r, answer_active batch h, eq⟩
  · exact ⟨_, by simp, r, answer_active batch h, eq⟩

theorem ctor_state (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {message : List F} (sent : ((410, message), (1 : F)) ∈ events) :
    ∃ m ∈ [specCtorNil, specCtorStep], ∃ r, Active params events m r ∧
      m.message.map (total params r) = message := by
  obtain ⟨s, among, a, r, out, h, eq⟩ := site_of_sent batch checked (listed := [shared specCtorNil, shared specCtorStep])
    (by simp [sites]) (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · exact ⟨_, by simp, r, answer_active batch h, eq⟩
  · exact ⟨_, by simp, r, answer_active batch h, eq⟩

theorem root_state (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {message : List F} (sent : ((411, message), (1 : F)) ∈ events) :
    ∃ r, Active params events specRoot r ∧ specRoot.message.map (total params r) = message := by
  obtain ⟨s, among, a, r, out, h, eq⟩ := site_of_sent batch checked (listed := [shared specRoot])
    (by simp [sites]) (by decide) sent
  simp only [List.mem_singleton] at among
  subst among
  exact ⟨r, answer_active batch h, eq⟩

theorem outer_state (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {message : List F} (sent : ((412, message), (1 : F)) ∈ events) :
    ∃ m ∈ outerRows, ∃ r, Active params events m r ∧ m.message.map (total params r) = message := by
  obtain ⟨s, among, a, r, out, h, eq⟩ := site_of_sent batch checked (listed := outerRows.map fun m => single m (gives m))
    (by simp [sites]) (by decide) sent
  obtain ⟨m, listed, rfl⟩ := List.mem_map.mp among
  exact ⟨m, listed, r, answer_active batch h, eq⟩

/-- The anchor of a block comes from its admission row. -/
theorem anchor_row (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {message : List F} (sent : ((402, message), (1 : F)) ∈ events) :
    ∃ r, Active params events admission r ∧ anchor.message.map (total params r) = message := by
  obtain ⟨s, among, a, r, out, h, eq⟩ := site_of_sent batch checked (listed := [single admission anchor])
    (by simp [sites]) (by decide) sent
  simp only [List.mem_singleton] at among
  subst among
  exact ⟨r, answer_active batch h, eq⟩

/-- A state of bus 413 comes from a recursor's row or from a row of one of its rules. -/
theorem inner_state (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {message : List F} (sent : ((413, message), (1 : F)) ∈ events) :
    ∃ m it, (m, it) ∈ [(publishType, typeStart), (publishAux, auxStart), (publishCtor, gives publishCtor),
        (publishRule, gives publishRule)] ∧
      ∃ r, Active params events m r ∧ it.message.map (total params r) = message := by
  obtain ⟨s, among, a, r, out, h, eq⟩ := site_of_sent batch checked (listed := innerSites)
    (by simp [sites]) (by decide) sent
  simp only [innerSites, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl
  · exact ⟨_, typeStart, by simp, r, answer_active batch h, eq⟩
  · exact ⟨_, auxStart, by simp, r, answer_active batch h, eq⟩
  · exact ⟨_, gives publishCtor, by simp, r, answer_active batch h, eq⟩
  · exact ⟨_, gives publishRule, by simp, r, answer_active batch h, eq⟩

/-! ## Digests -/

theorem digest_total (r : Frame) (start : Nat) :
    (digest start).map (total params r) = rowDigest r start := by
  simp only [digest, Limbs.exprs, rowDigest, List.map_map, Function.comp_def, total]

/-- A digest inside a unit record of eight or more columns. -/
theorem cols_digest (r : Frame) (start : Nat) : L.cols r.cur start 8 = rowDigest r start := by
  simp [L.cols, rowDigest, List.range'_eq_map_range, List.map_map, Function.comp_def]

theorem copied {sel dst src : Nat} (live : cell r.cur sel = 1)
    (zero : ∀ e ∈ copies sel dst src, total params r e = 0) : rowDigest r dst = rowDigest r src := by
  refine List.map_congr_left fun i hi => ?_
  have z := zero _ (List.mem_map_of_mem hi)
  simp only [eq, on, total, live, Fin.one_mul] at z
  grind

private theorem feed_zero (d : Digest) (len : d.length = 8) : List.zipWith (· + ·) d zero = d := by
  apply List.ext_getElem (by simp [len, zero])
  intro i _ _
  simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]

/-- The logged compression of a header. -/
theorem logged_header {sel state : Nat} {fields : List Swirl.Expr} (width : fields.length = 8)
    (compress : UnitCompressLogged log events) (live : cell r.cur sel = 1)
    (sent : emit params r (headerCall sel fields state) ∈ events) :
    (⟨zero, fields.map (total params r), rowDigest r state⟩ : Call) ∈ log := by
  have event : ((2, zero ++ fields.map (total params r) ++ rowDigest r state), (1 : F)) ∈ events := by
    simpa only [emit, headerCall, need, List.map_append, List.map_replicate, total, zero, live,
      digest_total] using sent
  have call := compress _ _ _ (by decide) (by simp [width]) (by simp [rowDigest]) event
  rwa [feed_zero _ (by simp [rowDigest])] at call

/-- One compression that an active row lists. -/
theorem compressed (h : Active params events m r) {left right out : Nat}
    (compress : UnitCompressLogged log events) (mem : compressStep m.selector left right out ∈ m.reads) :
    (⟨rowDigest r left, rowDigest r right, rowDigest r out⟩ : Call) ∈ log :=
  logged_compressStep compress h.live (h.send mem)

theorem opened (h : Active params events m r) {state : Nat}
    {fields : List Swirl.Expr} (compress : UnitCompressLogged log events) (width : fields.length = 8)
    (mem : headerCall m.selector fields state ∈ m.reads) :
    (⟨zero, fields.map (total params r), rowDigest r state⟩ : Call) ∈ log :=
  logged_header width compress h.live (h.send mem)

theorem copy_eq (h : Active params events m r) {dst src : Nat}
    (mem : ∀ e ∈ copies m.selector dst src, e ∈ m.zeros) : rowDigest r dst = rowDigest r src :=
  copied h.live fun e he => h.zero (mem e he)

end VLean.K.Nested.Publication
