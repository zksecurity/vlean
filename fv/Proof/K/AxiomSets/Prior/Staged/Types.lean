import Proof.K.AxiomSets.Prior
import Proof.K.History.Stage.SealTypes

/-! The types of an ordinary staged block. A member row checks the type of
its recursor, a constructor row the type of its constructor, and a row on bus
65 the type of the member. All three ranks are below the last rank of the
seal. A type read below this rank belongs to a slot that is complete before
the seal, or to a slot of the block itself. The seal rows decide which. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Prior.Staged
open Swirl Core.Families Expressions JudgmentRouting
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open TermAdmission (References)
open Family (Seal.Row Seal.Block Seal.Entry)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- A slot with a record of final rank below the seal, or an entry of the block. -/
def Known {key : OracleCircuit} {params : Array F} {log : J0.Log} (b : History.Batch key params log)
    (ids : History.Assignment) (r : Frame) (es : List Seal.Entry) (i : Nat) : Prop :=
  Prior b ids (cell r.cur 90).val i ∨ ∃ e ∈ (b.familyBlock ids r es).entries, e.constant.index = i

/-! ### The Check providers -/

section Rows
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry} {i j : Nat}

/-- The term at `x` has a Check provider of rank below `limit`. -/
def Checked (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (limit : Nat) (x : F) : Prop :=
  ∃ y q : F, q.val < limit ∧ HasProvider key params pvs traces events 18 [x, y, q]

/-- A request on bus 65 is answered by a row that checks the type of the slot
below the first rank of the span. -/
theorem formation_checked (sup : Family.Tele.Support key params pvs heights traces events d)
    (checked : Family.Tele.checkFormation key = true) (spans : Spans.checkInventory key = true)
    {block s last rank : F} (sent : ((65, [block, s, last, rank]), (1 : F)) ∈ events)
    {kind arity type : F} {tail : List F}
    (record : ((7, s :: kind :: arity :: type :: tail), (1 : F)) ∈ events) :
    Checked key params pvs traces events last.val type := by
  have batch := sup.store.batch
  obtain ⟨m, among, f, live, message⟩ := provider_of_request batch
    (Bool.and_eq_true_iff.mp checked).1 (by decide : 65 ≠ 2) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  simp only [Family.Tele.formation, List.map_cons, List.map_nil, total, List.cons.injEq, and_true]
    at message
  obtain ⟨rfl, rfl, rfl, rfl⟩ := message
  obtain ⟨_, staged, _⟩ := Spans.staged_bounds batch spans
    (live.request (bus := 59) (message := [k 1, c 17, c 72, c 60]) (by decide))
  have slot := live.record (bus := 7) (start := 24) (width := 24) (by decide)
  have fields := Nested.Publication.record_agree batch (by decide) record slot
  have same : type = cell f.cur 27 := (List.cons.inj (List.cons.inj (List.cons.inj fields).2).2).1
  obtain ⟨bound, provider⟩ := sup.routing.ranked (bus := 18) (pre := [cell f.cur 27, cell f.cur 8])
    (by decide) (live.request (bus := 18) (message := [c 27, c 8, c 82]) (by decide))
  have lt := live.child_lt (parent := 72) (child := 82) (lo := 83) (hi := 84) (by decide)
    (by decide) bound
  exact same ▸ ⟨_, _, lt.trans staged, provider⟩

/-- The type of a member. -/
theorem former_checked (sup : Family.Member.Support key params pvs heights traces events d)
    (checks : Family.Assembly.Checks key) (sealed : Seal.Block key params pvs d traces events r es)
    (at_ : es[i]? = some e) :
    Checked key params pvs traces events (cell r.cur 90).val (cell e.row.2.cur 32) := by
  have live := Family.Decoded.active checks.member sup.tele.store.batch (sealed.rows.entry at_).1
  have parts := checks.constructor.tele
  simp only [Family.Tele.checkInventory, Bool.and_eq_true] at parts
  rw [← (Family.Decoded.shared_at sealed.rows at_).rank]
  exact formation_checked sup.tele parts.1.1.1.2 (Family.Seal.spans_check checks.seal_)
    (live.request (bus := 65) (message := [c 22, c 29, c 372, c 76]) (by decide))
    (live.record (bus := 7) (start := 29) (width := 24) (by decide))

/-- The type of the recursor of a member. -/
theorem recursor_checked (sup : Family.Member.Support key params pvs heights traces events d)
    (checks : Family.Assembly.Checks key) (sealed : Seal.Block key params pvs d traces events r es)
    (at_ : es[i]? = some e) :
    Checked key params pvs traces events (cell r.cur 90).val (cell e.row.2.cur 236) := by
  have live := Family.Decoded.active checks.member sup.tele.store.batch (sealed.rows.entry at_).1
  obtain ⟨bound, provider⟩ := sup.tele.routing.ranked (bus := 18)
    (pre := [cell e.row.2.cur 236, cell e.row.2.cur 260]) (by decide)
    (live.request (bus := 18) (message := [c 236, c 260, c 477]) (by decide))
  have lt := live.child_lt (parent := 372) (child := 477) (lo := 478) (hi := 479) (by decide)
    (by decide) bound
  exact ⟨_, _, (Family.Decoded.shared_at sealed.rows at_).rank ▸ lt, provider⟩

/-- The type of a constructor. -/
theorem ctor_checked (routing : Judgment.Routing key params pvs traces events) {f : Frame}
    (live : Active params events Family.Constructor.ctorRow f) :
    Checked key params pvs traces events (cell f.cur 424).val (cell f.cur 169) := by
  obtain ⟨bound, provider⟩ := routing.ranked (bus := 18) (pre := [cell f.cur 169, cell f.cur 2])
    (by decide) (live.request (bus := 18) (message := [c 169, c 2, c 444]) (by decide))
  exact ⟨_, _, live.child_lt (parent := 424) (child := 444) (lo := 445) (hi := 446) (by decide)
    (by decide) bound, provider⟩

end Rows

/-! ### Reads below the last rank -/

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {ids : History.Assignment} {r : Frame} {es : List Seal.Entry} {j : Nat}

/-- **A type read below the last rank of the seal** belongs to a slot that is
complete before this rank, or to an entry of the block. -/
theorem known_of_type (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key)
    (providers : History.Stage.SealTypes.checkInventory key = true)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    {id arity ty q : F} (sent : ((24, [id, arity, ty, q]), (1 : F)) ∈ b.events)
    (lt : q.val < (cell r.cur 90).val) : Known b ids r es ((b.localReader ids).slot id) := by
  have inv := layout.judgments
  have spans := checks.nested.members.spans
  have ranks := (Bool.and_eq_true_iff.mp inv.constants).2
  obtain ⟨_, provider⟩ := Judgment.Constants.declaration_rank b.evaluated ranks sent
  obtain ⟨kind, value, hasValue, ax, last, tail, record, available⟩ :=
    Slot.type_of_provider b.evaluated inv.declarations.types provider
  rcases Nat.lt_or_ge last.val (cell r.cur 90).val with done | late
  · exact .inl ⟨id, kind, arity, ty, value, hasValue, ax, last, tail, rfl, record, done⟩
  have bounds := available.bounds b.evaluated spans
  have before : q.val < last.val := lt.trans_le late
  have positive : q ≠ 0 := by
    rcases bounds with same | ⟨positive, _⟩
    · exact absurd (same ▸ before) (Nat.lt_irrefl _)
    · rintro rfl
      exact Nat.lt_irrefl 0 positive
  have facts := b.store ids layout setup
  have store : Store key params b.w.publicValues _ b.w.traces b.events (b.localReader ids) :=
    ⟨b.evaluated, inv.expressions, inv.arrays, facts.agrees⟩
  have inside := (b.seal_slot ids layout checks providers row sealed record positive before.le available
    lt late).1
  obtain ⟨_, x, mem, index, _⟩ :=
    Family.Location.entry_of_slot store facts.levels sealed ids.name inside record
  exact .inr ⟨x, mem, index⟩

/-- The references of a closed term that is checked below the last rank. -/
theorem known_of_check (layout : History.Layout key) (setup : History.Setup params log)
    (scope : checkImportScope key = true) (checks : History.Batch.PackageChecks key)
    (providers : History.Stage.SealTypes.checkInventory key = true)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    {x : F} (closed : (readExpr (b.localReader ids) b.w.traces x).fvb = 0)
    (check : Checked key params b.w.publicValues b.w.traces b.events (cell r.cur 90).val x) :
    References (Known b ids r es) (readExpr (b.localReader ids) b.w.traces x) := by
  have inv := layout.judgments
  have agrees : (b.localReader ids).Agrees b.w.traces b.events :=
    Arrays.agrees b.evaluated inv.levels inv.arrays (b.localReader ids)
  have leaves : Judgment.ReadsLeaves (b.reading ids) b.events :=
    b.evaluated.readsLeaves inv.expressions agrees
      (fun sent => Arrays.level_succ b.evaluated inv.levels sent)
  obtain ⟨_, _, lt, provider⟩ := check
  refine Rows.references_of_check inv scope b.evaluated agrees leaves ?_
    (known_of_type layout setup checks providers row sealed) lt closed provider
  intro id kind arity ty value hasValue ax last tail sent zero positive
  exact .inl ⟨id, kind, arity, ty, value, hasValue, ax, last, tail, rfl, sent, zero.trans_lt positive⟩

end VLean.K.AxiomSets.Prior.Staged
