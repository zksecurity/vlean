import Proof.K.Judgment.Arithmetic.Implicit
import Proof.K.Judgment.Eligible
import Proof.K.Slot.Type

/-! The rows of the natural arithmetic groups enable the implicit primitive
addresses that they observe. The ConstType provider reads the slot record
with the requested arity and type, so the row's own record has both. The
AxiomSet record at the axiom field of the slot has the empty digest, and the
rank of the ConstType premise is below the rank of the conclusion. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl Core Core.Families Expressions JudgmentRouting
open ExportCore (paramDigest)
open CoreSoundness.Locality (pinSource)
open Normal (Active)
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {allow : Nat → Bool}

/-- The AxiomSet record of a site is the empty set. -/
theorem Site.axioms_read {s : Site} (h : Active params events s.empty r) :
    AxiomSets.Reads events (cell r.cur (s.slot + 6)) (cell r.cur s.axioms)
      (cell r.cur (s.axioms + 1)) (paramDigest params 352) := by
  have digest := AxiomSets.equalWords_sound (params := params) (r := r) (start := s.axioms + 2)
    (gate := c s.member.selector) (rhs := fun i => .param (352 + 2 * i)) h.live
    fun _ mem => h.zero mem
  have sent := h.request (bus := 34) (message := c (s.slot + 6) :: c s.axioms ::
    c (s.axioms + 1) :: AxiomSets.words (s.axioms + 2)) (List.mem_singleton_self _)
  simp only [List.map_cons, AxiomSets.words_eval, digest, total] at sent
  exact sent

/-- An active row of a site enables the address that the site reads. -/
theorem Site.enabled {s : Site} (listed : s.Listed)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true) (types : Slot.checkTypes key = true)
    (h : Active params events s.member r) (empty : Active params events s.empty r)
    (eligible : Eligible params events d allow (cell r.cur s.parent).val) :
    Enabled params events d allow s.pin := by
  have record : ((7, cell r.cur s.slot :: cell r.cur (s.slot + 1) :: cell r.cur (s.slot + 2) ::
      cell r.cur (s.slot + 3) :: cell r.cur (s.slot + 4) :: cell r.cur (s.slot + 5) ::
      cell r.cur (s.slot + 6) :: cell r.cur (s.slot + 7) :: L.cols r.cur (s.slot + 8) 16),
      (1 : F)) ∈ events := h.record listed.record
  have premise : ((24, [cell r.cur s.slot, 0, cell r.cur s.ty, cell r.cur s.rank]), (1 : F)) ∈
      events := h.request listed.premise
  obtain ⟨bound, provider⟩ := Constants.declaration_rank batch ranks premise
  obtain ⟨_, _, _, _, _, _, stored, _⟩ := Slot.type_of_provider batch types provider
  obtain ⟨_, balance, boundary⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance boundary
    (by decide) record stored
  simp only [List.cons.injEq] at same
  obtain ⟨_, arity, type, _⟩ := same
  rw [← arity, ← type] at premise
  exact fun {_} sent => eligible.paid record (address h listed.address) premise
    (Stuck.smaller h listed.own listed.descent h.live bound) (Site.axioms_read empty) sent

/-- A provider row enables every implicit address that its route uses. The
successor of `red-nat-succ-lit` belongs to the family of its zero. -/
theorem enabled_of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F} {start : Nat}
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true) (types : Slot.checkTypes key = true)
    (inventory : checkInventory key = true) (empties : checkImplicit key = true)
    (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (eligible : Eligible params events d allow rank.val) (use : Used route start) :
    Enabled params events d allow start := by
  obtain ⟨s, mem, at_, pin⟩ := use
  have listed := sites_listed s mem
  obtain ⟨h, values⟩ := active_of_provider inventory listed.member routing provider at_.air
    at_.gate at_.message
  have matched : s.empty.matches a = true := by
    have checked := List.all_eq_true.mp empties s mem
    simpa only [← at_.air, provider.airAt, Option.any_some] using checked
  obtain ⟨empty, _⟩ := active_of_matched (m := s.empty) matched routing provider at_.gate
    at_.message
  have parent : cell (frameAt trace pv j).cur s.parent = rank := by
    have third := congrArg (·[2]?) values
    simpa [listed.message, total] using third
  rw [← parent] at eligible
  have own : Enabled params events d allow s.pin :=
    fun {_} sent => Site.enabled listed batch ranks types h empty eligible sent
  rcases pin with rfl | ⟨zero, rfl⟩
  · exact fun {_} sent => own sent
  · have read := address h listed.address
    rw [zero] at own read
    exact fun {_} sent => eligible.successor read (own read) sent

/-- The operator classes and the helper reads do not depend on the mask. -/
theorem RowReads.masked (reads : RowReads params d Γ.1 traces events) :
    RowReads params d (masked Γ allow).1 traces events :=
  ⟨reads.toHelpers, reads.bounded, fun pin => ⟨(reads.operator pin).read⟩⟩

/-- An enabled implicit address keeps its role under the mask. -/
theorem Reads.implicit_masked {use : Nat → Prop} (reads : Reads params d Γ.1 traces events)
    (enabled : ∀ {start}, use start → Enabled params events d allow start) :
    ImplicitPins params d (masked Γ allow).1 events use where
  zero used := reads.ctors.zero.masked (enabled used) fun i on role => by
    simpa [pinSource, on] using role
  succ used := reads.ctors.succ.masked (enabled used) fun i on role => by
    simpa [pinSource, on] using role
  boolTrue used := reads.boolTrue.masked (enabled used) fun i on role => by
    simpa [pinSource, on] using role
  boolFalse used := reads.boolFalse.masked (enabled used) fun i on role => by
    simpa [pinSource, on] using role

end VLean.K.Judgment.Arithmetic
