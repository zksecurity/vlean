import Proof.K.AxiomSets.Prior.Scope
import Proof.K.Judgment.Batch

/-! The constants and projection owners of a checked term, by induction on
the rank of its Check provider. Only the subject is followed, so neither an
admission history nor an interpretation of the other judgments is needed.
A constant row and a projection row read the type of their slot at a smaller
rank. An imported subject has only slots of rank zero. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Prior.Rows
open Swirl Core Core.Families Expressions JudgmentRouting Judgment
open Application (Store ReadsInst)
open private CheckedReferences refsBeforeInst checkReferences from Proof.TermAdmission.PublicSupport
open private typing_routes from Proof.K.Judgment.Induction
open private listed_134 listed_135 from Proof.K.Judgment.LiteralTyping
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {P : Nat → Prop} {limit : Nat}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

private theorem checked_of_references {e : VLean.Expr} (h : TermAdmission.References P e) :
    CheckedReferences P e := by
  induction e <;> simp_all [TermAdmission.References, CheckedReferences]

/-- A closed term has no free variables whose types would need a check. -/
private theorem references_of_checked {e : VLean.Expr} (h : CheckedReferences P e) (closed : e.fvb = 0) :
    TermAdmission.References P e := by
  induction e <;> simp_all [TermAdmission.References, CheckedReferences, VLean.Expr.fvb]

/-- The subjects of all Check providers below a rank. -/
private def Subjects (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (P : Nat → Prop)
    (limit : Nat) : Prop :=
  ∀ {x y k : F}, k.val < limit → HasProvider key params pvs traces events 18 [x, y, k] →
    CheckedReferences P (readExpr d traces x)

/-- A slot whose type is read below the cut. -/
private def Typed (events : List Event) (d : Decoders) (P : Nat → Prop) (limit : Nat) : Prop :=
  ∀ {id arity ty k : F}, ((24, [id, arity, ty, k]), (1 : F)) ∈ events → k.val < limit →
    P (d.slot id)

private theorem leaf_row (inventory : checkLeaves key = true)
    (store : ReadsLeaves (d.reading traces) events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, rank])
    (selected : route.air = 133 ∨ route.air = 136) :
    CheckedReferences P (readExpr d traces x) := by
  have checked := check_of_leaf inventory store provider selected Core.Admission.empty
  have none : ∀ i, TermAdmission.HasType Core.Admission.empty i → P i := by
    rintro i ⟨_, _, _, typed⟩
    exact typed.elim
  exact checkReferences none checked

private theorem literal_row (inventory : LiteralTyping.checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, rank])
    (selected : route.air = 134 ∨ route.air = 135) :
    CheckedReferences P (readExpr d traces x) := by
  simp only [LiteralTyping.checkInventory, Bool.and_eq_true] at inventory
  rcases selected with string | nat
  · obtain ⟨h, rfl, _⟩ := LiteralTyping.of_provider inventory.1.1.1 routing provider string
      (by decide) listed_134
    obtain ⟨_, shape⟩ := LiteralTyping.Shape.strLiteral h store rfl
    rw [shape]
    trivial
  · obtain ⟨h, rfl, _⟩ := LiteralTyping.of_provider inventory.1.1.2 routing provider nat
      (by decide) listed_135
    obtain ⟨_, shape⟩ := LiteralTyping.Shape.natLiteral h store rfl
    rw [shape]
    trivial

private theorem const_row (inventory : Constants.checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (typed : Typed events d P limit)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, rank])
    (selected : route.air = 137) (lt : rank.val < limit) :
    CheckedReferences P (readExpr d traces x) := by
  obtain ⟨h, rfl, _, rfl⟩ :=
    Constants.of_provider inventory routing provider (.inl selected) (by decide)
  obtain ⟨row, eq, tag, slot, _⟩ := store.read_ctor h.subject.fields
  have shape : readExpr d traces (cell (frameAt trace pv j).cur 34) =
      .const (d.slot (cell (frameAt trace pv j).cur 10)) (d.readLevels (cell row 11)) := by
    simpa [construct, tag, slot, h.tag, h.subjectSlot] using eq
  rw [shape]
  exact typed h.declaration ((h.declarationDescent store.batch inventory).1.trans lt)

private theorem proj_row (inventory : Projection.checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (typed : Typed events d P limit)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, rank])
    (selected : route.air = 153) (lt : rank.val < limit)
    (ih : Subjects key params pvs traces events d P rank.val) :
    CheckedReferences P (readExpr d traces x) := by
  simp only [Projection.checkInventory, Bool.and_eq_true] at inventory
  have typing := inventory.1.1.1.1
  obtain ⟨h, rfl, _, rfl⟩ :=
    Projection.of_provider typing routing provider selected (.inl ⟨rfl, rfl⟩)
  have owner := Projection.request h (b := 24) (cols := [26, 156, 29, 181])
    (by simp [Projection.layout, Rule.Layout.reqs])
  have bound := (Constants.declaration_rank store.batch (Projection.declarationRanks typing) owner).1
  have below := Projection.child_lt h bound (by simp [Projection.layout, Rule.Layout.reqs])
  obtain ⟨less, major⟩ := h.descent routing (bus := 18) (child := 187)
    (pre := [cell (frameAt trace pv j).cur 165, cell (frameAt trace pv j).cur 1]) (by decide)
    (Projection.request h (b := 18) (cols := [165, 1, 187]) (by simp [Projection.layout, Rule.Layout.reqs]))
    (by simp [Projection.layout, Rule.Layout.reqs])
  rw [Projection.subject h store]
  exact ⟨typed owner (below.trans lt), ih less major⟩

section Application
open private of_provider from Proof.K.Judgment.Application

private theorem app_row (v : Application.Variant) (checking : v ≠ .infer)
    (inventory : Application.checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, rank])
    (selected : route.air = v.air) (ih : Subjects key params pvs traces events d P rank.val) :
    CheckedReferences P (readExpr d traces x) := by
  obtain ⟨h, rfl, _, rfl, parent⟩ := of_provider inventory routing provider selected (by decide)
  have subject : Application.ExprRequest events (frameAt trace pv j) v.app :=
    h.recordAt (by cases v <;> decide)
  have shape := store.app subject.fields
    (h.column (gate := 0) (rhs := .lit 4) (by cases v <;> decide) h.live)
  rw [h.column (gate := 0) (col := v.app+2) (rhs := c v.fn) (by cases v <;> decide) h.live,
    h.column (gate := 0) (col := v.app+3) (rhs := c v.arg) (by cases v <;> decide) h.live] at shape
  rw [shape]
  obtain ⟨fnLt, fn⟩ := h.ranked routing (s := Application.functionSite v) (by cases v <;> decide)
    h.live (by cases v <;> decide) parent
  obtain ⟨argLt, arg⟩ := h.ranked routing (s := Application.argumentSite)
    (by cases v <;> first | decide | contradiction) h.live (by decide) parent
  cases v with
  | infer => contradiction
  | check => exact ⟨ih fnLt fn, ih argLt arg⟩
  | checkOpen => exact ⟨ih fnLt fn, ih argLt arg⟩

end Application

private theorem let_row (inventory : Rule.checkLet.matches key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, rank])
    (selected : route.air = 141) (ih : Subjects key params pvs traces events d P rank.val) :
    CheckedReferences P (readExpr d traces x) := by
  obtain ⟨h, rfl, _, rfl⟩ := Rule.of_provider (l := Rule.checkLet) inventory routing provider
    selected (by decide) (by
      intro t listed air
      have m : t ∈ routes.filter (fun u => u.air == 141) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr air⟩
      change t ∈ [_] at m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl, rfl⟩)
  have term := h.letExpr store (ty := 1) (value := 94) (body := 44)
    (by intro req mem; simp only [Rule.checkLet] at mem; simp [Rule.Layout.reqs, Rule.checkLet, mem])
  have opened := h.open_single store inst (args := 37) (nil := 71) (value := 94)
    (body := 44) (result := 53) (by intro req mem; simp [Rule.Layout.reqs, Rule.checkLet, mem])
    (by decide)
  have premise {left right child : Nat}
      (req : .request 18 [left, right, child] (c 0) ∈ Rule.checkLet.reqs)
      (diff : Rule.smaller Rule.checkLet.rank child ∈ Rule.checkLet.reqs) :
      CheckedReferences P (readExpr d traces (cell (frameAt trace pv j).cur left)) := by
    obtain ⟨lt, p⟩ := h.descent routing (bus := 18) (child := child)
      (pre := [cell (frameAt trace pv j).cur left, cell (frameAt trace pv j).cur right])
      (by decide) (h.checked.requestAt req h.checked.live) diff
    exact ih lt p
  rw [term]
  exact ⟨premise (left := 1) (right := 10) (child := 108) (by decide) (by decide),
    premise (left := 94) (right := 28) (child := 117) (by decide) (by decide),
    refsBeforeInst opened (premise (left := 53) (right := 19) (child := 126) (by decide) (by decide))⟩

private theorem binder_row (v : Binders.Variant) (checking : v = .checkLam ∨ v = .checkPi)
    (inventory : Binders.checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, rank])
    (selected : route.air = v.air) (ih : Subjects key params pvs traces events d P rank.val) :
    CheckedReferences P (readExpr d traces x) := by
  have bus : v.bus = 18 := by rcases checking with rfl | rfl <;> rfl
  rw [← bus] at provider
  obtain ⟨h, rfl, _, rfl, parent⟩ := Binders.of_provider inventory routing provider selected
  have data := Binders.opening h store inst
  have opened := data.opened
  rw [data.shape]
  rcases checking with rfl | rfl
  · obtain ⟨domainLt, domain⟩ := h.ranked routing (s := Binders.domainSite .checkLam) (by decide) h.live
      (by decide) parent
    obtain ⟨bodyLt, body⟩ := h.ranked routing (s := Binders.bodySite .checkLam) (by decide) h.live
      (by decide) parent
    exact ⟨ih domainLt domain, refsBeforeInst opened (ih bodyLt body)⟩
  · obtain ⟨domainLt, domain⟩ := h.ranked routing (s := Binders.domainSite .checkPi) (by decide) h.live
      (by decide) parent
    obtain ⟨bodyLt, body⟩ := h.ranked routing (s := Binders.bodySite .checkPi) (by decide) h.live
      (by decide) parent
    exact ⟨ih domainLt domain, refsBeforeInst opened (ih bodyLt body)⟩

/-- A closed term with a Check provider below the cut refers only to slots
in `P`. This holds if `P` contains every slot whose type is read below the
cut, and every slot of rank zero in case the cut is positive. -/
theorem references_of_check (inv : Judgment.Inventory key) (scope : checkImportScope key = true)
    (batch : Batch key params pvs heights traces events) (agrees : d.Agrees traces events)
    (leaves : ReadsLeaves (d.reading traces) events)
    (imported : ∀ {id kind arity ty value hasValue ax last : F} {tail : List F},
      ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ events →
      last.val ≤ 0 → 0 < limit → P (d.slot id))
    (typed : ∀ {id arity ty k : F}, ((24, [id, arity, ty, k]), (1 : F)) ∈ events →
      k.val < limit → P (d.slot id))
    (lt : rank.val < limit) (closed : (readExpr d traces x).fvb = 0)
    (check : HasProvider key params pvs traces events 18 [x, y, rank]) :
    TermAdmission.References P (readExpr d traces x) := by
  have routing := Routing.of_batch batch inv.judgments inv.ranks
  have store : Store key params pvs heights traces events d :=
    ⟨batch, inv.expressions, inv.arrays, agrees⟩
  have inst : ReadsInst d traces events := inst_of_batch inv batch agrees
  suffices ∀ n ≤ limit, Subjects key params pvs traces events d P n from
    references_of_checked (this limit le_rfl lt check) closed
  intro n
  induction n with
  | zero =>
    intro _ x y k less
    exact (Nat.not_lt_zero _ less).elim
  | succ n ih =>
    intro le x y k less ⟨route, a, trace, pv, j, out, provider⟩
    have positive : 0 < limit := Nat.zero_lt_of_lt le
    have cut : k.val < limit := less.trans_le le
    have ih : Subjects key params pvs traces events d P k.val :=
      fun lower => ih (Nat.le_of_succ_le le) (lower.trans_le (Nat.le_of_lt_succ less))
    have cases := (typing_routes provider).1 rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
    rcases cases with h | h | h | h | h | h | h | h | h | h | h | h
    · exact checked_of_references (references_of_import batch scope inv.boundary inv.openRows
        inv.owners inv.expressions agrees (fun sent zero => imported sent zero positive) provider h)
    · exact leaf_row inv.leaves leaves provider (.inl h)
    · exact literal_row inv.literalRows routing store provider (.inl h)
    · exact literal_row inv.literalRows routing store provider (.inr h)
    · exact leaf_row inv.leaves leaves provider (.inr h)
    · exact const_row inv.constants routing store typed provider h cut
    · exact app_row .check (by decide) inv.apps routing store provider h ih
    · exact app_row .checkOpen (by decide) inv.apps routing store provider h ih
    · exact binder_row .checkLam (.inl rfl) inv.binders routing store inst provider h ih
    · exact let_row inv.lets routing store inst provider h ih
    · exact binder_row .checkPi (.inr rfl) inv.binders routing store inst provider h ih
    · exact proj_row inv.projection routing store typed provider h cut ih

end VLean.K.AxiomSets.Prior.Rows
