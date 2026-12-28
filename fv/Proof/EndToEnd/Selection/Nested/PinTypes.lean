import Proof.EndToEnd.Selection.Packages
import Proof.EndToEnd.Selection.Nested.Literals

/-! The literal pins of a nested block, paid in the selected history.

A nested row can read the type of a reserved address before the first rank of
its block, and read the axiom set of the same slot as the empty set of the
setup. The slot is then complete before the block, so the prefix publishes its
type. An empty set lies in every bound, so the selection has the slot as well.
The two histories agree on it, and its name gives the address observation. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Swirl Core Core.Families Core.Admission TermAdmission
open K.History (Assignment Admitted Batch)
open K.History.Batch (Prefix)

/-- What the rows give for the pin at parameter `start`: a slot record, the
reserved address, a type below `first`, and an empty axiom set. -/
def Funded (params : Array F) (events : List Event) (first : F) (start arity : Nat) : Prop :=
  ∃ i kind u ty v hv ax last tail rank len flag,
    ((7, i :: kind :: u :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ events ∧
    u.val = arity ∧
    ((28, i :: K.ExportCore.paramDigest params start), (1 : F)) ∈ events ∧
    ((24, [i, u, ty, rank]), (1 : F)) ∈ events ∧
    rank.val < first.val ∧
    K.AxiomSets.Reads events ax len flag (K.ExportCore.paramDigest params 352)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds prior kept : List Declaration} {Γ Δ Ξ : Context} {b : Batch key params log}
  {bound : List J0.Digest} {r : Frame} {limit n start arity : Nat}

/-- A slot whose type is available before a staged span is complete before
that span, since distinct spans are disjoint. -/
theorem final_before (checks : K.History.MemberChecks key) {block first finish id kind ty last rank : F}
    (span : ((59, [1, block, first, finish]), (1 : F)) ∈ b.events)
    (available : K.Slot.Available b.events id kind ty last rank)
    (before : rank.val < first.val) : last.val < first.val := by
  have rising := (K.Spans.staged_bounds b.evaluated checks.spans span).2.1
  have apart {owner lo : F} (other : ((59, [1, owner, lo, last]), (1 : F)) ∈ b.events)
      (starts : lo.val ≤ rank.val) : last.val < first.val := by
    by_contra late
    obtain ⟨_, _, same, _⟩ := K.Spans.intersecting_agree b.evaluated checks.spans other span
      ⟨by omega, by omega⟩
    rw [same] at starts
    omega
  cases available with
  | atSlot same => simpa only [same] using before
  | family _ _ other _ _ => exact apart other le_rfl
  | nested _ _ request lower _ =>
    obtain ⟨_, other, starts⟩ :=
      K.History.Completed.span_of_stage_request b.evaluated checks.stages request
    exact apart other (starts.trans lower.le)

/-- **A funded pin has its type in the selected history.** -/
theorem Funded.typed (funded : Funded params b.events (cell r.cur 80) start arity)
    (env : SelectionSetup key params log ids) (logged : K.AxiomSets.SetupLogged params log)
    (full : Admitted ids log ds Ξ) (selected : Selection ds kept Δ)
    (inc : List.IsSuffix prior ds) (front : b.Prefix ids prior Γ limit n)
    (cert : K.Nested.Publication.Certified b.events r) (rank : (cell r.cur 167).val ≤ n)
    (past : Available b ids bound Δ (cell r.cur 167).val) :
    ∃ t, Δ.1.constType (ids.slot (K.ExportCore.paramDigest params start)) arity t 0 := by
  obtain ⟨i, kind, u, ty, v, hv, ax, last, tail, q, len, flag, record, rfl, address, type,
    early, empty⟩ := funded
  have checks := env.rules.packages.nested.members
  have inv := env.layout.judgments
  obtain ⟨_, rising, top⟩ := K.Spans.staged_bounds b.evaluated checks.spans cert.span
  obtain ⟨_, provider⟩ := K.Judgment.Constants.declaration_rank b.evaluated
    (Bool.and_eq_true_iff.mp inv.constants).2 type
  obtain ⟨_, _, _, _, final, _, sent, available⟩ :=
    K.Slot.type_of_provider b.evaluated inv.declarations.types provider
  have before := final_before checks cert.span available early
  have reach : n ≤ limit := by rcases front.reaches with lt | ⟨_, eq⟩ <;> omega
  obtain ⟨t, published⟩ := b.slot_published env.layout env.setup env.rules.packages.nested.arities
    front.valid front.imports
    (fun member active air lt => front.before member active air (by omega))
    (front.past.before (first := cell r.cur 80) (by omega) (by omega)) sent (.inr before)
  have typed : HasType Δ ((b.localReader ids).slot i) :=
    past _ ⟨_, _, _, _, _, _, _, _, _, rfl, sent, by omega⟩
      ⟨_, _, _, ⟨_, _, _, _, _, _, record⟩, rfl,
        ⟨_, _, _, [], empty, logged.empty, .nil, List.nil_subset _⟩⟩
  have shared := FamilyTransfer.shared front.valid.reaches full.reaches
    (fun _ mem => inc.subset mem) selected.projection selected.admitted
  rw [← K.Address.read_address b.evaluated inv.addresses address]
  exact ⟨t, shared.agree.constType _ _ _ _ ⟨⟨_, _, _, published⟩, typed⟩ published⟩

/-- The literal addresses of the selected history, at their setup pins. -/
theorem selected_pins (env : SelectionSetup key params log ids) (full : Admitted ids log ds Ξ)
    (selected : Selection ds kept Δ) :
    K.Judgment.LiteralTyping.Pins params (K.Judgment.references log ids.slot) Δ.1 := by
  let _ : NeZero K.Slot.Reserved.pinCount := ⟨by decide⟩
  have named := env.rules.named
  exact (selected.projection.admitted full env.rules.retain selected.admitted).pins_of_names
    (named 0) (named 1) (named 2) (named 5) (named 6) (named 7) (named 8) (named 9) (named 10)

/-- **A funded `Nat` pin pays for the natural literals.** -/
theorem nat_paid (env : SelectionSetup key params log ids)
    (logged : K.AxiomSets.SetupLogged params log) (full : Admitted ids log ds Ξ)
    (selected : Selection ds kept Δ) (inc : List.IsSuffix prior ds)
    (front : b.Prefix ids prior Γ limit n) (cert : K.Nested.Publication.Certified b.events r)
    (rank : (cell r.cur 167).val ≤ n) (past : Available b ids bound Δ (cell r.cur 167).val)
    (funded : Funded params b.events (cell r.cur 80) 528 0) : Literal.NatPaid Δ.1 := by
  obtain ⟨t, read⟩ := funded.typed env logged full selected inc front cert rank past
  exact ⟨_, t, 0, (selected_pins env full selected).nat read, read⟩

/-- **The seven funded pins of a string literal pay for the string literals.** -/
theorem string_paid (env : SelectionSetup key params log ids)
    (logged : K.AxiomSets.SetupLogged params log) (full : Admitted ids log ds Ξ)
    (selected : Selection ds kept Δ) (inc : List.IsSuffix prior ds)
    (front : b.Prefix ids prior Γ limit n) (cert : K.Nested.Publication.Certified b.events r)
    (rank : (cell r.cur 167).val ≤ n) (past : Available b ids bound Δ (cell r.cur 167).val)
    (funded : ∀ p ∈ ([(688, 0), (560, 0), (592, 0), (720, 0), (816, 1), (848, 1), (784, 0)] :
      List (Nat × Nat)), Funded params b.events (cell r.cur 80) p.1 p.2) :
    Literal.StringPaid Δ.1 := by
  have pins := selected_pins env full selected
  have typed (p : Nat × Nat) (mem : p ∈ ([(688, 0), (560, 0), (592, 0), (720, 0), (816, 1),
      (848, 1), (784, 0)] : List (Nat × Nat))) :=
    (funded p mem).typed env logged full selected inc front cert rank past
  have own {i u : Nat} {t : Expr} (read : Δ.1.constType i u t 0) :
      Δ.1.constType i u (Δ.1.slotType i) 0 := by
    rwa [FamilySoundness.NestedPublicContextFold.admits_slotType selected.admitted _ _ _ _ read]
  obtain ⟨_, string⟩ := typed (688, 0) (by simp)
  obtain ⟨_, zero⟩ := typed (560, 0) (by simp)
  obtain ⟨_, succ⟩ := typed (592, 0) (by simp)
  obtain ⟨_, ofList⟩ := typed (720, 0) (by simp)
  obtain ⟨_, listNil⟩ := typed (816, 1) (by simp)
  obtain ⟨_, listCons⟩ := typed (848, 1) (by simp)
  obtain ⟨_, charOfNat⟩ := typed (784, 0) (by simp)
  exact ⟨⟨_, _, 0, pins.string string, string⟩,
    ⟨⟨_, 0, _, pins.zero zero, zero⟩, ⟨_, 0, _, pins.succ succ, succ⟩⟩,
    ⟨_, 0, pins.ofList ofList, own ofList⟩, ⟨_, 0, pins.listNil listNil, own listNil⟩,
    ⟨_, 0, pins.listCons listCons, own listCons⟩, ⟨_, 0, pins.charOfNat charOfNat, own charOfNat⟩⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.nat_paid
#print axioms VLean.EndToEnd.Selection.Nested.string_paid
