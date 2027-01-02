import Proof.J0.AddressHeader
import Proof.K.History.Quotient.Locality
import Proof.K.History.PublishedPins
import Proof.K.Slot.Kind.Package
import Proof.K.Family.DirectBatch.Annotations
import Proof.K.GroupedExport

/-! The four quotient addresses committed at setup determine the member
declared in a slot. A repeated request in a later batch therefore reads the
type of the declaration already in the history. -/

set_option autoImplicit false
namespace VLean.K.History.Quotient
open Swirl J0 Core Core.Admission TermAdmission
open Core.Families (Context)
open Core.Admission.QuotientPackage (template memberName)
open EndToEnd.Pins (Index Named label)
open ExportCore (paramDigest root_digest SetupReplay)
open Expressions (blocks)
open FamilySoundness.NestedPublicContextFold (foldFacts declFacts quotFacts publishFacts)
open FamilySoundness.NestedPublicSourceCertificate (Fact)
open Point.Quotient (part memberPin formerPin eqPin)
open Judgment.Quotient (mkPin)
open private path8722 path8725 path8729 path8733 from Proof.EndToEnd.Readback.Pins.Address

variable {params : Array F} {log : Log} {ids : Assignment} {ds : List Declaration} {Γ : Context}

private theorem absorb_of_blocks {d b : Digest} {bs : List Digest}
    (eq : blocks log d = b :: bs) : Absorb log zero (b :: bs) d := by
  unfold Expressions.blocks at eq
  split at eq
  · rename_i h
    exact eq ▸ h.choose_spec
  · contradiction

set_option maxRecDepth 20000 in
/-- The address of each member carries tag 56 and its position. -/
theorem member_opening (setup : Setup params log) (i : Fin 4) :
    ∃ tail payload, Absorb log zero (address![56, Point.quotientRole (part i) | tail] :: payload)
      (paramDigest params (memberPin i)) := by
  obtain ⟨_, replay⟩ := setup.replay
  have good := setup.good
  fin_cases i
  · change ∃ tail payload, Absorb log zero (address![56, 0 | tail] :: payload) (paramDigest params (16 * 87))
    rw [root_digest replay (i := 87) (node := 8722) (by rfl)]
    exact ⟨_, _, absorb_of_blocks (path8722 replay good)⟩
  · change ∃ tail payload, Absorb log zero (address![56, 1 | tail] :: payload) (paramDigest params (16 * 89))
    rw [root_digest replay (i := 89) (node := 8725) (by rfl)]
    exact ⟨_, _, absorb_of_blocks (path8725 replay good)⟩
  · change ∃ tail payload, Absorb log zero (address![56, 2 | tail] :: payload) (paramDigest params (16 * 91))
    rw [root_digest replay (i := 91) (node := 8729) (by rfl)]
    exact ⟨_, _, absorb_of_blocks (path8729 replay good)⟩
  · change ∃ tail payload, Absorb log zero (address![56, 3 | tail] :: payload) (paramDigest params (16 * 93))
    rw [root_digest replay (i := 93) (node := 8733) (by rfl)]
    exact ⟨_, _, absorb_of_blocks (path8733 replay good)⟩

private theorem role_injective : Function.Injective Point.quotientRole := by
  intro p q
  cases p <;> cases q <;> decide

theorem eq_name (named : Named params ids) :
    ids.name (ids.slot (paramDigest params eqPin)) = ConLeche.eqName := named ⟨11, by decide⟩

theorem member_name (named : Named params ids) (i : Fin 4) :
    ids.name (ids.slot (paramDigest params (memberPin i))) = memberName (part i) := by
  fin_cases i
  · exact named ⟨27, by decide⟩
  · exact named ⟨28, by decide⟩
  · exact named ⟨29, by decide⟩
  · exact named ⟨30, by decide⟩

/-- A reserved name of a published slot is recognized by the history. -/
theorem canonical_of_typed (ok : Admitted ids log ds Γ) {i : Nat} (typed : HasType Γ i)
    (lock : ids.name i ∈ Reserved.protectedNames) : canonical ds i = some (ids.name i) := by
  obtain ⟨n, listed⟩ := (typeInHistory ok.reaches i).mp typed
  obtain rfl := ok.recorded.named listed
  exact canonicalProtected ok.reaches (Family.DirectBatch.nestedUnprotected ok.reaches) listed lock

private theorem role_of_member {i : Fin 4} (setup : Setup params log) {tag role : F}
    (own : Point.PackageMember log (Judgment.references log ids.slot)
      (ids.slot (paramDigest params (memberPin i))) tag role) :
    tag = 56 ∧ role = Point.quotientRole (part i) := by
  obtain ⟨address, same, tail, payload, opened⟩ := own
  obtain rfl := ids.distinct same
  obtain ⟨_, _, pinned⟩ := member_opening setup i
  have eq := (Expressions.blocks_of_absorb setup.good opened).symm.trans
    (Expressions.blocks_of_absorb setup.good pinned)
  have head := (List.cons.inj eq).1
  simp only [List.cons.injEq] at head
  exact ⟨head.1, head.2.2.2.2.2.1⟩

/-- An occupied quotient address contains the quotient declaration with
that role. No point or family member can use the address. -/
theorem quotient_at (setup : Setup params log) (ok : Admitted ids log ds Γ) (i : Fin 4)
    (typed : HasType Γ (ids.slot (paramDigest params (memberPin i)))) :
    ∃ q, Declaration.quotient q ∈ ds ∧
      q.index = ids.slot (paramDigest params (memberPin i)) ∧ q.part = part i := by
  obtain ⟨n, listed⟩ := (typeInHistory ok.reaches _).mp typed
  obtain ⟨d, mem, owns⟩ := List.mem_flatMap.mp listed
  have bound := ok.recorded.bound mem
  have block {tag role : F} {j : Nat} (own : Point.PackageMember log
      (Judgment.references log ids.slot) j tag role)
      (same : j = ids.slot (paramDigest params (memberPin i))) : tag = 56 :=
    (role_of_member setup (same ▸ own)).1
  cases d with
  | point p =>
    obtain ⟨address, binding⟩ := bound
    have same := (Prod.mk.inj (List.mem_singleton.mp owns)).1
    obtain rfl := ids.distinct (same.trans binding.index)
    obtain ⟨_, _, opened⟩ := member_opening setup i
    exact (binding.point_only setup.good ⟨_, _, by simp, opened⟩).elim
  | quotient q =>
    have same := (Prod.mk.inj (List.mem_singleton.mp owns)).1
    have own : Point.PackageMember log (Judgment.references log ids.slot) q.index 56
      (Point.quotientRole q.part) := bound
    exact ⟨q, mem, same.symm, role_injective (role_of_member setup (same ▸ own)).2⟩
  | family b =>
    obtain ⟨e, inside, eq⟩ := List.mem_map.mp owns
    exact absurd (block (bound e inside) (Prod.mk.inj eq).1) (by decide)
  | nested p =>
    obtain ⟨c, inside, eq⟩ := List.mem_map.mp owns
    rcases List.mem_append.mp inside with original | aux
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp original
      exact absurd (block (bound.1 e he) (Prod.mk.inj eq).1) (by decide)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp aux
      exact absurd (block (bound.2 e he) (Prod.mk.inj eq).1) (by decide)

/-- Each quotient declaration was admitted in some earlier context. -/
private theorem step_of_mem (ok : Admits ds Γ) {q : QuotientEntry}
    (mem : Declaration.quotient q ∈ ds) :
    ∃ past before after, List.IsSuffix past ds ∧ QuotientStep (canonical past) before q after := by
  have weaken {d : Declaration} {xs : List Declaration} :
      (∃ past before after, List.IsSuffix past xs ∧ QuotientStep (canonical past) before q after) →
      ∃ past before after, List.IsSuffix past (d :: xs) ∧
        QuotientStep (canonical past) before q after :=
    fun ⟨past, before, after, inc, step⟩ =>
      ⟨past, before, after, inc.trans (List.suffix_cons _ _), step⟩
  induction ok with
  | empty => contradiction
  | point _ _ _ ih | family _ _ _ _ _ ih | nested _ _ _ _ ih =>
    exact weaken (ih ((List.mem_cons.mp mem).resolve_left (by simp)))
  | quotient _ _ step ih =>
    rcases List.mem_cons.mp mem with same | old
    · cases same
      exact ⟨_, _, _, List.suffix_cons _ _, step⟩
    · exact weaken (ih old)

/-- The three constants of the template are identified by their names, so
the declared type has the committed indices for every one it mentions. -/
theorem template_of_mem (named : Named params ids) (ok : Admitted ids log ds Γ)
    {q : QuotientEntry} (mem : Declaration.quotient q ∈ ds) :
    template q.eqIndex q.former q.ctor q.part =
      template (ids.slot (paramDigest params eqPin)) (ids.slot (paramDigest params formerPin))
        (ids.slot (paramDigest params mkPin)) q.part := by
  obtain ⟨past, before, after, inc, step⟩ := step_of_mem ok.reaches mem
  have at_ {j : Nat} {digest : Digest} {n : ConLeche.Name}
      (pin : ids.name (ids.slot digest) = n) (hit : canonical past j = some n) :
      j = ids.slot digest := by
    obtain ⟨d, member, owns⟩ := List.mem_flatMap.mp (canonicalEntry hit)
    have old : (j, n) ∈ historyEntries ds := List.mem_flatMap.mpr ⟨d, inc.subset member, owns⟩
    exact ids.labels ((ok.recorded.named old).trans pin.symm)
  cases step with
  | admit _ _ eqName _ former ctor _ _ =>
    have eqAt := at_ (eq_name named) eqName
    cases p : q.part with
    | former => rfl
    | ctor | lift =>
      have quotAt := at_ (member_name named 0) (former (by rw [p]; decide))
      change q.former = ids.slot (paramDigest params formerPin) at quotAt
      rw [eqAt, quotAt]
      rfl
    | ind =>
      have quotAt := at_ (member_name named 0) (former (by rw [p]; decide))
      have mkAt := at_ (member_name named 1) (ctor p)
      change q.former = ids.slot (paramDigest params formerPin) at quotAt
      change q.ctor = ids.slot (paramDigest params mkPin) at mkAt
      rw [eqAt, quotAt, mkAt]

theorem type_of_mem {q : QuotientEntry} (mem : Declaration.quotient q ∈ ds) :
    Fact.type q.index (if q.part = .lift then 2 else 1)
      (template q.eqIndex q.former q.ctor q.part) 0 ∈ foldFacts ds := by
  induction ds with
  | nil => contradiction
  | cons head tail ih =>
    rw [foldFacts]
    rcases List.mem_cons.mp mem with rfl | old
    · refine List.mem_append_left _ ?_
      cases p : q.part <;> simp [declFacts, quotFacts, p, publishFacts]
    · exact List.mem_append_right _ (ih old)

theorem arity_of_part (i : Fin 4) :
    (Slot.Interface.quotientArity i.val).val = if part i = .lift then 2 else 1 := by
  fin_cases i <;> decide

/-- Any declaration at a quotient address publishes the requested type. -/
theorem declared_of_mem (named : Named params ids) (ok : Admitted ids log ds Γ) {i : Fin 4}
    {q : QuotientEntry} (mem : Declaration.quotient q ∈ ds)
    (index : q.index = ids.slot (paramDigest params (memberPin i))) (role : q.part = part i) :
    GroupedExport.Declared ds (ids.slot (paramDigest params (memberPin i)))
      (Slot.Interface.quotientArity i.val).val
      (template (ids.slot (paramDigest params eqPin)) (ids.slot (paramDigest params formerPin))
        (ids.slot (paramDigest params mkPin)) (part i)) := by
  have fact := type_of_mem mem
  rw [template_of_mem named ok mem, index, role, ← arity_of_part] at fact
  exact .published fact

/-- Record a new member under its committed address and reserved name. -/
theorem recorded (setup : Setup params log) (named : Named params ids)
    (ok : Point.Recorded log (Judgment.references log ids.slot) ids.name ds) {i : Fin 4}
    {q : QuotientEntry} (index : q.index = ids.slot (paramDigest params (memberPin i)))
    (role : q.part = part i) :
    Point.Recorded log (Judgment.references log ids.slot) ids.name (.quotient q :: ds) := by
  constructor
  · intro j n mem
    rcases List.mem_cons.mp mem with same | old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      rw [index, role]
      exact member_name named i
    · exact ok.named old
  · intro d mem
    rcases List.mem_cons.mp mem with rfl | old
    · change Point.PackageMember log _ q.index 56 (Point.quotientRole q.part)
      rw [role]
      exact ⟨_, index, member_opening setup i⟩
    · exact ok.bound old

theorem newNames (named : Named params ids) (ok : Admitted ids log ds Γ) {i : Fin 4}
    {q : QuotientEntry} (index : q.index = ids.slot (paramDigest params (memberPin i)))
    (role : q.part = part i) (fresh : Fresh Γ q.index) : NewNames ds (.quotient q) := by
  intro c hc d hd old ho eq
  obtain rfl := List.mem_singleton.mp hc
  have mem : (old.1, old.2) ∈ historyEntries ds := List.mem_flatMap.mpr ⟨d, hd, ho⟩
  have label : ids.name q.index = memberName q.part := by
    rw [index, role]
    exact member_name named i
  have same : q.index = old.1 := ids.labels (label.trans (eq.trans (ok.recorded.named mem).symm))
  rw [← same] at mem
  obtain ⟨_, _, _, has⟩ := (typeInHistory ok.reaches q.index).mpr ⟨_, mem⟩
  exact fresh _ _ _ has

end VLean.K.History.Quotient
