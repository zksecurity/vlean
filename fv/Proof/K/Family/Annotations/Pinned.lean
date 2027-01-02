import Proof.J0.AddressHeader
import Proof.K.Family.Annotations.Transport
import Proof.K.History.Closure

/-! The two annotation maps of a staged block. The rows compare the addresses
of heads with four addresses committed at setup, and the rules use the
annotations of the admitted history.

The maps agree at the slots typed before the block (`pinned_agrees`). At an own
slot of the block both are empty, unless an earlier declaration has this slot:
the setup transcript opens the four addresses to definitions, and the address
of an entry of a block opens to a member of a package. Neither the freshness of
the block nor the policy on protected names is a premise. -/

set_option autoImplicit false
namespace VLean.K.Family.Annotations
open Swirl J0 Core Core.Families Core.Admission
open EndToEnd.Pins (Index Named)
open Slot.Reserved (addressPin)
open TermAdmission (HasType typeInHistory canonicalEntry owned)
open DirectBatch (pinned pinned_agrees annotation_pins)
open History.Closure (Receives)
open Point (PackageAddress PackageMember BoundFamily)

variable {params : Array F} {log : Log} {ids : History.Assignment} {ds : List Declaration} {Γ : Context}
  {b : Block} {m : Member} {roles : Roles}

set_option maxRecDepth 3000 in
/-- The setup transcript opens each of the four annotation addresses to a
definition with one universe parameter. -/
theorem annotation_header (setup : History.Setup params log) {i : Index} (annotation : 32 ≤ i.val) :
    (Expressions.blocks log (addressPin params i)).head? = some address![49, 1, 0, 0] := by
  obtain ⟨arena, replay⟩ := setup.replay
  have good := setup.good
  have at_ : ∀ n xs, (n, xs) ∈ EndToEnd.Pins.paths → xs.head? = some 97 →
      (Expressions.blocks log (arena n).toList).head? = some address![49, 1, 0, 0] := by
    intro n xs mem first
    rw [EndToEnd.Pins.read_path replay good n xs mem, List.head?_map, first]
    rfl
  rw [(Slot.Reserved.pinDigests_of_replay replay i.isLt).2]
  obtain ⟨i, lt⟩ := i
  have cases_ : i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by
    have : i < 36 := lt
    simp only at annotation
    omega
  rcases cases_ with rfl | rfl | rfl | rfl
  · exact at_ 8774 [97, 8767, 8770, 8773] (by decide) rfl
  · exact at_ 9650 [97, 8777, 9645, 9649] (by decide) rfl
  · exact at_ 1266 [97, 1259, 1262, 1265] (by decide) rfl
  · exact at_ 9656 [97, 9653, 1262, 1265] (by decide) rfl

/-- An address that opens to a member of a package is no annotation address. -/
theorem package_apart (setup : History.Setup params log) {address : Digest} (package : PackageAddress log address)
    {i : Index} (annotation : 32 ≤ i.val) : address ≠ addressPin params i := by
  rintro rfl
  obtain ⟨h, tail, tag, opened⟩ := package
  have header := annotation_header setup annotation
  rw [Expressions.blocks_of_absorb setup.good opened, List.head?_cons, Option.some.injEq] at header
  subst header
  revert tag
  decide

/-- The committed addresses give no annotation to a member of a package. -/
theorem pinned_package (setup : History.Setup params log) {address : Digest} (package : PackageAddress log address) :
    pinned params ids.slot (ids.slot address) = none := by
  obtain ⟨p, q, x, y⟩ := annotation_pins (params := params)
  have apart (i : Index) (annotation : 32 ≤ i.val) : ids.slot address ≠ ids.slot (addressPin params i) :=
    fun same => package_apart setup package annotation (ids.distinct same)
  simp only [pinned, p, q, x, y, apart DirectBatch.optParam (by decide), apart DirectBatch.autoParam (by decide),
    apart DirectBatch.outParam (by decide), apart DirectBatch.semiOutParam (by decide), or_self, ite_false]

/-- The history gives no annotation to a slot that it does not type. -/
theorem annotations_untyped (ok : Admits ds Γ) {s : Nat} (untyped : ¬HasType Γ s) :
    Reserved.annotations (canonical ds) s = none := by
  have absent : canonical ds s = none := by
    cases hit : canonical ds s with
    | none => rfl
    | some n => exact absurd ((typeInHistory ok s).mpr ⟨n, canonicalEntry hit⟩) untyped
  simp [Reserved.annotations, absent]

/-- The two maps agree at the slot of a member of a package, typed or not. -/
theorem package_agrees (named : Named params ids) (setup : History.Setup params log)
    (ok : History.Admitted ids log ds Γ) {i : Nat} {role : F}
    (member : PackageMember log (Judgment.references log ids.slot) i 54 role) :
    pinned params ids.slot i = Reserved.annotations (canonical ds) i := by
  by_cases typed : HasType Γ i
  · exact pinned_agrees named ok typed
  · obtain ⟨address, rfl, package⟩ := member.origin (by simp)
    rw [annotations_untyped ok.reaches typed]
    exact pinned_package setup package

/-- **The premise of the transport.** The two maps agree at the slots typed
before the block and at the entries of the block. -/
theorem pinned_receives (named : Named params ids) (setup : History.Setup params log)
    (ok : History.Admitted ids log ds Γ) (bound : BoundFamily log (Judgment.references log ids.slot) b) :
    Receives (Same (pinned params ids.slot) (Reserved.annotations (canonical ds))) Γ b :=
  ⟨fun _ typed => pinned_agrees named ok typed, fun e mem => package_agrees named setup ok (bound e mem)⟩

/-! ### The rules under the annotations of the history -/

section Rules
variable (named : Named params ids) (setup : History.Setup params log)
  (ok : History.Admitted ids log ds Γ) (bound : BoundFamily log (Judgment.references log ids.slot) b)
include named setup ok bound

theorem indexed_of_pinned (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type)
    (h : IndexedMember roles (pinned params ids.slot) (withColumns Γ b roles) b m) :
    IndexedMember roles (Reserved.annotations (canonical ds)) (withColumns Γ b roles) b m :=
  indexed_congr (columns_closed (History.closed_of_admits ok.reaches)) (columns_owned (owned ok.reaches).1)
    (columns_receives (pinned_receives named setup ok bound)) types h

theorem recursive_of_pinned (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type)
    (h : RecursiveMember roles (pinned params ids.slot) (withColumns Γ b roles) b m) :
    RecursiveMember roles (Reserved.annotations (canonical ds)) (withColumns Γ b roles) b m :=
  recursive_congr (columns_closed (History.closed_of_admits ok.reaches)) (columns_owned (owned ok.reaches).1)
    (columns_receives (pinned_receives named setup ok bound)) types h

theorem mutual_of_pinned {L : MutualLayout}
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type)
    (h : MutualFamily roles (pinned params ids.slot) (withColumns Γ b roles) b L) :
    MutualFamily roles (Reserved.annotations (canonical ds)) (withColumns Γ b roles) b L :=
  mutual_congr (columns_closed (History.closed_of_admits ok.reaches)) (columns_owned (owned ok.reaches).1)
    (columns_receives (pinned_receives named setup ok bound)) types h

/-- **The family step under the annotations of the history.** -/
theorem step_of_pinned {after : Context} (h : FamilyStep roles (pinned params ids.slot) Γ b after) :
    FamilyStep roles (Reserved.annotations (canonical ds)) Γ b after :=
  step_congr (History.closed_of_admits ok.reaches) (owned ok.reaches).1 (pinned_receives named setup ok bound) h

end Rules

end VLean.K.Family.Annotations
