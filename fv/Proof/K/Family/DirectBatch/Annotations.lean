import Proof.K.Family.Tele
import Proof.K.Family.Constructors
import Proof.K.History.Closure
import Proof.K.History.Tables

/-! The annotation map of a direct block. A request on bus 79 compares the
address of a head with the four addresses committed at setup, whether or not a
declaration of that address has been admitted. The rules use the annotations
of the admitted history. The two maps agree at every slot that the history
types, and the field domains of a direct block mention only such slots. -/

set_option autoImplicit false
namespace VLean.K.Family.DirectBatch
open Swirl Core Core.Families Core.Admission
open CoreSoundness.Locality (Kept)
open ExportCore (paramDigest)
open EndToEnd.Pins (Index label Named)
open Slot.Reserved (addressPin)
open TermAdmission (HasType historyEntries typeInHistory)

/-- The annotation arity that the committed addresses give to a slot. -/
noncomputable def pinned (params : Array F) (slot : J0.Digest → Nat) (s : Nat) : Option Nat := by
  classical
  exact if s = slot (paramDigest params 1552) ∨ s = slot (paramDigest params 1584) then some 2
    else if s = slot (paramDigest params 1616) ∨ s = slot (paramDigest params 1648) then some 1
    else none

variable {params : Array F} {log : J0.Log} {ids : History.Assignment}

/-- The four annotations among the reserved declarations. -/
def optParam : Index := ⟨32, by decide⟩
def autoParam : Index := ⟨33, by decide⟩
def outParam : Index := ⟨34, by decide⟩
def semiOutParam : Index := ⟨35, by decide⟩

theorem annotation_pins :
    paramDigest params 1552 = addressPin params optParam ∧
    paramDigest params 1584 = addressPin params autoParam ∧
    paramDigest params 1616 = addressPin params outParam ∧
    paramDigest params 1648 = addressPin params semiOutParam := ⟨rfl, rfl, rfl, rfl⟩

theorem annotation_labels :
    label optParam = .str .anonymous "optParam" ∧ label autoParam = .str .anonymous "autoParam" ∧
    label outParam = .str .anonymous "outParam" ∧ label semiOutParam = .str .anonymous "semiOutParam" := by decide

/-- The map is the one that the requests on bus 79 compare with. -/
theorem pinned_address (setup : History.Setup params log) (address : J0.Digest) :
    Tele.Pinned params address (pinned params ids.slot (ids.slot address)) := by
  obtain ⟨_, replay⟩ := setup.replay
  have apart {i j : Index} (h : i ≠ j) : addressPin params i ≠ addressPin params j :=
    fun same => h (EndToEnd.Pins.distinct replay setup.good same)
  obtain ⟨p, q, x, y⟩ := annotation_pins (params := params)
  have eq (e : J0.Digest) : ids.slot address = ids.slot e ↔ address = e := ids.distinct.eq_iff
  constructor <;> simp only [pinned, eq, p, q, x, y] <;> intros <;> subst_vars <;>
    simp_all [apart (i := outParam) (j := optParam) (by decide), apart (i := outParam) (j := autoParam) (by decide),
      apart (i := semiOutParam) (j := optParam) (by decide), apart (i := semiOutParam) (j := autoParam) (by decide)]

/-- A nested block introduces no protected name in an admitted history. -/
theorem nestedUnprotected {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ) :
    TermAdmission.NestedUnprotected ds := by
  induction ok with
  | empty => intro _ mem; cases mem
  | point _ _ _ ih | quotient _ _ _ ih | family _ _ _ _ _ ih =>
    intro p mem
    exact ih p (by simpa using mem)
  | nested _ _ unprotected _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with same | old
    · cases same
      exact unprotected
    · exact ih p old

/-- At a slot that the history types, the committed addresses give the
annotation of the history. -/
theorem pinned_agrees {ds : List Declaration} {Γ : Context} (named : Named params ids)
    (ok : History.Admitted ids log ds Γ) {s : Nat} (typed : HasType Γ s) :
    pinned params ids.slot s = Reserved.annotations (canonical ds) s := by
  have at_ (i : Index) : s = ids.slot (addressPin params i) ↔ canonical ds s = some (label i) := by
    constructor
    · rintro rfl
      obtain ⟨n, listed⟩ := (typeInHistory ok.reaches _).mp typed
      obtain rfl : label i = n := (named i).symm.trans (ok.recorded.named listed)
      exact TermAdmission.canonicalProtected ok.reaches (nestedUnprotected ok.reaches) listed
        (EndToEnd.Pins.protected_iff.mpr ⟨i, rfl⟩)
    · intro hit
      have same := ok.recorded.named (TermAdmission.canonicalEntry hit)
      exact ids.labels (same.trans (named i).symm)
  obtain ⟨p, q, x, y⟩ := annotation_pins (params := params)
  obtain ⟨p', q', x', y'⟩ := annotation_labels
  simp only [pinned, p, q, x, y, at_, p', q', x', y']
  unfold Reserved.annotations
  cases canonical ds s with
  | none => simp
  | some n => simp

/-- `Strips` reads the annotations of the constants of its subject only. -/
theorem strips_congr {ann ann' : Nat → Option Nat} {e out : VLean.Expr} (h : Strips ann e out)
    (kept : Kept (fun s => ann s = ann' s) e) : Strips ann' e out := by
  induction h with
  | keep spine unmatched =>
    refine .keep spine fun c us head => ?_
    have same := (Tele.kept_spine spine kept).1
    rw [head] at same
    exact fun hit => unmatched c us head (Eq.trans same hit)
  | wrapper spine arity _ ih =>
    obtain ⟨head, args⟩ := Tele.kept_spine spine kept
    exact .wrapper spine (Eq.trans (Eq.symm head) arity) (ih (args _ (List.mem_cons_self ..)))

variable {ann ann' : Nat → Option Nat} {roles : Roles} {Γ ΓR : Context} {b : Block} {m : Member}

/-- A field domain is closed and typed before the block, so agreement at the
typed slots is enough. -/
theorem constructor_congr (agree : ∀ s, HasType Γ s → ann s = ann' s) {l : Level} {j : Nat}
    {c : Constructor} {minor : VLean.Expr} (h : DirectConstructor ann Γ ΓR b m l j c minor) :
    DirectConstructor ann' Γ ΓR b m l j c minor := by
  obtain ⟨⟨field, read, shape, body⟩, equation⟩ := h
  refine ⟨⟨field, ?_, shape, body⟩, equation⟩
  cases read with
  | nullary count type => exact .nullary count type
  | field domain shifted count type closed independent formed bare positive shift =>
    have kept : Kept (fun s => ann s = ann' s) domain := by
      obtain ⟨_, ⟨_, check, _⟩, _⟩ := formed
      exact closedCheckKept agree check closed.1
    exact .field domain shifted count type closed independent formed (strips_congr bare kept) positive shift

/-- The direct rules depend on the annotations at the typed slots only. -/
theorem direct_congr (agree : ∀ s, HasType Γ s → ann s = ann' s)
    (h : Constructors.Direct roles ann Γ b m) : Constructors.Direct roles ann' Γ b m := by
  rcases h with ⟨flag, h⟩ | ⟨flag, h⟩
  · obtain ⟨l, minors, sort, elim, shape, rows⟩ := h.shape
    exact .inl ⟨flag, { h with
      shape := ⟨l, minors, sort, elim, shape, fun j c minor hc hm =>
        constructor_congr agree (rows j c minor hc hm)⟩ }⟩
  · obtain ⟨l, minors, flags, sort, elim, shape, length, any, rows⟩ := h.shape
    refine .inr ⟨flag, { h with
      shape := ⟨l, minors, flags, sort, elim, shape, length, any, fun j c minor on hc hm hf => ?_⟩ }⟩
    cases rows j c minor on hc hm hf with
    | ordinary step => exact .ordinary (constructor_congr agree step)
    | recursive count type minorShape body equation => exact .recursive count type minorShape body equation

/-- The block's fixed columns add no type. -/
theorem columns_typed {s : Nat} (typed : HasType (withColumns Γ b roles) s) : HasType Γ s := typed

end VLean.K.Family.DirectBatch
