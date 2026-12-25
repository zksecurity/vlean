import Proof.K.Family.RuleFields.Address

/-! Every row that computes a rule digest gives the fields of the rule once.

The count of the fields is the public flag of the constructor. The rows of AIRs
214 and 242 set it to one. A row of AIR 212 takes it from the private flag of its
block, and no seal is private. This needs neither a request on bus 82 nor a
nonzero multiplicity of the rule digest. -/

set_option autoImplicit false
namespace VLean.K.Family.RuleFields
open Swirl J0 Expressions ExportCore
open LevelNorm (Member on)
open Judgment.Normal (Active)
open Nested.Publication (active_of_row)
open Slot.FamilyIds (checkPorts Port air_at family_public)
open RecItem (LocalPlan localPlans Opens sent_of_row)
open GroupedExport (hashRequest)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event} {log : Log}
  {a : Air} {r : Frame} {g : Giver} {p : LocalPlan}

theorem givers_plans : givers.map Giver.plan = localPlans := rfl

/-- The constructor belongs to the block at the rank `q`. -/
def OfBlock (events : List Event) (q ctor : F) : Prop :=
  ∃ kind universes ty value hasValue ax rest,
    ((7, ctor :: kind :: universes :: ty :: value :: hasValue :: ax :: q :: rest), (1 : F)) ∈ events

theorem giver_active (listed : g ∈ givers) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (mem : a ∈ key.circuit.airs) (airId : a.id = g.plan.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur g.plan.gate = 1) : Active params events g.rule r := by
  have list := ports_checked checked
  simp only [checkPorts, Bool.and_eq_true] at list
  have content := List.all_eq_true.mp list.2 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem listed))
  change (key.circuit.airs[g.plan.air]?).any _ = true at content
  rw [← airId, air_at batch mem, Option.any_some, Port.check, Bool.and_eq_true] at content
  exact active_of_row batch content.2 accepted included live

/-- The row gives the fields once. -/
theorem giver_gives (listed : g ∈ givers) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (sealed : Family.Seal.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (mem : a ∈ key.circuit.airs) (airId : a.id = g.plan.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur g.plan.gate = 1) :
    ((134, g.message.map (total params r)), (-1 : F)) ∈ events := by
  have h := giver_active listed batch checked mem airId accepted included live
  have flag := h.poly (e := g.sentIs) List.mem_cons_self
  have sent : cell r.cur g.sent = 1 := by
    have shape : givers.all (fun g => match g.hidden with
        | none => true
        | some col => decide (g.plan.air = 212 ∧ g.plan.gate = 1 ∧ col = 429)) = true := by decide
    have shape := List.all_eq_true.mp shape g listed
    unfold Giver.sentIs at flag
    cases secret : g.hidden with
    | none =>
      simp only [secret, total] at flag
      grind
    | some col =>
      simp only [secret, decide_eq_true_eq] at shape
      obtain ⟨air, gate, rfl⟩ := shape
      have active : Active params events Family.Seal.ctor r := by
        have content := sealed
        simp only [Family.Seal.checkInventory, Bool.and_eq_true, List.all_eq_true] at content
        have content := content.1.1.1.1.2 Family.Seal.ctor (by simp [Family.Seal.rows])
        rw [show Family.Seal.ctor.air = a.id from (airId.trans air).symm, air_at batch mem,
          Option.any_some] at content
        exact active_of_row batch content accepted included (by rw [gate] at live; exact live)
      have zero : cell r.cur 429 = 0 := (family_public batch sealed privacy).2 active
      simp only [secret, total, zero] at flag
      grind
  have give := h.send (it := ⟨134, g.message, .neg (.mul (c g.plan.gate) (c g.sent)), 1⟩) List.mem_cons_self
  have one : -((1 : F) * 1) = -1 := by decide
  simpa only [emit, total, live, sent, one] using give

/-- Except for a rule of an auxiliary recursor, the constructor belongs to the
block that the row publishes. -/
theorem giver_block (listed : g ∈ givers) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (mem : a ∈ key.circuit.airs) (airId : a.id = g.plan.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur g.plan.gate = 1) (own : g.plan.gate ≠ 55) :
    OfBlock events (cell r.cur g.rank) (cell r.cur g.plan.ctor) := by
  have h := giver_active listed batch checked mem airId accepted included live
  have shape : givers.all (fun g => match g.own with
      | none => decide (g.plan.gate = 55)
      | some col => decide (6 ≤ col)) = true := by decide
  have shape := List.all_eq_true.mp shape g listed
  cases at_ : g.own with
  | none =>
    simp only [at_, decide_eq_true_eq] at shape
    exact (own shape).elim
  | some col =>
    simp only [at_, decide_eq_true_eq] at shape
    have same := h.poly (e := .sub (c col) (c g.rank)) (by
      simp [Giver.rule, Slot.FamilyIds.rule, at_])
    have record := h.send (it := g.record col) (by
      simp [Giver.rule, Slot.FamilyIds.rule, at_])
    obtain ⟨n, rfl⟩ : ∃ n, col = n + 6 := ⟨col - 6, by omega⟩
    simp only [total] at same
    have eq : cell r.cur (n + 6) = cell r.cur g.rank := by grind
    simp only [emit, Giver.record, LevelNorm.need, Nat.add_sub_cancel, List.map_cons, total, live] at record
    have split : ((List.range' n 23).map c).map (total params r) =
        cell r.cur n :: cell r.cur (n + 1) :: cell r.cur (n + 2) :: cell r.cur (n + 3) ::
          cell r.cur (n + 4) :: cell r.cur (n + 5) :: cell r.cur (n + 6) :: L.cols r.cur (n + 7) 16 := rfl
    rw [split, eq] at record
    exact ⟨_, _, _, _, _, _, _, record⟩

/-! ## The operands of the rule digest on bus 82 -/

/-- The rule digest opens to the address of the constructor and to the digest of
the right side. Neither is relative to the block. -/
theorem plan_operands (batch : Batch key params pvs heights traces events)
    (addresses : Address.checkInventory key = true) (listed : p ∈ localPlans) (h : p.check a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur p.gate = 1) :
    Address.read traces (cell r.cur p.ctor) = rowDigest r p.address ∧
      ((29, cell r.cur p.rhs :: rowDigest r p.hash), (1 : F)) ∈ events := by
  simp only [LocalPlan.check, Bool.and_eq_true, List.contains_iff_mem] at h
  constructor
  · have owner := sent_of_row accepted included h.1.1.1.1.1.1.2
    unfold LocalPlan.ctorRequest at owner
    split at owner
    · refine Address.read_address batch addresses ?_
      simpa only [List.map_cons, total, rowDigest, Limbs.exprs, List.map_map,
        Function.comp_def] using owner (show total params r (c p.gate) = 1 from live)
    · have req := owner (show total params r (c p.gate) = 1 from live)
      simp only [List.map_cons, total] at req
      rw [Address.read_slot batch req]
      have minCol : 15 ≤ p.address := by
        have all : localPlans.all (fun plan => decide (15 ≤ plan.address)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp all p listed)
      simp only [← List.map_drop, List.drop_range', rowDigest, List.map_map, List.range_eq_range',
        Function.comp_def, total]
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add]
      congr 1
      omega
  · simpa only [hashRequest, List.map_cons, total, rowDigest, Limbs.exprs, List.map_map,
      Function.comp_def] using sent_of_row accepted included h.1.1.1.1.1.2
        (show total params r (hashRequest p.gate p.rhs p.hash).count = 1 from live)

end VLean.K.Family.RuleFields
