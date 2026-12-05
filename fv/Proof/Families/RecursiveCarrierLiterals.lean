import Proof.Families.RecursiveInstallationFacts

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- Adding ordinary family records preserves every literal guard's lookup. -/
theorem RecursiveFrame.carrierLiteralLookup {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) (E : ConLeche.Env) (one : b.members = [member])
    (ordinary : ∀ e ∈ b.entries, ConLeche.litGuardNames.contains (n.constant e.constant.index) = false)
    (k : ConLeche.Name) (guard : k ∈ ConLeche.litGuardNames) :
    (o.carrierEnv n E).find? k = E.find? k := by
  have different (e : Entry) (mem : e ∈ b.entries) : n.constant e.constant.index ≠ k := by
    intro same
    have yes := List.contains_iff_mem.mpr guard
    rw [← same,ordinary e mem] at yes
    contradiction
  have ctor (ci) (mem : ci ∈ (o.ctorRecords n).reverse) : ci.name ≠ k := by
    have atName := List.mem_map_of_mem (f := ConLeche.ConstantInfo.name) (List.mem_reverse.mp mem)
    rw [o.ctorRecordNames n] at atName
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp atName
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
    have entry := List.mem_append_left b.recursors (List.mem_append_right b.formers (ctorEntryAt one hj))
    exact eq ▸ different _ entry
  have former : (o.formerInfo n).name ≠ k := different _ (formerEntry one)
  unfold RecursiveFrame.carrierEnv ConLeche.Env.find?
  rw [List.find?_append,List.find?_eq_none.mpr (fun x hx eq => ctor x hx (beq_iff_eq.mp eq))]
  exact find?_consC_ne former

theorem RecursiveFrame.carrierLiterals {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) (E : ConLeche.Env) (one : b.members = [member])
    (ordinary : ∀ e ∈ b.entries, ConLeche.litGuardNames.contains (n.constant e.constant.index) = false)
    {V : Type _} [ConLeche.SetTheory V] {M N : ConLeche.Name → List Nat → V}
    (base : OffBase E M) (off : OffBase (o.carrierEnv n E) N) (agree : AgreeOn E M N) :
    ∀ k ∈ ConLeche.litGuardNames, M k = N k := by
  intro k guard
  cases hit : E.find? k with
  | none => exact (base k hit).trans (off k ((o.carrierLiteralLookup n E one ordinary k guard).trans hit)).symm
  | some ci => exact agree k (by rw [hit]; rfl)

end VLean.Core.Families
