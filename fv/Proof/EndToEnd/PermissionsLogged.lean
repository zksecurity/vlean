import Proof.EndToEnd.Encoding

/-! The canonical permission records are hashed under the same permutation
as the submitted statement. Each address is supported by a fully logged
schedule, including its type and prerequisite declarations. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open J0.Encoding (logOf unpack)
open private permissionProgram permissionProgramDefined from Proof.EndToEnd.Encoder.Permissions
open private build_bind_iff Preserves preserves_foldlM preserves_failure preserves_bind
  preserves_liftOption preserves_blockAddresses preserves_simpleHashes preserves_pure
  ensures_axiomPreimage empty_wellFormed from Proof.EndToEnd.EncodingSchedule

private theorem permission_build {p : Permission} {address : Preimage} {schedule : Schedule}
    (built : (permissionProgram p).run {} = some (address, schedule)) :
    schedule.WellFormed ∧ address.Backward schedule.size := by
  unfold permissionProgram at built
  obtain ⟨addresses, before, deps, rest⟩ := build_bind_iff.mp built
  have wf : before.WellFormed := by
    refine (preserves_foldlM _ ?_ _ empty_wellFormed deps).1
    intro addrs decl
    cases decl
    all_goals
      repeat first
        | apply preserves_failure
        | apply preserves_bind (preserves_liftOption _); intro _
        | apply preserves_bind (preserves_blockAddresses _ _); intro _
        | apply preserves_bind (preserves_simpleHashes _ _); rintro ⟨a, info⟩
        | apply preserves_pure
  obtain ⟨result, after, axiomStep, returned⟩ := build_bind_iff.mp rest
  have eq : some (result.2, after) = some (address, schedule) := returned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact (ensures_axiomPreimage _ _ wf axiomStep).1

def PermissionOpening (log : J0.Log) (p : Permission) (d : Digest) : Prop :=
  ∃ (address : Preimage) (schedule : Schedule) (digests : Array Digest) (blocks : List Digest),
    (permissionProgram p).run {} = some (address, schedule) ∧
    schedule.WellFormed ∧ digests.size = schedule.size ∧
    (∀ i step, schedule.reversed.reverse[i]? = some step → EntryLogged log digests i step) ∧
    address.payload.mapM (Payload.resolve digests) = some blocks ∧
    J0.Absorb log J0.zero (unpack address.header :: blocks.map unpack) (unpack d)

theorem permission_logged {p : Equiv.Perm Block} {start finish seen : Finset Block}
    {permission : Permission} {d : Digest}
    (run : (d, finish) ∈ support
      ((simulateQ (forward p) (axiomAddress permission)).run start))
    (le : finish ⊆ seen) : PermissionOpening (logOf p seen) permission d := by
  have built := Option.some_get (permissionProgramDefined permission)
  unfold axiomAddress at run
  generalize ((permissionProgram permission).run {}).get (permissionProgramDefined permission) =
    pair at run built
  obtain ⟨address, schedule⟩ := pair
  obtain ⟨wf, backward⟩ := permission_build built.symm
  obtain ⟨digests, mid, steps, last⟩ := mem_support_forward_bind_iff.mp run
  have earlier := (simulateQ_forward_subset last).trans le
  obtain ⟨size, logged⟩ := execute_logged steps earlier wf
  obtain ⟨blocks, payload, absorb⟩ := executeObject_logged last le (size.symm ▸ backward)
  exact ⟨address, schedule, digests, blocks, built.symm, wf, size, logged, payload, absorb⟩

theorem permissions_logged {p : Equiv.Perm Block} {start finish seen : Finset Block}
    {permissions : List Permission} {allowed : List Digest}
    (run : (allowed, finish) ∈ support
      ((simulateQ (forward p) (permissions.mapM axiomAddress)).run start))
    (le : finish ⊆ seen) :
    List.Forall₂ (PermissionOpening (logOf p seen)) permissions allowed := by
  induction permissions generalizing start allowed with
  | nil =>
    simp only [List.mapM_nil, mem_support_forward_pure_iff] at run
    rw [run.1]
    exact .nil
  | cons permission rest ih =>
    rw [List.mapM_cons] at run
    obtain ⟨d, mid, head, tail⟩ := mem_support_forward_bind_iff.mp run
    obtain ⟨ds, after, rest, done⟩ := mem_support_forward_bind_iff.mp tail
    obtain ⟨rfl, rfl⟩ := mem_support_forward_pure_iff.mp done
    exact .cons (permission_logged head ((simulateQ_forward_subset rest).trans le)) (ih rest)

end VLean.EndToEnd.Encoder
