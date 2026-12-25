import Proof.EndToEnd.Readback.Reserved.Catalog.Located
import Proof.EndToEnd.Readback.Reserved.Catalog.Children
import Proof.EndToEnd.Readback.Reserved.Catalog.Records
import Proof.EndToEnd.Readback.Reserved.Records
import Proof.EndToEnd.Readback.Reserved.Auto

/-! Interpret every name used by the reserved checks from the same
assignment and earlier history, including the dependencies of Char and String. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K K.History K.History.Reuse Core.Admission Core.Families
open Core.Families.Nested (PublicBlock)
open K.History.Batch (PackageChecks Backing)

variable {key : OracleCircuit} {params : Array F} {arena : Nat → Vector F 8} {log : J0.Log}
  {ids : Assignment} {ds : List Declaration} {Γ : Context}
  (replay : ExportCore.SetupReplay arena params log) (layout : Layout key)
  (setup : K.History.Setup params log) (checks : PackageChecks key)
  (extended : Extended arena log ids)

include replay layout setup checks extended

theorem policy_of_setup : Policy key params log ids := by
  constructor
  · intro ds Γ q d old covered binding label typed inside free
    obtain ⟨n, mem, rfl⟩ := locate_point replay setup.good extended binding label inside free
    exact dependency_point replay setup.good extended.1 old covered binding label typed mem
  · intro ds Γ B roles ann after b old covered step placed labels e mem inside free
    have entry : e.constant ∈ (PublicBlock.mk B []).constants :=
      List.mem_append_left _ (List.mem_map.mpr ⟨_, mem, rfl⟩)
    obtain ⟨n, root, under⟩ := locate_member replay setup.good extended placed entry
      (labels e mem) inside free
    have record : described log ids (arena n).toList := by
      rcases List.mem_append.mp root with root|root
      · exact ReservedNames.described_of_setup replay setup.good extended.1.basic root
      · exact described_of_setup replay setup.good extended.1 root
          (children_of_placed replay setup placed _ entry under)
    obtain ⟨id, addr, desc⟩ := record
    exact covered.family old step labels (desc.matched layout setup checks placed labels entry under)
  · intro b p placed nested x mem label free inside
    obtain ⟨_, root, under⟩ := locate_member replay setup.good extended placed mem label inside free
    exact no_nested replay setup placed nested mem root under

theorem covered_of_setup (retain : Retains key params ids log) (old : Admitted ids log ds Γ) :
    Covered ds := by
  exact (policy_of_setup replay layout setup checks extended).covered retain old

theorem point_policy (named : Pins.Named params ids) (retain : Retains key params ids log)
    (b : K.History.Batch key params log) (backed : Backing key params log b.events) :
    b.PointPolicy ids := by
  have policy := policy_of_setup replay layout setup checks extended
  apply Pins.point_policy layout setup checks named retain b backed
    (policy.point_checks replay setup.good extended.1 retain)
  intro ds Γ q old binding label typed
  exact Pins.autoParam_matches replay layout setup checks retain extended.1.basic extended.2.1
    old binding label typed.type

end VLean.EndToEnd.ReservedNames.Catalog
