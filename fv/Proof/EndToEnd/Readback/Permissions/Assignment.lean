import Proof.EndToEnd.Readback.Reserved.Assignment

/-! The shared assignment labels every address of an opened permission.
In particular, the Eq and quotient prerequisites use their setup names,
and recursors are named through their own former. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl Encoder ReservedNames K.History
open ConLeche (Name)
open J0.Encoding (unpack)

variable {params : Array F} {arena : Nat → Vector F 8} {log : J0.Log} {ids : Assignment}
  {p : Permission} {a : J0.Digest} {n : Name} {d : Digest}

def Plain (p : Permission) (n : Name) : Prop :=
  (p, n) ∈ prerequisites ∨ ∃ e ∈ nodes, n = e.1

private def classified (p : Permission) (n : Name) : Bool :=
  prerequisites.contains (p,n) || nodes.any (fun e => n == e.1) ||
    families.any fun e => e.1 == p && n == e.2.1.str "rec" &&
      (prerequisites.contains (p,e.2.1) || nodes.any fun k => e.2.1 == k.1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem checked (p : Permission) : (table p).all (fun e => classified p e.1) = true := by
  cases p <;> decide +kernel

theorem Dependency.cases (dep : Dependency log p n a) :
    Plain p n ∨ ∃ t c, (p,t,c) ∈ families ∧ n = t.str "rec" ∧ Plain p t := by
  obtain ⟨_, _, x, _, found, _⟩ := dep
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
  have mem : (n,x) ∈ table p := by rw [eq]; simp
  have test := List.all_eq_true.mp (checked p) _ mem
  simp only [classified, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
    beq_iff_eq, Bool.and_eq_true] at test
  rcases test with plain | ⟨⟨q,t,c⟩, inList, ⟨rfl, label⟩, parent⟩
  · exact .inl plain
  · exact .inr ⟨t,c,inList,label,parent⟩

private theorem nodes_read : ∀ e ∈ nodes, (e.2,e.1) ∈ ReservedNames.dependencies := by
  decide +kernel

variable (replay : K.ExportCore.SetupReplay arena params log) (setup : K.History.Setup params log)
  (labels : Labels arena ids) (perm : PermissionNames log ids)
include replay setup labels perm

theorem Dependency.plain_name (dep : Dependency log p n a) (plain : Plain p n) :
    ids.name (ids.slot a) = n := by
  rcases plain with simple|⟨⟨n,i⟩,mem,rfl⟩
  · exact perm a n (.inr ⟨p,simple,dep⟩)
  · rw [dep.node replay setup.functional mem]
    exact labels i n (nodes_read _ mem)

theorem Dependency.assigned (linked : Recursors.Linked log ids) (dep : Dependency log p n a) :
    ids.name (ids.slot a) = n := by
  rcases dep.cases with plain | ⟨t,c,mem,rfl,parent⟩
  · exact dep.plain_name replay setup labels perm plain
  obtain ⟨_, opened⟩ := dep.opening
  obtain ⟨_,_,_,head,_,recursor,family⟩ := family_of_opening opened mem
  rw [dep.unique setup.functional recursor, linked _ _ _ family.link,
    head.plain_name replay setup labels perm parent]
  rfl

omit labels in
theorem permission_name (pins : Pins.Named params ids) (opened : PermissionOpening log p d) :
    ids.name (ids.slot (unpack d)) = (permissionRecord p).name := by
  cases p with
  | propext => exact perm _ _ (.inl ⟨.propext, d, by decide, opened, rfl⟩)
  | choice => exact perm _ _ (.inl ⟨.choice, d, by decide, opened, rfl⟩)
  | quotSound =>
    rw [sound_pinned replay setup.functional opened]
    exact pins ⟨31, by decide⟩

end VLean.EndToEnd.Permissions
