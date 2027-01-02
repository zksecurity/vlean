import Proof.J0.AddressHeader
import Proof.K.Nested.Formation.Distinct

/-! Examples for the premises on addresses. A block with one constant in each
role has addresses in a log without collisions. In a log with a collision the
same constants can have equal indices, so the premise `¬Bad log` is necessary. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Distinct
open Swirl J0 Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck

private def d (x : F) : Digest := [x, 0, 0, 0, 0, 0, 0, 0]

/-- The two compressions of an address. The second block of each address in the
example is the digest 9. -/
private def calls (role i mid out : F) : Log :=
  [⟨zero, address![54, role, i, 0], d mid⟩, ⟨d mid, d 9, d out⟩]

/-- The type, its constructor, its recursor and the recursor of an auxiliary
type, with four different addresses. -/
private def goodLog : Log := calls 0 0 10 20 ++ calls 1 0 11 21 ++ calls 2 0 12 22 ++ calls 2 1 13 23

/-- The last two addresses are equal. -/
private def badLog : Log := calls 0 0 10 20 ++ calls 1 0 11 21 ++ calls 2 0 12 22 ++ calls 2 1 13 22

private def constant (index : Nat) : Constant := ⟨index, .anonymous, .sort .zero⟩

private def block (former ctor recursor auxiliary : Nat) : PublicBlock where
  original :=
    { numUniverses := 0, numParams := 0, recursive := false, large := false
      members := [{ former := constant former, numIndices := 0, recursor := constant recursor, isK := false
                    ctors := [{ constant ctor with numFields := 0, rhs := .sort .zero }] }] }
  auxiliary := [⟨constant auxiliary, 0, []⟩]

private theorem located_of_log {log : Log} (slot : Digest → Nat) {e f g h : F}
    (sub : calls 0 0 10 e ++ calls 1 0 11 f ++ calls 2 0 12 g ++ calls 2 1 13 h ⊆ log) :
    ∀ x ∈ placements (block (slot (d e)) (slot (d f)) (slot (d g)) (slot (d h))),
      Located log slot x.1.index x.2 := by
  have opens : ∀ {role i mid out : F}, calls role i mid out ⊆ log → Opens log role i 0 (d out) := fun own =>
    ⟨d 9, .step (own (.head _)) (.step (own (.tail _ (.head _))) .done)⟩
  have inside := List.append_subset.mp sub
  have inside' := List.append_subset.mp inside.1
  have inside'' := List.append_subset.mp inside'.1
  intro x mem
  change x ∈ [(_, Position.former 0), (_, Position.ctor 0 0), (_, Position.recursor 0),
    (_, Position.recursor 1)] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨by simp [code], by simp [code], _, rfl, opens inside''.1⟩
  · exact ⟨by simp [code], by simp [code], _, rfl, opens inside''.2⟩
  · exact ⟨by simp [code], by simp [code], _, rfl, opens inside'.2⟩
  · exact ⟨by simp [code], by simp [code], _, rfl, opens inside.2⟩

private theorem good : ¬Bad goodLog := by
  unfold Bad
  decide

/-- The premises hold together, and the theorem applies. -/
example (slot : Digest → Nat) (inj : Function.Injective slot) :
    [slot (d 20), slot (d 21), slot (d 22), slot (d 23)].Nodup :=
  nodup_of_located (p := block _ _ _ _) good inj (located_of_log slot (List.Subset.refl goodLog))

/-- With a collision, each constant has its address and two indices are equal. -/
example (slot : Digest → Nat) : ∃ p, (∀ x ∈ placements p, Located badLog slot x.1.index x.2) ∧
    ¬(p.constants.map (·.index)).Nodup := by
  refine ⟨_, located_of_log slot (List.Subset.refl badLog), ?_⟩
  change ¬[slot (d 20), slot (d 21), slot (d 22), slot (d 22)].Nodup
  simp

/-- An assignment of indices to digests exists. -/
example : ∃ slot : Digest → Nat, Function.Injective slot := ⟨_, Encodable.encode_injective⟩

end VLean.K.Nested.Formation.Distinct
