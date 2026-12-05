import Spec.Rules.Families.Mutual
import Proof.Families.MutualCounts
import Proof.Families.IndexedFormer

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- Read the layout at the same position as its declared member. -/
def MutualFamily.memberLayout {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) : MutualMemberLayout :=
  L.members[i.val]'(by rw [family.memberCount]; exact i.isLt)

theorem MutualFamily.memberAt {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) :
    MutualMemberCheck ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
      b L i b.members[i] (family.memberLayout i) := by
  apply family.members i _ _ (List.getElem?_eq_getElem i.isLt)
  exact List.getElem?_eq_getElem (by rw [family.memberCount]; exact i.isLt)

def MutualFamily.constructorLayout {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) : MutualConstructorLayout :=
  (family.memberLayout i).ctors[j.val]'(by rw [(family.memberAt i).ctorCount]; exact j.isLt)

theorem MutualFamily.constructorAt {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) :
    MutualConstructor ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
      b L b.members[i] (family.memberLayout i).motive b.members[i].ctors[j] (family.constructorLayout i j) := by
  apply (family.memberAt i).ctors j _ _ (List.getElem?_eq_getElem j.isLt)
  exact List.getElem?_eq_getElem (by rw [(family.memberAt i).ctorCount]; exact j.isLt)

theorem MutualFamily.paramsCount {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) :
    L.params.length = b.numParams := by
  have bound : 0 < b.members.length := by have := family.several; omega
  exact (family.memberAt ⟨0,bound⟩).former.paramCount

theorem MutualFamily.motivesCount {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) :
    L.motives.length = b.members.length := by simp [MutualLayout.motives,family.memberCount]

theorem MutualFamily.constructorCounts {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) :
    L.members.map (fun ml => ml.ctors.length) = b.members.map (fun m => m.ctors.length) := by
  apply List.ext_getElem
  · simp [family.memberCount]
  · intro i hi hj
    have bound : i < b.members.length := by simpa using hj
    simpa only [List.getElem_map,MutualFamily.memberLayout,Fin.getElem_fin] using (family.memberAt ⟨i,bound⟩).ctorCount

theorem MutualFamily.minorsCount {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) :
    L.minors.length = b.constructors.length := by
  simp only [MutualLayout.minors,List.length_flatMap,List.length_map]
  rw [family.constructorCounts,Block.constructorCount]

theorem MutualFamily.prefixLength {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) :
    L.prefixVars.length = b.recPrefix := by
  simp only [MutualLayout.prefixVars,List.length_append]
  rw [family.paramsCount,family.motivesCount,family.minorsCount]
  rfl

/-- Only valid member positions enter the block shape; the default is
irrelevant to the members stored in the declaration list. -/
def MutualFamily.normalized {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (i : Nat) : ConLeche.Expr :=
  if h : i < b.members.length then
    let k : Fin b.members.length := ⟨i,h⟩
    let ml := family.memberLayout k
    preparedFormer b n b.members[k].former.type (L.params ++ ml.indices) ml.result
  else .sort .zero

def MutualFamily.shape {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names) :
    ConLeche.BlockShape :=
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  mutualBlock b n (family.normalized n) (preparedLevel b n (family.memberLayout first).result)

end VLean.Core.Families
