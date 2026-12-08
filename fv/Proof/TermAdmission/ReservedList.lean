import Proof.Families.ListExample
import Proof.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.TermAdmission.ReservedList
open Core Core.Admission Core.Families
open Core.Families.Example.ListFamily (block member nilCtor consCtor certificate typeBounds ruleBounds)

private abbrev roles := Reserved.roles (canonical [])
private abbrev annotations := Reserved.annotations (canonical [])
private abbrev context := published roles empty block

theorem reached : Admits [.family block] context :=
  .family .empty (fun _ _ _ _ _ old => old.elim) (by simp [NewNames]) (fun _ _ _ => by decide)
    (.recursive member (certificate (by decide)) (by decide) (by decide) rfl typeBounds ruleBounds)

theorem witness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (nil cons : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [nil,cons] ∧
      b.numParams = 1 ∧ b.numUniverses = 1 ∧ b.recursive = true ∧
      m.former.name = ConLeche.listName ∧
      canonical h.declarations m.former.index = some ConLeche.listName ∧
      canonical h.declarations nil.index = some ConLeche.listNilName ∧
      canonical h.declarations cons.index = some ConLeche.listConsName ∧
      Γ.1.stringAddress nil.index = some .listNil ∧ Γ.1.stringAddress cons.index = some .listCons := by
  exact ⟨context,⟨_,reached⟩,block,member,nilCtor,consCtor,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    by decide,by decide,by decide,rfl,rfl⟩

end VLean.TermAdmission.ReservedList
