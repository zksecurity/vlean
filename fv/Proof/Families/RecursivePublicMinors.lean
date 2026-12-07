import Proof.Families.SharedPublicMinors
import Proof.Families.SharedPublicRecursorFrame

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

theorem RecursiveFrame.paramsTake {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m) :
    o.prefixVars.take b.numParams = o.params := by
  rw [← o.former.paramCount]
  exact List.take_left' rfl

theorem RecursiveFrame.minorSlot {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m)
    {j : Nat} {minor : Expr} (hit : o.minors[j]? = some minor) :
    o.prefixVars[b.numParams + 1 + j]? = some minor := by
  unfold RecursiveFrame.prefixVars
  rw [List.getElem?_append_right (by rw [o.former.paramCount]; omega),o.former.paramCount]
  rw [show b.numParams + 1 + j - b.numParams = j + 1 by omega]
  exact hit

theorem RecursiveFrame.minorAt {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m)
    {j : Nat} {minor : Expr} (hit : o.minors[j]? = some minor) :
    (sharedLocals o.prefixVars o.indices o.majorDepth o.majorType)[b.numParams + 1 + j]? = some minor := by
  have pm := o.minorSlot hit
  have lt := (List.getElem?_eq_some_iff.mp pm).1
  rwa [sharedLocals,List.getElem?_append_left (by simp; omega),List.getElem?_append_left lt]

theorem RecursiveFrame.minorsOf_eq {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m)
    (single : b.members = [m]) (ns : Names) :
    ConLeche.minorsOf ((closeDoms ns (sharedLocals o.prefixVars o.indices o.majorDepth o.majorType)).take
      b.recPrefix) b.numParams = (List.range m.ctors.length).map (fun j => b.numParams + 1 + j) := by
  let f := o.sharedFrame single
  let Q := sharedLocals o.prefixVars o.indices o.majorDepth o.majorType
  let pre := (closeDoms ns Q).take b.recPrefix
  have nQ : Q.length = b.recPrefix + m.numIndices + 1 := f.locals_length
  have nP : pre.length = b.recPrefix := by simp [pre,closeDoms,nQ]; omega
  have size : b.recPrefix = b.numParams + 1 + m.ctors.length := by
    simp [Block.recPrefix,Block.constructorCount,single]
  have motiveIn : o.motive ∈ o.prefixVars := List.mem_of_getElem? f.motiveSlot
  apply minorsOf_segment pre b.numParams (b.numParams + 1) m.ctors.length (by omega)
  intro q hq
  constructor
  · intro hm
    have := hm.1
    omega
  · rintro ⟨low,high⟩
    let j := q - (b.numParams + 1)
    have eq : q = b.numParams + 1 + j := by dsimp [j]; omega
    have jlt : j < m.ctors.length := by dsimp [j]; omega
    obtain ⟨minor,flag,hit,_,rec,_,checked⟩ := o.constructors ⟨j,jlt⟩
    obtain ⟨_,fields,_,_,_,hyps,_,_,_,_,_,_,opening,_,_,_,mn,_⟩ := checked.shape
    obtain ⟨hd,hcount,hhead⟩ := mn.closedDomain ns opening.fieldOrder rfl motiveIn
      f.locals_ordered f.locals_motive (o.minorAt hit) (by omega)
    rw [eq]
    refine ⟨by omega,?_⟩
    have lookup : pre[b.numParams + 1 + j]? = (closeDoms ns Q)[b.numParams + 1 + j]? :=
      List.getElem?_take_of_lt (by omega)
    rw [List.getD_eq_getElem?_getD,lookup,hd]
    simpa only [Option.getD_some,hcount] using hhead

end VLean.Core.Families
