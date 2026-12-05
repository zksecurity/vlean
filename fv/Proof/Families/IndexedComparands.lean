import Proof.Families.IndexedRecursorShape
import Proof.Families.MajorDomain

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

/-- At the recursor's major position, the leading arguments and the level
instance come from the stored major domain. The trailing index arguments
do not enter the parameter comparison. -/
theorem IndexedFrame.comparands {b : Block} {m : Member} {roles : Roles} {Γ : Context}
    {ann : Nat → Option Nat} (o : IndexedFrame roles ann Γ b m) (single : b.members = [m])
    (n : Names) (c : Constructor) {us : List ConLeche.Level} {args : List ConLeche.Expr}
    (major : ConLeche.Expr) (len : args.length = b.recPrefix+m.numIndices)
    (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    {dom body : ConLeche.Expr}
    (res : ConLeche.piResidual (((m.recursor.translate n b.recFormals).type).instantiateLevelParams
      b.recFormals us) args = some (.forallE dom body)) :
    ∃ vs, dom.getAppFn = .const (n.constant m.former.index) vs ∧
      ConLeche.recFireComparands (blockRule b n c) b.numParams b.recFormals us (familyFormals b.numUniverses)
        (args ++ [major]) b.recPrefix = (vs,dom.getAppArgs.take b.numParams) := by
  let ns := declarationNames n b.recFormals
  let front := o.prefixVars ++ o.indices
  let more := (o.motive :: o.minors) ++ o.indices
  have layout : o.params ++ more = front := (List.append_assoc ..).symm
  have ord : OrderedBinders (o.params ++ more) := layout ▸ (orderedOfLocals o.recursor.localOrder).left
  have size : (o.params ++ more).length = b.recPrefix+m.numIndices := by
    rw [layout,List.length_append,o.prefixLength single,o.former.indexCount]
  have raw := closePiEq (fun _ _ _ _ _ => id) o.recursor.typeShape ns id Function.injective_id
  let tail := (term ns id (.app (apps o.motive o.indices) o.major)).abstract1 o.majorDepth 0
  change _ = closePiAt ns id (front ++ [o.major]) _ at raw
  rw [closePiAt,List.foldr_append] at raw
  change _ = closePiAt ns id front (.forallE (term ns id o.majorType) tail) at raw
  have maj : term ns id o.majorType = ConLeche.Expr.mkAppN (.const (n.constant m.former.index)
      ((familyFormals b.numUniverses).map .param)) (o.params.map (term ns id) ++ o.indices.map (term ns id)) := by
    unfold IndexedFrame.majorType apps
    rw [RecursorProof.translateApps,List.map_append]
    simp only [term,show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n]
    rfl
  change ConLeche.piResidual ((term ns id m.recursor.type).instantiateLevelParams b.recFormals us) args = _ at res
  rw [raw,maj,← layout] at res
  have comp := directMajorDomain ns o.params more ord (o.indices.map (term ns id))
    (n.constant m.former.index) _ tail b.recFormals us args (len.trans size.symm) closed res
  refine ⟨_,comp.1,?_⟩
  have le : o.params.length ≤ args.length := by rw [len,← size]; simp
  rw [← o.former.paramCount]
  change (_, (args ++ [major]).take o.params.length) = _
  rw [List.take_append_of_le_length le,comp.2]
  simp only [List.map_map,Function.comp_def]

end VLean.Core.Families
