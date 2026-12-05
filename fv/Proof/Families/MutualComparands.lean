import Proof.Families.MutualShape
import Proof.Families.MajorDomain

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

/-- At member `t`'s recursor major position, the leading arguments and the
level instance come from the stored major domain, member `t`'s own former
at the common parameters. The trailing index arguments do not enter the
parameter comparison. -/
theorem MutualFamily.comparands {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (t : Fin b.members.length) (n : Names) (c : Constructor) {us : List ConLeche.Level}
    {args : List ConLeche.Expr} (major : ConLeche.Expr)
    (len : args.length = b.recPrefix+b.members[t].numIndices)
    (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    {dom body : ConLeche.Expr}
    (res : ConLeche.piResidual (((b.members[t].recursor.translate n b.recFormals).type).instantiateLevelParams
      b.recFormals us) args = some (.forallE dom body)) :
    ∃ vs, dom.getAppFn = .const (n.constant b.members[t].former.index) vs ∧
      ConLeche.recFireComparands (blockRule b n c) b.numParams b.recFormals us (familyFormals b.numUniverses)
        (args ++ [major]) b.recPrefix = (vs,dom.getAppArgs.take b.numParams) := by
  let ns := declarationNames n b.recFormals
  let ml := family.memberLayout t
  let majorType := apps (recursiveFamily b b.members[t]) (L.params ++ ml.indices)
  let majorVar := Expr.fvar ml.majorDepth majorType
  have checked := (family.memberAt t).recursor
  let front := L.prefixVars ++ ml.indices
  let more := (L.motives ++ L.minors) ++ ml.indices
  have layout : L.params ++ more = front := by
    simp only [more,front,L.prefixVars_eq,List.append_assoc]
  have ord : OrderedBinders (L.params ++ more) := layout ▸ (orderedOfLocals checked.localOrder).left
  have size : (L.params ++ more).length = b.recPrefix+b.members[t].numIndices := by
    rw [layout,List.length_append,family.prefixLength,(family.memberAt t).former.indexCount]
  have raw := closePiEq (fun _ _ _ _ _ => id) checked.typeShape ns id Function.injective_id
  let tail := (term ns id (.app (apps ml.motive ml.indices) majorVar)).abstract1 ml.majorDepth 0
  change _ = closePiAt ns id (front ++ [majorVar]) _ at raw
  rw [closePiAt,List.foldr_append] at raw
  change _ = closePiAt ns id front (.forallE (term ns id majorType) tail) at raw
  have maj : term ns id majorType = ConLeche.Expr.mkAppN (.const (n.constant b.members[t].former.index)
      ((familyFormals b.numUniverses).map .param)) (L.params.map (term ns id) ++ ml.indices.map (term ns id)) := by
    unfold majorType apps recursiveFamily
    rw [RecursorProof.translateApps,List.map_append]
    simp only [term,show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n]
    rfl
  change ConLeche.piResidual ((term ns id b.members[t].recursor.type).instantiateLevelParams b.recFormals us) args = _ at res
  rw [raw,maj,← layout] at res
  have comp := directMajorDomain ns L.params more ord (ml.indices.map (term ns id))
    (n.constant b.members[t].former.index) _ tail b.recFormals us args (len.trans size.symm) closed res
  refine ⟨_,comp.1,?_⟩
  have le : L.params.length ≤ args.length := by rw [len,← size]; simp
  rw [← family.paramsCount]
  change (_, (args ++ [major]).take L.params.length) = _
  rw [List.take_append_of_le_length le,comp.2]
  simp only [List.map_map,Function.comp_def]

end VLean.Core.Families
