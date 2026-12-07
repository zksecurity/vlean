import Proof.Families.SharedPublicIotaParts
import Proof.Families.PublicIndexScope

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

/-- Two readings of a family rule agree on its indices, universe arguments
and parameters. The domains can differ when a field annotation is stripped. -/
theorem sharedParts_readAt {ann Γ} {b : Block} {m : Member} {c : Constructor} (n : Names)
    {params pre more fields ds resultIndices : List Expr} {shifted : Expr} {q : Nat}
    (shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted)
    (telescope : Opens ann Γ true params.length shifted (params ++ fields) ds
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices)))
    (fieldCount : fields.length = c.numFields)
    (order : OrderedBinders (pre ++ fields)) (preLength : pre.length = b.recPrefix)
    (paramPrefix : params = pre.take b.numParams) (qLower : b.numParams ≤ q) (qUpper : q < b.recPrefix)
    (closed : Closed b.numUniverses c.type)
    {bs raw : List ConLeche.Expr}
    (stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams + c.numFields) =
      some (bs,ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields b.numParams ++ raw)))
    (rawCount : raw.length = m.numIndices) :
    let p' := sharedParts (declarationNames n b.recFormals) b b.recPrefix q
      (((pre ++ more).map localDepth).take q) fields resultIndices
    ∃ p, ConLeche.iotaPartsAt (c.toConstant.translate n (familyFormals b.numUniverses)) b.numParams
        (b.recPrefix + m.numIndices) b.recPrefix (blockRule b n c) = some p ∧
      p'.idx = p.idx ∧ p'.us = p.us ∧ p'.params = p.params := by
  intro p'
  have paramsLe : b.numParams ≤ b.recPrefix := by omega
  have read := iotaPartsAt_eq (m := m) n c paramsLe stored rawCount
  refine ⟨_,read,?_,rfl,rfl⟩
  have same := SharedPublicIndices.closed_eq (m := m) n shift telescope fieldCount
    order preLength paramPrefix qLower qUpper closed stored
  change _ = _ at same
  have takeMore : (((pre ++ more).map localDepth).take q) = ((pre.map localDepth).take q) := by
    rw [List.map_append,List.take_append_of_le_length (by simp [preLength]; omega)]
  change (sharedParts _ _ _ _ (((pre ++ more).map localDepth).take q) _ _).idx = _
  rw [takeMore]
  exact same

end VLean.Core.Families
