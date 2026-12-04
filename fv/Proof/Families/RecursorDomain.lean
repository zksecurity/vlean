import Proof.Families.Constructor
import Proof.Families.MajorDomain

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.AdmissionSoundness

-- The closed recursor domain determines the universe and parameter comparisons
-- used when its equation fires on a constructor.
theorem PlainMember.comparands {b : Block} {m : Member} {roles : Roles} {Γ : Context}
    {annotations : Nat → Option Nat}
    (family : PlainMember roles annotations Γ b m) (n : Names) (c : Constructor)
    {us : List ConLeche.Level} {args : List ConLeche.Expr} (major : ConLeche.Expr)
    (len : args.length = b.recPrefix) (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    {dom body : ConLeche.Expr}
    (res : ConLeche.piResidual (((m.recursor.translate n b.recFormals).type).instantiateLevelParams
      b.recFormals us) args = some (.forallE dom body)) :
    ∃ vs, dom.getAppFn = .const (n.constant m.former.index) vs ∧
      ConLeche.recFireComparands (blockRule b n c) b.numParams b.recFormals us (familyFormals b.numUniverses)
        (args ++ [major]) b.recPrefix = (vs,dom.getAppArgs.take b.numParams) := by
  let ns := declarationNames n b.recFormals
  obtain ⟨w,params,pd,minors,md,k,shifted,z,erase,np,order,_,_,_,_,_,nm,_,_,cl,_⟩ := family.shape
  let u := universes b.numUniverses b.large.toNat
  let majTy := apps (.const m.former.index u) params
  let mot := Expr.fvar md (.pi majTy (.sort (if b.large then .param 0 else .zero)))
  let more := mot :: minors
  let pre := params ++ more
  have ord : OrderedBinders pre := (orderedOfLocals order).left
  have size : pre.length = b.recPrefix := by
    simp [pre,more,Block.recPrefix,Block.constructors,family.single,np,nm,List.zipIdx]
    omega
  have raw := closePiEq (fun _ _ _ _ _ => id) cl ns id Function.injective_id
  let tail := (term ns id (.app mot (.fvar k majTy))).abstract1 k 0
  change _ = closePiAt ns id (pre ++ [.fvar k majTy]) _ at raw
  rw [closePiAt,List.foldr_append] at raw
  change _ = closePiAt ns id pre (.forallE (term ns id majTy) tail) at raw
  have maj : term ns id majTy = ConLeche.Expr.mkAppN (.const (n.constant m.former.index)
      ((familyFormals b.numUniverses).map .param)) (params.map (term ns id) ++ []) := by
    dsimp only [majTy,apps]
    rw [List.append_nil,RecursorProof.translateApps]
    simp only [term]
    rw [show (u.map (level ns)) = _ from selectedFormals b n]
    rfl
  change ConLeche.piResidual ((term ns id m.recursor.type).instantiateLevelParams b.recFormals us) args = _ at res
  rw [raw,maj] at res
  have comp := directMajorDomain ns params more ord [] (n.constant m.former.index) _
    tail b.recFormals us args (len.trans size.symm) closed res
  refine ⟨_,comp.1,?_⟩
  have le : params.length ≤ args.length := by rw [len,← size]; simp [pre]
  rw [← np]
  change (_, (args ++ [major]).take params.length) = _
  rw [List.take_append_of_le_length le,comp.2]
  simp only [List.map_map,Function.comp_def]

end VLean.Core.Families
