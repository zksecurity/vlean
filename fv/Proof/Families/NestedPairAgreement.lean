import Spec.Rules.Families.NestedAgreement
import Proof.Families.NestedK53

set_option autoImplicit false
namespace VLean.Families.NestedClassAgreement
open VLean.Core.Families VLean.Core.Families.Nested
open ConLeche

/-- Two walked constructor readings are determined by their paired copies
if both can read back any valid restored signature for that copy. The
reader can reindex free variables to the particular class's common field
variables. This lemma is independent of the way the checker selects rows. -/
theorem pairedCopyAgreement {α : Type _} {c : Compiler} {p : PublicBlock} {shadow : Block}
    {layout : MutualLayout} {aux : List Auxiliary} (agree : AllCopiedFieldsAgree c p shadow layout aux)
    {i j k : Nat} {a b : Auxiliary} {ma mb : MutualMemberLayout} {ca cb : MutualConstructorLayout}
    (lt : i < j) (atA : aux[i]? = some a) (atB : aux[j]? = some b)
    (same : a.source.former.index = b.source.former.index) (valid : k < a.source.ctors.length)
    (mA : layout.members[p.original.members.length+i]? = some ma)
    (mB : layout.members[p.original.members.length+j]? = some mb)
    (cA : ma.ctors[k]? = some ca) (cB : mb.ctors[k]? = some cb)
    (encode : List RestoredFieldShape → α) {sigA sigB : α}
    (readA : ∀ shapes, ReadsRestoredFields c p shadow aux layout ca shapes → sigA = encode shapes)
    (readB : ∀ shapes, ReadsRestoredFields c p shadow aux layout cb shapes → sigB = encode shapes) :
    sigA = sigB := by
  obtain ⟨ma',mb',ca',cb',shapes,maHit,mbHit,caHit,cbHit,_,_,_,_,_,read₁,read₂⟩ :=
    agree i j k a b lt atA atB same valid
  obtain rfl : ma' = ma := Option.some.inj (maHit.symm.trans mA)
  obtain rfl : mb' = mb := Option.some.inj (mbHit.symm.trans mB)
  obtain rfl : ca' = ca := Option.some.inj (caHit.symm.trans cA)
  obtain rfl : cb' = cb := Option.some.inj (cbHit.symm.trans cB)
  exact (readA shapes read₁).trans (readB shapes read₂).symm

/-- For a chosen recursive field, the literal K.53′ comparison separates
from the positive match of its terminal parameters. This allows proving
the field agreement from a restored-signature argument without requiring
the recursive field's complete leaf application to compare syntactically. -/
theorem nodeAgreement_of_literalRead {env : Env} {p : BlockShape} {formers : List ConLeche.Expr}
    {target : TargetMajor} {tele fvs : List ConLeche.Expr} {datum : ConLeche.Expr} {index : Nat}
    {rows : List NestCtorNf} {ind : Name} {us : List ConLeche.Level}
    (datumHead : datum.getAppFn = .const ind us)
    (read : ∀ row ∈ rows, ∃ field tele' leaf us',
      ((targetPiDomsWith fvs row.ty).getD [])[index]? = some field ∧
      field.stripPis tele.length = some (tele',leaf) ∧ leaf.getAppFn = .const ind us' ∧
      shapeOf target.nPc tele' ind leaf = shapeOf target.nPc tele ind datum)
    (callee : ∀ row ∈ rows, ∀ field tele' leaf us',
      ((targetPiDomsWith fvs row.ty).getD [])[index]? = some field →
      field.stripPis tele.length = some (tele',leaf) → leaf.getAppFn = .const ind us' →
      (Expr.mkAppN (.const ind us') (leaf.getAppArgs.take target.nPc)).nestOcc p.memberNames 0 0 = true ∧
      targetClassMatch (m := CheckM) (pureOps .verified) env p formers
        target.pfvs target.lvls target.ds us' (leaf.getAppArgs.take target.nPc) = .ok true) :
    NodeAgreement env p formers target tele fvs datum index rows := by
  intro row mem
  obtain ⟨field,doms,leaf,ls,atField,split,head,shape⟩ := read row mem
  obtain ⟨occ,matchKey⟩ := callee row mem field doms leaf ls atField split head
  exact ⟨field,doms,leaf,ind,ls,us,atField,split,head,datumHead,shape,occ,matchKey⟩

end VLean.Families.NestedClassAgreement
