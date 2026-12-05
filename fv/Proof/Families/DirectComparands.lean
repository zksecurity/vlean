import Proof.Families.DirectShapeProof
import ConLeche.Model.Rules.IotaSound

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem

theorem DirectRecursorShape.comparands {b : Block} {m : Member} {Γ : Context} {minors : List Expr}
    (shape : DirectRecursorShape Γ b m minors) (single : b.members = [m]) (np : b.numParams = 0)
    (n : Names) (c : Constructor)
    {us : List ConLeche.Level} {args : List ConLeche.Expr} (major : ConLeche.Expr)
    (len : args.length = b.recPrefix) (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    {dom body : ConLeche.Expr}
    (res : ConLeche.piResidual (((m.recursor.translate n b.recFormals).type).instantiateLevelParams
      b.recFormals us) args = some (.forallE dom body)) :
    ∃ vs, dom.getAppFn = .const (n.constant m.former.index) vs ∧
      ConLeche.recFireComparands (blockRule b n c) b.numParams b.recFormals us (familyFormals b.numUniverses)
        (args ++ [major]) b.recPrefix = (vs,dom.getAppArgs.take b.numParams) := by
  obtain ⟨ds,strip⟩ := shape.spine single np n
  let cv := m.recursor.translate n b.recFormals
  let ty := cv.type.instantiateLevelParams b.recFormals us
  let vals := ((familyFormals b.numUniverses).map ConLeche.Level.param).map (fun q => q.subst b.recFormals us)
  have read : ty.stripPis args.length = some (ds.map (·.instantiateLevelParams b.recFormals us),
      .forallE (.const (n.constant m.former.index) vals) (.app (.bvar b.recPrefix) (.bvar 0))) := by
    unfold ty
    rw [len,ConLeche.Expr.stripPis_instantiateLevelParams,strip]
    rfl
  have split := Rules.piResidual_eq args closed (by rw [read]; rfl) res
  rw [← stripPis_snd_eq_piBody _ read] at split
  simp only [ConLeche.Expr.instantiateList] at split
  have domEq : dom = .const (n.constant m.former.index) vals := (ConLeche.Expr.forallE.inj split).1
  refine ⟨vals,by rw [domEq]; rfl,?_⟩
  rw [np]
  change ((familyFormals b.numUniverses).map _,[]) = (vals,[])
  simp [vals,List.map_map,Function.comp_def]

theorem DirectMember.comparands {b : Block} {m : Member} {roles : Roles} {Γ : Context}
    {ann : Nat → Option Nat}
    (family : DirectMember roles ann Γ b m) (n : Names) (c : Constructor)
    {us : List ConLeche.Level} {args : List ConLeche.Expr} (major : ConLeche.Expr)
    (len : args.length = b.recPrefix) (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    {dom body : ConLeche.Expr}
    (res : ConLeche.piResidual (((m.recursor.translate n b.recFormals).type).instantiateLevelParams
      b.recFormals us) args = some (.forallE dom body)) :
    ∃ vs, dom.getAppFn = .const (n.constant m.former.index) vs ∧
      ConLeche.recFireComparands (blockRule b n c) b.numParams b.recFormals us (familyFormals b.numUniverses)
        (args ++ [major]) b.recPrefix = (vs,dom.getAppArgs.take b.numParams) := by
  obtain ⟨_,_,_,_,shape,_⟩ := family.shape
  exact shape.comparands family.single family.noParams n c major len closed res

end VLean.Core.Families
