import Proof.Families.FixedPointFields
import Proof.Families.ConstructorDenotation

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- Keep one opening of the former for all constructors. Their field checks
-- then use exactly the parameter variables used to construct the fixed point.
structure FormerOpening (ann : Nat → Option Nat) (Γ : Context) (b : Block) (member : Member) where
  w : Level
  blockLevel : Level
  params : List Expr
  domains : List Expr
  shifted : Expr
  terminal : Expr
  count : params.length = b.numParams
  shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted
  opened : Opens ann Γ false 0 shifted params domains terminal
  result : Reduces Γ terminal (.sort w)
  sameLevel : BlockLevel w blockLevel

def FormerOpening.Certifies {ann Γ b member} (o : FormerOpening ann Γ b member) (roles : Roles) :=
  ∀ c ∈ member.ctors, ∃ pre motive minor erased,
    PlainConstructor ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
      b member c o.params pre motive minor o.blockLevel erased

theorem PlainMember.openConstructors {roles ann Γ b m} (family : PlainMember roles ann Γ b m) :
    ∃ o : FormerOpening ann Γ b m, o.Certifies roles := by
  obtain ⟨w,l,ps,ds,mns,md,k,t,z,erasures,count,_,shift,opened,result,levels,_,_,lm,le,ctors,_⟩ := family.shape
  refine ⟨⟨w,l,ps,ds,t,z,count,shift,opened,result,levels⟩,?_⟩
  intro c hc
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hc
  have bound := (List.getElem?_eq_some_iff.mp hj).1
  have hjm : j < mns.length := by omega
  have hje : j < erasures.length := by omega
  exact ⟨_,_,_,_,ctors j _ _ _ hj (List.getElem?_eq_getElem hjm) (List.getElem?_eq_getElem hje)⟩

def FormerOpening.blockShape {ann Γ b m} (o : FormerOpening ann Γ b m) (n : Names) :=
  singleBlock b m n (preparedFormer b n m.former.type o.params o.w) (preparedLevel b n o.w)

theorem FormerOpening.ctorAt {ann Γ b m} (o : FormerOpening ann Γ b m) (n : Names)
    (j : Nat) (hj : j < m.ctors.length) :
    blkCtor (o.blockShape n) 0 j = (m.ctors[j].toConstant.translate n (familyFormals b.numUniverses),m.ctors[j].numFields) := by
  simp [blockShape,singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]

theorem FormerOpening.countCtors {ann Γ b m} (o : FormerOpening ann Γ b m) (n : Names) :
    (blkMem (o.blockShape n) 0).ctors.length = m.ctors.length := by
  simp [blockShape,singleBlock,blkMem,List.getD]

theorem FormerOpening.levelsLocal {ann Γ b m} (o : FormerOpening ann Γ b m) (n : Names)
    (closed : ∀ c ∈ m.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V) :
    (BlockData.ofRun M (o.blockShape n) [[]]).LvLocal := by
  let p := o.blockShape n
  have one : p.k = 1 := rfl
  have fLevels : (blkMem p 0).cvT.type.allLevelParamsDefined p.lps = true := formalTerm_defined ..
  have crestLevels (c j : Nat) : (blkCrest p c j).allLevelParamsDefined p.lps = true := by
    have raw : (blkCtor p c j).1.type.allLevelParamsDefined p.lps = true := by
      by_cases inside : c < p.k ∧ j < (blkMem p c).ctors.length
      · obtain rfl : c = 0 := by omega
        have h : j < m.ctors.length := (o.countCtors n) ▸ inside.2
        rw [o.ctorAt n j h]
        apply templateLevels
        change exprLpb _ ≤ (familyFormals b.numUniverses).length
        simpa [familyFormals] using (closed m.ctors[j] (List.getElem_mem ..)).2.2
      · rw [blkCtor_out inside]; rfl
    unfold blkCrest
    cases h : ConLeche.nestCanonCrest .. with
    | none => rfl
    | some t => exact nestCanonCrest_allLevelParamsDefined raw h
  have localSort (φ ψ : ConLeche.Name → Nat) (eq : ∀ a ∈ p.lps, φ a = ψ a) :
      p.resSort.eval φ = p.resSort.eval ψ := by
    change (formalLevel p.lps _).eval φ = (formalLevel p.lps _).eval ψ
    rw [formalLevel_eval,formalLevel_eval,restrictLv_congr eq]
  apply ofStored_lvLocal localSort (ofRun_u_local p [[]])
  · intro c
    cases c with
    | zero => exact fLevels
    | succ k =>
      change (blkMem p (k+1)).cvT.type.allLevelParamsDefined p.lps = true
      unfold blkMem
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show p.members.length ≤ k+1 by change 1 ≤ k+1; omega)]
      rfl
  · exact crestLevels
  · exact fun c j a ha => ConLeche.allLevelParamsDefined_getAppArgs
      (piBody_allLevelParamsDefined _ (crestLevels c j)) a ha

end VLean.Core.Families
