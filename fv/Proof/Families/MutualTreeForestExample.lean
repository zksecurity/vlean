import Proof.Families.MutualTreeForestSyntax
import Spec.Rules.Families.Mutual

/-!
The Tree/Forest block of `MutualTreeForestSyntax` admitted by the mutual
family relation. The certificate holds over any preceding context; its only
inputs are that neither new former is a one-argument wrapper annotation.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Example.TreeForest
open CoreSoundness

/-! ## Layout -/

def nodeLayout : MutualConstructorLayout where
  shifted := nodeAtType u
  fields := [nodeHead,forestField]
  paramDomains := [T]
  domains := [A,FA]
  resultIndices := []
  sorts := [l,l]
  erasable := false
  hyps := [nodeIh]
  calls := [forestCall forestField]
  walked := [A,FA]
  recursiveFields := [forestField]
  recursive := true
  minorDepth := 3
  minorType := nodeType

def nilLayout : MutualConstructorLayout where
  shifted := nilAtType u
  fields := []
  paramDomains := [T]
  domains := []
  resultIndices := []
  sorts := []
  erasable := true
  hyps := []
  calls := []
  walked := []
  recursiveFields := []
  recursive := false
  minorDepth := 4
  minorType := nilType

def consLayout : MutualConstructorLayout where
  shifted := consAtType u
  fields := [consTree,forestField]
  paramDomains := [T]
  domains := [TA,FA]
  resultIndices := []
  sorts := [l,l]
  erasable := false
  hyps := [consIhT,consIhF]
  calls := [treeCall consTree,forestCall forestField]
  walked := [TA,FA]
  recursiveFields := [consTree,forestField]
  recursive := true
  minorDepth := 5
  minorType := consType

def treeLayout : MutualMemberLayout where
  shifted := formerAt u
  indices := []
  paramDomains := [T]
  indexDomains := []
  terminal := .sort l
  result := l
  motiveDepth := 1
  motiveType := motTType
  majorDepth := 6
  ctors := [nodeLayout]

def forestLayout : MutualMemberLayout where
  shifted := formerAt u
  indices := []
  paramDomains := [T]
  indexDomains := []
  terminal := .sort l
  result := l
  motiveDepth := 2
  motiveType := motFType
  majorDepth := 6
  ctors := [nilLayout,consLayout]

def layout : MutualLayout := ⟨[A],l,[treeLayout,forestLayout]⟩

theorem layoutMotives : layout.motives = motives := rfl
theorem layoutMinors : layout.minors = minors := rfl
theorem layoutPrefix : layout.prefixVars = prefixVars := rfl
theorem layoutHeads : blockHeads block = heads := rfl
theorem treeRecHead : recursorHead block treeMember = RT := rfl
theorem forestRecHead : recursorHead block forestMember = RF := rfl

variable {Γ : Context} {roles : Roles} {ann : Nat → Option Nat}

/-! ## Field folds -/

private theorem forestFieldView :
    MutualFieldView ann (ΓF Γ roles) block [A] 8 FA FA [] [] FA :=
  ⟨forestOccurs,forestUniform,.locals_after_nil _,forestView,.inl rfl,by simp⟩

private theorem treeFieldView :
    MutualFieldView ann (ΓF Γ roles) block [A] 8 TA TA [] [] TA :=
  ⟨treeOccurs,treeUniform,.locals_after_nil _,treeView,.inl rfl,by simp⟩

/-- `node`: a plain `α` field, then a recursive field targeting member 1. -/
theorem nodeFold :
    MutualFields ann (ΓF Γ roles) block [A] prefixVars motives 8
      [nodeHead,forestField] [A,FA] [nodeIh] [forestCall forestField] [A,FA] [forestField] true :=
  .recursive [nodeHead] [A] [] [] [A] [] [] [] [] forestField FA FA FA (.app mF forestField)
    (forestCall forestField) 8 false 1 forestMember mF
    (.plain [] [] [] [] [] [] nodeHead A false .nil (leafAbsent rfl))
    forestFieldView rfl rfl rfl forestIndApp forestHypShape forestCallShape

theorem nilFold :
    MutualFields ann (ΓF Γ roles) block [A] prefixVars motives 6 [] [] [] [] [] [] false := .nil

/-- `cons`: a recursive field targeting member 0, then one targeting member 1. -/
theorem consFold :
    MutualFields ann (ΓF Γ roles) block [A] prefixVars motives 8
      [consTree,forestField] [TA,FA] [consIhT,consIhF] [treeCall consTree,forestCall forestField]
      [TA,FA] [consTree,forestField] true :=
  .recursive [consTree] [TA] [consIhT] [treeCall consTree] [TA] [consTree] [] [] [] forestField FA FA FA
    (.app mF forestField) (forestCall forestField) 9 true 1 forestMember mF
    (.recursive [] [] [] [] [] [] [] [] [] consTree TA TA TA (.app mT consTree) (treeCall consTree) 8 false
      0 treeMember mT .nil treeFieldView rfl rfl rfl treeIndApp treeHypShape treeCallShape)
    forestFieldView rfl rfl rfl forestIndApp forestHypShape forestCallShape

/-! ## Constructors -/

private theorem paramAbsent : ∀ a ∈ [T], Occurs a (blockHeads block) false := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact leafAbsent rfl

theorem nodeCheck (forestKept : ann 1 ≠ some 1) :
    MutualConstructor ann (ΓF Γ roles) (ΓR Γ roles) block layout treeMember mT nodeCtor nodeLayout :=
  ⟨⟨_,formedNode⟩,
   ⟨shiftNode,openNode forestKept,rfl,rfl,rfl,nodeOrder,nodeFieldOrder,paramAbsent,by simp [nodeLayout]⟩,
   nodeSorts,nodeFold,nodeSeparation,
   ⟨rfl,nodeHypOrder,nodeMinorShape,nodeBodyShape⟩,nodeEquation⟩

theorem nilCheck :
    MutualConstructor ann (ΓF Γ roles) (ΓR Γ roles) block layout forestMember mF nilCtor nilLayout :=
  ⟨⟨_,formedNil⟩,
   ⟨shiftNil,openNil,rfl,rfl,rfl,localsAfter (by decide),.locals_after_nil _,paramAbsent,by simp [nilLayout]⟩,
   nilSorts,nilFold,⟨by simp [nilLayout],by simp [nilLayout]⟩,
   ⟨rfl,.locals_after_nil _,nilMinorShape,nilBodyShape⟩,nilEquation⟩

theorem consCheck (treeKept : ann 0 ≠ some 1) (forestKept : ann 1 ≠ some 1) :
    MutualConstructor ann (ΓF Γ roles) (ΓR Γ roles) block layout forestMember mF consCtor consLayout :=
  ⟨⟨_,formedCons⟩,
   ⟨shiftCons,openCons treeKept forestKept,rfl,rfl,rfl,consOrder,consFieldOrder,paramAbsent,by simp [consLayout]⟩,
   consSorts,consFold,consSeparation,
   ⟨rfl,consHypOrder,consMinorShape,consBodyShape⟩,consEquation⟩

/-! ## Members -/

theorem treeFormerOpening :
    MutualFormerOpening ann (ΓF Γ roles) block 0 treeMember [A] l treeLayout :=
  ⟨rfl,rfl,rfl,shiftFormer,openTreeFormer,fun h => (h rfl).elim,by simp [treeLayout],.inl rfl,blockLevelSame⟩

theorem forestFormerOpening :
    MutualFormerOpening ann (ΓF Γ roles) block 1 forestMember [A] l forestLayout :=
  ⟨rfl,rfl,rfl,shiftFormer,openForestFormer,fun _ => paramAbsent,by simp [forestLayout],.inl rfl,blockLevelSame⟩

theorem treeCheck (forestKept : ann 1 ≠ some 1) :
    MutualMemberCheck ann (ΓF Γ roles) (ΓR Γ roles) block layout 0 treeMember treeLayout := by
  refine ⟨treeFormerOpening,rfl,?_,⟨prefixOrder,treeMotiveShape,treeRecShape,sortTreeRec⟩,rfl⟩
  intro j c cl hc hcl
  match j, hc, hcl with
  | 0, hc, hcl =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hcl
    exact nodeCheck forestKept

theorem forestCheck (treeKept : ann 0 ≠ some 1) (forestKept : ann 1 ≠ some 1) :
    MutualMemberCheck ann (ΓF Γ roles) (ΓR Γ roles) block layout 1 forestMember forestLayout := by
  refine ⟨forestFormerOpening,rfl,?_,⟨forestPrefixOrder,forestMotiveShape,forestRecShape,sortForestRec⟩,rfl⟩
  intro j c cl hc hcl
  match j, hc, hcl with
  | 0, hc, hcl =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hcl
    exact nilCheck
  | 1, hc, hcl =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hcl
    exact consCheck treeKept forestKept

/-! ## The block -/

/-- The Tree/Forest block satisfies the mutual family relation over any
preceding context, given that neither former is a one-argument wrapper. -/
theorem certificate (treeKept : ann 0 ≠ some 1) (forestKept : ann 1 ≠ some 1) :
    MutualFamily roles ann Γ block layout := by
  refine ⟨by decide,?_,?_,rfl,?_,rfl,rfl⟩
  · intro m hm
    change m ∈ [treeMember,forestMember] at hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl <;> exact ⟨_,formedFormer Γ⟩
  · intro m hm
    change m ∈ [treeMember,forestMember] at hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl <;> exact formerIndependent
  · intro i m ml hm hml
    match i, hm, hml with
    | 0, hm, hml =>
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj hml
      exact treeCheck forestKept
    | 1, hm, hml =>
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj hml
      exact forestCheck treeKept forestKept

end VLean.Core.Families.Example.TreeForest
