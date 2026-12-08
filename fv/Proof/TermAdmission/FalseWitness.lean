import Proof.TermAdmission.PublicSoundnessBridge
import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import ConLeche.Semantics.IsModelBasis

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)

private def former : Expr := .const 0 []
private def motiveLevel : Level := .param 0
private def motiveType : Expr := .pi former (.sort motiveLevel)
private def motive : Expr := .fvar 0 motiveType
private def recType : Expr := .pi motiveType (.pi former (.app (.bvar 1) (.bvar 0)))

private def member : Member :=
  ⟨⟨0,ConLeche.falseName,.sort .zero⟩,0,[],⟨1,ConLeche.falseName.str "rec",recType⟩,false⟩

private def block : Block := ⟨0,0,[member],false,true⟩
private def roles := Reserved.roles (canonical [])
private def annotations := Reserved.annotations (canonical [])

private theorem checkRecursor {Γ : Context} (decl : Core.Check Γ.1 Γ.2 former (.sort .zero)) :
    ∃ u, Core.Check Γ.1 Γ.2 recType (.sort u) := by
  have motiveSort := piCheck (Γ := Γ) (A := former) (B := .sort motiveLevel) decl
    (baseFull (.check_sort motiveLevel ⟨rfl,rfl⟩)) (.limax_zero_l _) rfl
  have hm : Core.Check Γ.1 Γ.2 motive motiveType :=
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body : Core.Check Γ.1 Γ.2 (.app motive (.fvar 1 former)) (.sort motiveLevel) :=
    appCheck (Γ := Γ) (B := .sort motiveLevel) hm
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have cod : Core.Check Γ.1 Γ.2 (.pi former (.app motive (.bvar 0))) (.sort motiveLevel) :=
    piCheck (Γ := Γ) (B := .app motive (.bvar 0)) decl body (.limax_zero_l _) rfl
  exact ⟨_, piCheck (Γ := Γ) (A := motiveType) (B := .pi former (.app (.bvar 1) (.bvar 0)))
    motiveSort cod (w := .imax (.succ motiveLevel) motiveLevel) (by familyImaxFact) rfl⟩

private theorem certificate : EmptyMember roles (withColumns empty block roles) block member := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨.zero,rfl⟩,rfl,?_⟩
  let G := withTypes (withColumns empty block roles) block roles block.entries
  have ty : G.1.constType 0 0 (.sort .zero) 0 :=
    .inr ⟨⟨member.former,.former 0,0⟩,.head _,rfl,rfl,rfl⟩
  exact checkRecursor (baseFull (.check_const _ _ 0 _ _ _ rfl ty
    (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩))

private theorem unprotected (e : Entry) (he : e ∈ block.entries) :
    e.constant.name ∉ Reserved.protectedNames := by
  change e ∈ [_,_] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl <;> decide

private theorem step : FamilyStep roles annotations empty block (published roles empty block) :=
  .empty member certificate (by decide) (by decide) rfl (by
    intro e mem
    change e ∈ [_,_] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩)

private def run : Admitted (published roles empty block) :=
  ⟨[.family block], .family .empty (fun _ _ _ _ _ bad => bad.elim)
    (by simp [NewNames]) (fun e he hp => (unprotected e he hp).elim) step⟩

/-! An ordinary theorem and an ordinary definition admitted after the empty family. The theorem
`False → False` is proved by the identity and uses the canonical False at slot 0; the definition
is `Prop : Sort 1`. -/

private def falseHead : Expr := .const 0 []
private def idType : Expr := .pi falseHead falseHead
private def idProof : Expr := .lam falseHead (.bvar 0)
private def idPoint : Point := ⟨2,.str .anonymous "falseId",0,idType,.theoremDecl idProof⟩
private def propPoint : Point := ⟨3,.str .anonymous "propType",0,.sort (.succ .zero),.definition (.sort .zero)⟩

private abbrev c1 : Context := published roles empty block
private abbrev c2 : Context := publishPoint c1 idPoint
private abbrev c3 : Context := publishPoint c2 propPoint
private abbrev h3 : List Declaration := [.point propPoint,.point idPoint,.family block]

private theorem falseHit : c1.1.constType 0 0 (.sort .zero) 0 :=
  .inr ⟨⟨member.former,.former 0,0⟩,.head _,rfl,rfl,rfl⟩

private theorem falseChecked : Core.Check c1.1 c1.2 falseHead (.sort .zero) :=
  baseFull (.check_const _ _ 0 _ _ _ rfl falseHit (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

private theorem idChecked : Core.Check c1.1 c1.2 idType (.sort .zero) :=
  piCheck (Γ := c1) (A := falseHead) (B := falseHead) falseChecked falseChecked (.limax_zero_r _) rfl

private theorem lamChecked : Core.Check c1.1 c1.2 idProof idType :=
  baseFull (.check_lam _ _ _ _ _ _ 0 .zero (by decide) (plugCorrect _ rfl _ 0 (by decide))
    falseChecked (.inl rfl) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide)) (by decide) ⟨rfl,rfl⟩)

private theorem freshId : Fresh c1 2 := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl <;> exact absurd eq (by decide)

private theorem freshProp : Fresh c2 3 := by
  rintro n t q ((old | ⟨e,he,eq,_,_⟩) | ⟨eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl <;> exact absurd eq (by decide)
  · exact absurd eq (by decide)

private theorem idStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks [.family block]) (canonical [.family block]) p = true)
    c1 idPoint c2 :=
  .admit freshId (fun h => absurd h (by decide)) ⟨rfl,rfl,by decide⟩ .zero ⟨_,idChecked,.inl rfl⟩
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      exact ⟨⟨rfl,rfl,by decide⟩,_,lamChecked,.inl rfl⟩)
    (fun _ _ => rfl)

private theorem propStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks [.point idPoint,.family block])
        (canonical [.point idPoint,.family block]) p = true)
    c2 propPoint c3 :=
  .admit freshProp (fun h => absurd h (by decide)) ⟨rfl,rfl,by decide⟩ (.succ (.succ .zero))
    ⟨_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      exact ⟨⟨rfl,rfl,by decide⟩,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩)
    (fun _ bad => by cases bad)

private def run3 : Admitted c3 :=
  ⟨h3,.point (.point run.reaches (by unfold NewNames; decide) idStep)
    (by unfold NewNames; decide) propStep⟩

private theorem covered3 : ∀ d ∈ run3.declarations, Covered d := by
  intro d mem
  change d ∈ [Declaration.point propPoint,.point idPoint,.family block] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact Or.inl unprotected

private theorem standard3 : StandardAxiomsOnly run3.declarations := by
  intro later p prior hs isAxiom
  have mem : Declaration.point p ∈ run3.declarations := hs ▸ List.mem_append_right _ (.head _)
  change Declaration.point p ∈ [Declaration.point propPoint,.point idPoint,.family block] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with h | h | h
  · obtain rfl := Declaration.point.inj h; cases isAxiom
  · obtain rfl := Declaration.point.inj h; cases isAxiom
  · cases h

private theorem falseDeclared3 :
    ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf (translate run3.declarations)) := by
  let u := ConLeche.Name.num .anonymous 0
  let recursor : ConLeche.ConstantInfo := .recInfo
    ⟨ConLeche.falseName.str "rec",[u],ConLeche.falseRecType (.param u)⟩ 1 1 false []
  exact ⟨u,recursor,by decide,rfl⟩

/-- After the empty family reaches canonical False, an ordinary theorem `False → False` proved by
the identity and the definition `Prop : Sort 1` are admitted. Their records are in the public
constants and the whole history has a model. -/
theorem falseDeclarationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Block) (m : Member) (thm dfn : Point),
      h.declarations = [.point dfn,.point thm,.family b] ∧ b.members = [m] ∧
      m.former.name = ConLeche.falseName ∧ m.former.type = .sort .zero ∧ m.ctors = [] ∧
      thm.value = .theoremDecl (.lam (.const m.former.index []) (.bvar 0)) ∧
      thm.type = .pi (.const m.former.index []) (.const m.former.index []) ∧
      dfn.value = .definition (.sort .zero) ∧ dfn.type = .sort (.succ .zero) ∧
      (∀ d ∈ h.declarations, Covered d) ∧ StandardAxiomsOnly h.declarations ∧
      let C (c : ConLeche.ConstantInfo) := c ∈ ConLeche.constantsOf (translate h.declarations)
      ConLeche.DeclaresFalse C ∧
      (∃ cv : ConLeche.ConstantVal, C (.thmInfo cv) ∧ cv.name = thm.name ∧
        cv.type = .forallE (.const ConLeche.falseName []) (.const ConLeche.falseName [])) ∧
      (∃ (cv : ConLeche.ConstantVal) (v : ConLeche.Expr) (hint : ConLeche.ReducibilityHint),
        C (.defnInfo cv v hint) ∧ cv.name = dfn.name ∧ cv.type = .sort (.succ .zero) ∧ v = .sort .zero) ∧
      (∃ model, ConLeche.IsModel V model C) := by
  refine ⟨_,run3,block,member,idPoint,propPoint,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,covered3,standard3,
    falseDeclared3,?_,?_,coveredSoundnessStandard V _ run3 covered3 standard3⟩
  · exact ⟨⟨idPoint.name,[],.forallE (.const ConLeche.falseName []) (.const ConLeche.falseName [])⟩,
      List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩,rfl,rfl⟩
  · exact ⟨⟨propPoint.name,[],.sort (.succ .zero)⟩,.sort .zero,.abbrev,
      List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩,rfl,rfl,rfl⟩

theorem coveredNoFalseType (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations)
    (hasFalse : ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf (translate h.declarations)))
    {c : ConLeche.ConstantInfo} (declared : c ∈ ConLeche.constantsOf (translate h.declarations)) :
    c.type ≠ .const ConLeche.falseName [] := by
  intro eq
  obtain ⟨_,valid⟩ := coveredSoundnessStandard V Γ h coverage standard
  apply valid.no_false_record hasFalse (t := c.name) (ps := c.toConstantVal.levelParams)
  refine ⟨c,declared,?_⟩
  rw [← eq]
  cases c <;> rfl

end VLean.TermAdmission
