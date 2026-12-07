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

private theorem runCovered : ∀ d ∈ run.declarations, Covered d := by
  intro d mem
  obtain rfl : d = .family block := List.mem_singleton.mp mem
  exact Or.inl unprotected

private theorem standard : StandardAxiomsOnly run.declarations := by
  intro later p prior hs _
  have mem : Declaration.point p ∈ run.declarations :=
    hs ▸ List.mem_append_right _ (.head _)
  cases List.mem_singleton.mp mem

private theorem falseDeclared :
    ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf (translate run.declarations)) := by
  let u := ConLeche.Name.num .anonymous 0
  let recursor : ConLeche.ConstantInfo := .recInfo
    ⟨ConLeche.falseName.str "rec",[u],ConLeche.falseRecType (.param u)⟩ 1 1 false []
  exact ⟨u,recursor,by decide,rfl⟩

theorem falseDeclarationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Block) (m : Member),
      h.declarations = [.family b] ∧ b.members = [m] ∧
      m.former.name = ConLeche.falseName ∧ m.former.type = .sort .zero ∧ m.ctors = [] ∧
      (∀ d ∈ h.declarations, Covered d) ∧ StandardAxiomsOnly h.declarations ∧
      ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf (translate h.declarations)) ∧
      (∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) :=
  ⟨_,run,block,member,rfl,rfl,rfl,rfl,rfl,runCovered,standard,falseDeclared,
    soundnessStandard V _ run runCovered standard⟩

theorem noFalseType (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations)
    (hasFalse : ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf (translate h.declarations)))
    {c : ConLeche.ConstantInfo} (declared : c ∈ ConLeche.constantsOf (translate h.declarations)) :
    c.type ≠ .const ConLeche.falseName [] := by
  intro eq
  obtain ⟨_,valid⟩ := soundnessStandard V Γ h coverage standard
  apply valid.no_false_record hasFalse (t := c.name) (ps := c.toConstantVal.levelParams)
  refine ⟨c,declared,?_⟩
  rw [← eq]
  cases c <;> rfl

end VLean.TermAdmission
