/- The exact empty False family, with slots disjoint from the arithmetic
and order prefixes of the Nat.div witness. -/
import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Proof.TermAdmission.NatAddWitnessCases

set_option autoImplicit false
namespace VLean.TermAdmission.NatFalseFamily
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open NatAddWitnessCases (fixedConst)
open EqualityElimination (lamCheck)

def former : Expr := .const 153 []
private def motiveLevel : Level := .param 0
private def motiveType : Expr := .pi former (.sort motiveLevel)
private def motive : Expr := .fvar 0 motiveType
def recType : Expr := .pi motiveType (.pi former (.app (.bvar 1) (.bvar 0)))

def member : Member :=
  ⟨⟨153,ConLeche.falseName,.sort .zero⟩,0,[],⟨154,ConLeche.falseName.str "rec",recType⟩,false⟩

def block : Block := ⟨0,0,[member],false,true⟩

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

private theorem certificate (base : Context) (roles : Roles) : EmptyMember roles (withColumns base block roles) block member := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨.zero,rfl⟩,rfl,?_⟩
  let G := withTypes (withColumns base block roles) block roles block.entries
  have ty : G.1.constType 153 0 (.sort .zero) 0 :=
    .inr ⟨⟨member.former,.former 0,0⟩,.head _,rfl,rfl,rfl⟩
  exact checkRecursor (baseFull (.check_const _ _ 0 _ _ _ rfl ty
    (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩))

theorem unprotected (e : Entry) (he : e ∈ block.entries) :
    e.constant.name ∉ Reserved.protectedNames := by
  change e ∈ [_,_] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl <;> decide

theorem step (base : Context) (roles : Roles) (ann : Nat → Option Nat) :
    FamilyStep roles ann base block (published roles base block) :=
  .empty member (certificate base roles) (by decide) (by decide) rfl (by
    intro e mem
    change e ∈ [_,_] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩)

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.blockMatches (canonical []) block = true := by decide

private def prop : Expr := .sort .zero
private def notType : Expr := .pi prop prop
private def notValue : Expr := .lam prop (.pi (.bvar 0) former)
def notPoint : Point := ⟨155,.str .anonymous "Not",0,notType,.definition notValue⟩

theorem notStep {G : Context} {prior : List Declaration} (fresh : Fresh G 155)
    (falseType : G.1.constType 153 0 prop 0) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G notPoint (publishPoint G notPoint) := by
  have ps : Core.Check G.1 G.2 prop (.sort (.succ .zero)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have f : Core.Check G.1 G.2 former prop := fixedConst falseType rfl rfl rfl
  have fp : Core.Check G.1 G.2 (.fvar 0 prop) prop := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have result : Core.Check G.1 G.2 (.pi (.fvar 0 prop) former) prop :=
    piCheck (Γ := G) (B := former) fp f (.limax_zero_r _) rfl
  have check : Core.Check G.1 G.2 notValue notType :=
    lamCheck (Γ := G) (d := 0) (D := prop) (b := .pi (.bvar 0) former) ps result
      (by decide) ⟨rfl,rfl⟩ (by simp [agrees,prop]) (by decide)
  have form : HasSort G notType (.succ .zero) :=
    ⟨_,piCheck (Γ := G) (B := prop) ps ps (.limax_same _) rfl,.inl rfl⟩
  refine .admit fresh (fun h => ((by decide : notPoint.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ _ form ?_ (fun _ bad => nomatch bad)
  intro body h
  obtain rfl : notValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,check,.inl rfl⟩

end VLean.TermAdmission.NatFalseFamily
