import Proof.TermAdmission.HEqReplayShape
import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Proof.TermAdmission.NatAddWitnessPrefix

set_option autoImplicit false
namespace VLean.TermAdmission.NatWitnessHEq
open Core Core.Admission Core.Families
open ReservedHEqShape
open Core.Recursive (baseFull)
open NatAddWitness.PUnitBlock (piAt)
open Core.Families.Example

private def sortU0 : Expr := .sort (.param 0)
private def prop : Expr := .sort .zero

private theorem sortChecked {Γ : Context} (u : Level) :
    Core.Check Γ.1 Γ.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

private theorem formerFormed {Γ : Context} : ∃ w, HasSort Γ formerTypeAt w := by
  let A := Expr.fvar 0 sortU0
  have aSort : Core.Check Γ.1 Γ.2 A sortU0 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have propSort : Core.Check Γ.1 Γ.2 prop (.sort (.succ .zero)) := sortChecked .zero
  let one : Level := .succ .zero
  let wy : Level := .max (.param 0) one
  have yForm : Core.Check Γ.1 Γ.2 (.pi (Expr.fvar 0 sortU0) prop) (.sort wy) := by
    · exact piCheck (Γ := Γ) (A := Expr.fvar 0 sortU0) (B := prop)
        (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) propSort (by familyImaxFact) rfl
  have wyPos : positive wy = true := by simp [wy,one,positive]
  let wb : Level := .max (.succ (.param 0)) wy
  have maxBeta : LMaxS (.succ (.param 0)) wy (.max (.succ (.param 0)) wy) := by
    dsimp [wy,one]
    familyMaxFact
  have betaForm : Core.Check Γ.1 Γ.2
      (.pi sortU0 (.pi (.bvar 0) prop)) (.sort wb) := by
    exact piCheck (Γ := Γ) (A := sortU0) (B := .pi (.bvar 0) prop)
      (sortChecked (.param 0)) yForm (.limax_pos _ _ _ wyPos maxBeta) rfl
  have wbPos : positive wb = true := by simp [wb,positive,wy,one]
  let wa1 : Level := .max (.param 0) wb
  have maxA1 : LMaxS (.param 0) wb (.max (.param 0) wb) := by
    dsimp [wb,wy,one]
    familyMaxFact
  have innerForm : Core.Check Γ.1 Γ.2
      (.pi A (.pi sortU0 (.pi (.bvar 0) prop))) (.sort wa1) := by
    exact piCheck (Γ := Γ) (A := A) (B := .pi sortU0 (.pi (.bvar 0) prop))
      aSort betaForm (.limax_pos _ _ _ wbPos maxA1) rfl
  have wa1Pos : positive wa1 = true := by simp [wa1,positive,wb,wy,one]
  let wF : Level := .max (.succ (.param 0)) wa1
  have maxFinal : LMaxS (.succ (.param 0)) wa1 (.max (.succ (.param 0)) wa1) := by
    dsimp [wa1,wb,wy,one]
    familyMaxFact
  exact ⟨wF,⟨.sort wF,piCheck (Γ := Γ) (A := sortU0)
    (B := .pi (.bvar 0) (.pi sortU0 (.pi (.bvar 0) prop)))
    (sortChecked (.param 0)) innerForm (.limax_pos _ _ _ wa1Pos maxFinal) rfl,.inl rfl⟩⟩

private def AOpen : Expr := .fvar 0 (.sort (.param 1))
private def aOpen : Expr := .fvar 1 AOpen
private def BOpen : Expr := .fvar 4 (.sort (.param 1))
private def bOpen : Expr := .fvar 5 BOpen

private theorem atomicStrips {ann : Nat → Option Nat} {e : Expr}
    (atom : occurrenceLeaf e = true) : Strips ann e e := by
  refine .keep (.spine_head e (fun f a eq => ?_)) (fun c us eq => ?_)
  · subst e; contradiction
  · subst e; contradiction

private theorem sortStrips {ann : Nat → Option Nat} (u : Level) :
    Strips ann (.sort u) (.sort u) := atomicStrips (by rfl)

private theorem formerOpen {ann : Nat → Option Nat} {Γ : Context} :
    Opens ann Γ false 0
      (.pi (.sort (.param 1)) (.pi (.bvar 0) (.pi (.sort (.param 1)) (.pi (.bvar 0) prop))))
      [AOpen,aOpen,BOpen,bOpen]
      [.sort (.param 1),AOpen,.sort (.param 1),BOpen] prop := by
  refine .pi (.inl rfl) (fun _ => sortStrips _) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,AOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [AOpen] rfl _ 0 (by decide)) ?_
  refine .pi (.inl rfl) (fun _ => atomicStrips rfl) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,AOpen,aOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [aOpen] rfl _ 0 (by decide)) ?_
  refine .pi (.inl rfl) (fun _ => sortStrips _) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,BOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [BOpen] rfl _ 0 (by decide)) ?_
  exact .pi (.inl rfl) (fun _ => atomicStrips rfl) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,BOpen,bOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [bOpen] rfl _ 0 (by decide)) (.nil _ rfl)

private theorem constructorOpen {ann : Nat → Option Nat} {Γ : Context} :
    Opens ann Γ true 2
      (.pi (.sort (.param 1)) (.pi (.bvar 0) (heqApp 173 (.param 1) (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0))))
      [AOpen,aOpen]
      [.sort (.param 1),AOpen]
      (heqApp 173 (.param 1) AOpen aOpen AOpen aOpen) := by
  refine .pi (.inl rfl) (fun _ => sortStrips _) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,AOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [AOpen] rfl _ 0 (by decide)) ?_
  exact .pi (.inl rfl) (fun _ => atomicStrips rfl) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,AOpen,aOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [aOpen] rfl _ 0 (by decide)) (.nil _ rfl)

private def rawHEq (f : Nat) (u : Level) (α a β b : Expr) : Expr :=
  heqApp f u α a β b

private def ctorA : Expr := .fvar 0 sortU0
private def ctora : Expr := .fvar 1 ctorA
private def ctorResult : Expr := rawHEq 173 (.param 0) ctorA ctora ctorA ctora

private theorem constructorFormed {Γ : Context}
    (formerHit : Γ.1.constType 173 1 formerTypeAt 0) : HasSort Γ (reflTypeAt 173) .zero := by
  have αty : Core.Check Γ.1 Γ.2 ctorA sortU0 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have aval : Core.Check Γ.1 Γ.2 ctora ctorA := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have family : Core.Check Γ.1 Γ.2 (.const 173 [.param 0])
      (.pi sortU0 (.pi (.bvar 0) (.pi sortU0 (.pi (.bvar 0) prop)))) := by
    apply baseFull
    exact .check_const _ _ 0 _ _ _ rfl formerHit (by
      change LInstS (.pi sortU0 (.pi (.bvar 0) (.pi sortU0 (.pi (.bvar 0) prop))))
        [.param 0] (.pi sortU0 (.pi (.bvar 0) (.pi sortU0 (.pi (.bvar 0) prop))))
      repeat' first
      | exact .linsts_skip _ _ rfl rfl
      | exact .lget_last [] _ _ rfl
      | apply LInstS.linsts_pi <;> try rfl
      | apply LInstS.linsts_app <;> try rfl
      | apply LInstS.linsts_const <;> try rfl
      | apply LInstS.linsts_sort <;> try rfl
      | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
      | apply LInstLS.linstls_param) ⟨rfl,rfl⟩
  have app1 := Core.Families.Example.appCheck (Γ := Γ)
    (B := .pi (.bvar 0) (.pi sortU0 (.pi (.bvar 0) prop))) family αty rfl (by decide) ⟨rfl,rfl⟩
  have app2 := Core.Families.Example.appCheck (Γ := Γ) (A := ctorA)
    (B := .pi sortU0 (.pi (.bvar 0) prop)) app1 aval rfl (by decide) ⟨rfl,rfl⟩
  have app3 := Core.Families.Example.appCheck (Γ := Γ) (A := sortU0)
    (B := .pi (.bvar 0) prop) app2 αty rfl (by decide) ⟨rfl,rfl⟩
  have app4 := Core.Families.Example.appCheck (Γ := Γ) (A := ctorA) (B := prop)
    app3 aval rfl (by decide) ⟨rfl,rfl⟩
  have app4' : Core.Check Γ.1 Γ.2
      (.app (.app (.app (.app (.const 173 [.param 0]) ctorA) ctora) ctorA) ctora) prop := by
    simpa [Core.Families.Example.plug, prop] using app4
  have bodyField : Core.Check Γ.1 Γ.2
      (Core.Families.Example.plug
        [.fvar (Expr.pi ctorA (rawHEq 173 (.param 0) ctorA (.bvar 0) ctorA (.bvar 0))).fvb ctorA] 0
        (rawHEq 173 (.param 0) ctorA (.bvar 0) ctorA (.bvar 0))) (.sort .zero) := by
    simpa [Core.Families.Example.plug,Expr.fvb,rawHEq,heqApp,ctorA,ctora,prop] using app4'
  have field : Core.Check Γ.1 Γ.2
      (.pi ctorA (rawHEq 173 (.param 0) ctorA (.bvar 0) ctorA (.bvar 0))) (.sort .zero) :=
    Core.Families.Example.piCheck (Γ := Γ) (A := ctorA)
      (B := rawHEq 173 (.param 0) ctorA (.bvar 0) ctorA (.bvar 0)) αty bodyField (.limax_zero_r _) rfl
  have outerBody : Core.Check Γ.1 Γ.2
      (Core.Families.Example.plug
        [.fvar (Expr.pi sortU0 (Expr.pi (.bvar 0) (rawHEq 173 (.param 0) (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0)))).fvb sortU0] 0
        (.pi (.bvar 0) (rawHEq 173 (.param 0) (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0))))
      (.sort .zero) := by
    simpa [Core.Families.Example.plug,Expr.fvb,sortU0,rawHEq,heqApp,ctorA,ctora,prop] using field
  have full : Core.Check Γ.1 Γ.2 (reflTypeAt 173) (.sort .zero) := by
    simpa [reflTypeAt,sortU,sortU0,rawHEq,heqApp,Core.Families.Example.plug,prop] using
      (Core.Families.Example.piCheck (Γ := Γ) (A := sortU0)
        (B := .pi (.bvar 0) (rawHEq 173 (.param 0) (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0)))
        (sortChecked (.param 0)) outerBody (.limax_zero_r _) rfl)
  exact ⟨.sort .zero,full,.inl rfl⟩

private def familyA : Expr := .fvar 0 (.sort (.param 1))
private def familya : Expr := .fvar 1 familyA
private def familyB : Expr := .fvar 4 (.sort (.param 1))
private def familyb : Expr := .fvar 5 familyB
private def familyMotTy : Expr := motTy 173 0 1
private def familyMot : Expr := .fvar 2 familyMotTy
private def familyMinorTy : Expr := reflMinorTy 173 174 0 1 2
private def familyMinor : Expr := .fvar 3 familyMinorTy
private def familyIndices : List Expr := [familyB,familyb]
private def familyMajorTy : Expr := apps (.const 173 [.param 1]) [familyA,familya,familyB,familyb]
private def familyMajor : Expr := .fvar 6 familyMajorTy
private def familyPrefix : List Expr := [familyA,familya,familyMot,familyMinor]
private def familyParams : List Expr := [familyA,familya]
private def familyParamDomains : List Expr := [.sort (.param 1),familyA]
private def familyIndexDomains : List Expr := [.sort (.param 1),familyB]
private def shiftedFormer : Expr :=
  .pi (.sort (.param 1)) (.pi (.bvar 0) (.pi (.sort (.param 1)) (.pi (.bvar 0) prop)))
private def shiftedCtor : Expr :=
  .pi (.sort (.param 1)) (.pi (.bvar 0)
    (heqApp 173 (.param 1) (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0)))

local macro "levelsAt" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

local macro "termLevelsAt" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_lam <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | apply LInstL.linstl_succ
  | apply LInstL.linstl_param)

private theorem formerShift : LInst formerTypeAt [.param 1] shiftedFormer := by termLevelsAt
private theorem constructorShift : LInst (reflTypeAt 173) [.param 1] shiftedCtor := by termLevelsAt
private theorem rhsLevels : LInstS (reflRhsAt 173 174) [.param 0,.param 1] (reflRhsAt 173 174) := by levelsAt
private theorem recLevels : LInstS (recTypeAt 173 174) [.param 0,.param 1] (recTypeAt 173 174) := by levelsAt

/-- The relocated HEq former, constructor, and recursor occupy slots 173–175. -/
def ctor : Constructor :=
  ⟨⟨174,heqReflName,reflTypeAt 173⟩,0,reflRhsAt 173 174⟩

def member : Member :=
  ⟨⟨173,heqName,formerTypeAt⟩,2,[ctor],⟨175,heqName.str "rec",recTypeAt 173 174⟩,true⟩

def block : Block := ⟨1,2,[member],false,true⟩

/-- Authentication checks the exact generated HEq identity at the relocated slots. -/
theorem generatedIdentity : Reserved.blockMatches (canonical []) block = true := by decide

theorem pinnedSourceRecord :
    Reserved.NatData.families.lookup heqName =
      some ⟨[heqLevel],2,(heqName,formerC),[(heqReflName,reflC)]⟩ :=
  heqFamilyRecord

private def roles : Roles := Reserved.roles (canonical [])
private def annotations : Nat → Option Nat := Reserved.annotations (canonical [])
private def formerEntry : Entry := ⟨member.former,.former 0,1⟩
private def constructorEntry : Entry := ⟨ctor.toConstant,.ctor 0 0,1⟩
private def recursorEntry : Entry := ⟨member.recursor,.recursor 0,2⟩

private theorem publishedType (base : Context) (rs : Roles) (es : List Entry)
    (e : Entry) (mem : e ∈ es) :
    (withTypes base block rs es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem indexedFormerOpening (rs : Roles) (ann : Nat → Option Nat) (base : Context) :
    IndexedFormerOpening ann (withTypes base block rs block.formers) block member
      familyParams familyIndices familyParamDomains familyIndexDomains shiftedFormer prop .zero .zero := by
  refine ⟨rfl,rfl,rfl,formerShift,formerOpen,?_,.inl rfl,.inl rfl⟩
  intro x hx
  simp [familyIndexDomains] at hx
  rcases hx with rfl | rfl
  · exact ⟨.succ (.param 1),.sort (.succ (.param 1)),baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩
  · exact ⟨.param 1,.sort (.param 1),baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩


private abbrev u : Level := .param 1
private abbrev v : Level := .param 0
private def reflApp : Expr := apps (.const 174 [u]) familyParams
private def motiveResult : Expr := apps familyMot (familyIndices ++ [familyMajor])

private theorem motiveShape :
    ClosePi Abs (.pi familyMajorTy (.sort v)) familyIndices familyMotTy := by
  exact closePis [familyb,familyB] _ (by
    simp [closable,agrees,close,Example.bind,familyb,familyB,familyMajorTy,familyA,familya,apps,Expr.fvb,Expr.lbr])

private theorem recursorShape : ClosePi Abs motiveResult (familyPrefix ++ familyIndices ++ [familyMajor])
    (recTypeAt 173 174) := by
  exact closePis [familyMajor,familyb,familyB,familyMinor,familyMot,familya,familyA] _ (by
    simp [closable,agrees,close,Example.bind,motiveResult,familyPrefix,familyIndices,familyMajor,
      familyMajorTy,familyMinor,familyMinorTy,familyMot,familyMotTy,familyb,familyB,familya,familyA,
      reflMinorTy,motV,motTy,aV,bV,sortV,apps,heqApp,Expr.fvb,Expr.lbr])

private theorem rhsShape : CloseLam Abs familyMinor familyPrefix (reflRhsAt 173 174) := by
  exact closeLams [familyMinor,familyMot,familya,familyA] _ (by
    simp [closable,agrees,close,Example.bind,familyPrefix,familyMinor,familyMinorTy,familyMot,familyMotTy,
      familya,familyA,reflMinorTy,motV,motTy,aV,bV,sortV,apps,heqApp,Expr.fvb,Expr.lbr])

private theorem localOrder : LocalsAfter (familyPrefix ++ familyIndices ++ [familyMajor]) 0 := by
  exact .locals_after_snoc (familyPrefix ++ familyIndices) _ _ _ (by decide) (by decide)
    (.locals_after_snoc (familyPrefix ++ [familyB]) _ _ _ (by decide) (by decide)
      (.locals_after_snoc familyPrefix _ _ _ (by decide) (by decide)
        (.locals_after_snoc [familyA,familya,familyMot] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [familyA,familya] _ _ _ (by decide) (by decide)
            (.locals_after_snoc [familyA] _ _ _ (by decide) (by decide)
              (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))))))

private theorem constructorEquation {Γ : Context}
    (found : Γ.1.constType 175 2 (recTypeAt 173 174) 0) :
    IndexedEquation Γ 2 familyPrefix [] familyParams (.const 175 [v,u]) reflApp (reflRhsAt 173 174) := by
  have r : Core.Infer Γ.1 Γ.2 (.const 175 [v,u]) (recTypeAt 173 174) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl found recLevels ⟨rfl,rfl⟩)
  have f₁ := appInfer (Γ := Γ) (x := familyA) r rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appInfer (Γ := Γ) (x := familya) f₁ rfl (by decide) ⟨rfl,rfl⟩
  have f₃ := appInfer (Γ := Γ) (x := familyMot) f₂ rfl (by decide) ⟨rfl,rfl⟩
  have f₄ := appInfer (Γ := Γ) (x := familyMinor) f₃ rfl (by decide) ⟨rfl,rfl⟩
  have f₅ := appInfer (Γ := Γ) (x := familyA) f₄ rfl (by decide) ⟨rfl,rfl⟩
  have f₆ := appInfer (Γ := Γ) (x := familya) f₅ rfl (by decide) ⟨rfl,rfl⟩
  have out := appInfer (Γ := Γ) (x := reflApp) f₆ rfl (by decide) ⟨rfl,rfl⟩
  refine ⟨reflRhsAt 173 174,.bvar 0,familyMinor,familyMinorTy,familyMinorTy,rhsLevels,?_,?_,out,
    baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl (.bvar 0) 0 (by decide)

private theorem indexedCtor (rs : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    IndexedConstructor ann (withTypes Γ block rs block.formers) (withTypes Γ block rs block.entries)
      block member ctor familyParams familyPrefix familyMot familyMinor .zero true := by
  refine ⟨⟨.zero,constructorFormed (publishedType Γ rs _ formerEntry (.head _))⟩,?_⟩
  refine ⟨shiftedCtor,[],familyParamDomains,[],familyParams,3,familyMinorTy,[],
    ⟨constructorShift,constructorOpen,rfl,rfl,rfl,.locals_after_nil _,?_,?_⟩,
    ⟨rfl,?_,?_⟩,⟨rfl,.close_pi_nil _ rfl,rhsShape⟩,?_⟩
  · intro p hp
    simp only [familyParamDomains,List.append_nil,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl <;> exact .occurs_leaf _ _ rfl
  · intro p hp
    simp only [familyParams,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl <;> exact .occurs_leaf _ _ rfl
  · intro _ _ _ bad; simp at bad
  · simp
  · exact constructorEquation (publishedType Γ rs _ recursorEntry (.tail _ (.tail _ (.head _))))

private theorem typeFamilyA (Γ : Context) : Core.Check Γ.1 Γ.2 familyA (.sort u) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeFamilyB (Γ : Context) : Core.Check Γ.1 Γ.2 familyB (.sort u) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeFamilya (Γ : Context) : Core.Check Γ.1 Γ.2 familya familyA :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeFamilyb (Γ : Context) : Core.Check Γ.1 Γ.2 familyb familyB :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem relTyped {Γ : Context} (decl : Γ.1.constType 173 1 formerTypeAt 0) :
    Core.Check Γ.1 Γ.2 (apps (.const 173 [u]) familyParams) (.pi (.sort u) (.pi (.bvar 0) prop)) := by
  have q : Core.Check Γ.1 Γ.2 (.const 173 [u]) shiftedFormer :=
    baseFull (.check_const _ _ 0 _ _ _ rfl decl (by levelsAt) ⟨rfl,rfl⟩)
  have q₁ := appCheck (Γ := Γ) (A := .sort u) (B := .pi (.bvar 0) (.pi (.sort u) (.pi (.bvar 0) prop)))
    q (typeFamilyA Γ) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := familyA) (B := .pi (.sort u) (.pi (.bvar 0) prop))
    q₁ (typeFamilya Γ) rfl (by decide) ⟨rfl,rfl⟩

private theorem majorType {Γ : Context} (decl : Γ.1.constType 173 1 formerTypeAt 0) :
    Core.Check Γ.1 Γ.2 familyMajorTy prop := by
  have f := appCheck (Γ := Γ) (A := .sort u) (B := .pi (.bvar 0) prop)
    (relTyped decl) (typeFamilyB Γ) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := familyB) (B := prop) f (typeFamilyb Γ) rfl (by decide) ⟨rfl,rfl⟩

private theorem ctorTyped {Γ : Context} (decl : Γ.1.constType 174 1 (reflTypeAt 173) 0) :
    Core.Check Γ.1 Γ.2 reflApp (apps (.const 173 [u]) (familyParams ++ familyParams)) := by
  have hd : Core.Check Γ.1 Γ.2 (.const 174 [u]) shiftedCtor :=
    baseFull (.check_const _ _ 0 _ _ _ rfl decl (by levelsAt) ⟨rfl,rfl⟩)
  have h := appCheck (Γ := Γ) (A := .sort u)
    (B := .pi (.bvar 0) (heqApp 173 u (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0)))
    hd (typeFamilyA Γ) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := familyA) (B := heqApp 173 u familyA (.bvar 0) familyA (.bvar 0))
    h (typeFamilya Γ) rfl (by decide) ⟨rfl,rfl⟩

private theorem motTyped {Γ : Context} :
    Core.Check Γ.1 Γ.2 familyMot familyMotTy :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem minorTyped {Γ : Context} (decl : Γ.1.constType 174 1 (reflTypeAt 173) 0) :
    Core.Check Γ.1 Γ.2 familyMinorTy (.sort v) := by
  have f := appCheck (Γ := Γ) (A := .sort u) (B := .pi (.bvar 0) (.pi
    (heqApp 173 u familyA familya (.bvar 1) (.bvar 0)) (.sort v)))
    motTyped (typeFamilyA Γ) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := Γ) (A := familyA) (B := .pi (heqApp 173 u familyA familya familyA (.bvar 0)) (.sort v))
    f (typeFamilya Γ) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := apps (.const 173 [u]) (familyParams ++ familyParams)) (B := .sort v)
    g (ctorTyped decl) rfl (by decide) ⟨rfl,rfl⟩

private theorem resultTyped {Γ : Context} : Core.Check Γ.1 Γ.2 motiveResult (.sort v) := by
  have f := appCheck (Γ := Γ) (A := .sort u) (B := .pi (.bvar 0) (.pi
    (heqApp 173 u familyA familya (.bvar 1) (.bvar 0)) (.sort v)))
    motTyped (typeFamilyB Γ) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := Γ) (A := familyB) (B := .pi (heqApp 173 u familyA familya familyB (.bvar 0)) (.sort v))
    f (typeFamilyb Γ) rfl (by decide) ⟨rfl,rfl⟩
  have h : Core.Check Γ.1 Γ.2 familyMajor familyMajorTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  exact appCheck (Γ := Γ) (A := familyMajorTy) (B := .sort v) g h rfl (by decide) ⟨rfl,rfl⟩

private theorem motiveTyped {Γ : Context} (fe : Γ.1.constType 173 1 formerTypeAt 0) :
    Core.Check Γ.1 Γ.2 familyMotTy (.sort (.max (.succ u) (.max u (.succ v)))) := by
  have m := piAt (Γ := Γ) (d := 6) (majorType fe) (sortChecked (Γ := Γ) v) (.limax_zero_l _)
    (by decide) (by decide) rfl rfl
  have b := piAt (Γ := Γ) (d := 5) (typeFamilyB Γ) m (k := .max u (.succ v))
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact piAt (Γ := Γ) (d := 4) (sortChecked u) b
    (by familyImaxFact) (by decide) (by decide) rfl rfl

private theorem recursorFormed {Γ : Context} (fe : Γ.1.constType 173 1 formerTypeAt 0)
    (ce : Γ.1.constType 174 1 (reflTypeAt 173) 0) :
    ∃ w, Core.Check Γ.1 Γ.2 (recTypeAt 173 174) (.sort w) := by
  let c₅ := Level.imax u v
  let c₄ := Level.imax (.succ u) c₅
  let c₃ := Level.imax v c₄
  let c₂ := Level.imax (.max (.succ u) (.max u (.succ v))) c₃
  let c₁ := Level.imax u c₂
  let c₀ := Level.imax (.succ u) c₁
  have f₆ := piAt (Γ := Γ) (d := 6) (majorType fe) (resultTyped (Γ := Γ))
    (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have f₅ := piAt (Γ := Γ) (d := 5) (typeFamilyB Γ) f₆ (k := c₅)
    (by dsimp [c₅]; familyImaxFact) (by decide) (by decide) rfl rfl
  have f₄ := piAt (Γ := Γ) (d := 4) (sortChecked u) f₅ (k := c₄)
    (by dsimp [c₄,c₅]; familyImaxFact) (by decide) (by decide) rfl rfl
  have f₃ := piAt (Γ := Γ) (d := 3) (minorTyped ce) f₄ (k := c₃)
    (by dsimp [c₃,c₄,c₅]; familyImaxFact) (by decide) (by decide) rfl rfl
  have f₂ := piAt (Γ := Γ) (d := 2) (motiveTyped fe) f₃ (k := c₂)
    (by dsimp [c₂,c₃,c₄,c₅]; familyImaxFact) (by decide) (by decide) rfl rfl
  have f₁ := piAt (Γ := Γ) (d := 1) (typeFamilyA Γ) f₂ (k := c₁)
    (by dsimp [c₁,c₂,c₃,c₄,c₅]; familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨c₀,piAt (Γ := Γ) (d := 0) (sortChecked u) f₁
    (by dsimp [c₀,c₁,c₂,c₃,c₄,c₅]; familyImaxFact) (by decide) (by decide) rfl rfl⟩

theorem certified (rs : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    IndexedMember rs ann Γ block member := by
  refine ⟨rfl,rfl,formerFormed,?_,.zero,.zero,familyParams,familyIndices,familyParamDomains,
    familyIndexDomains,[familyMinor],2,6,shiftedFormer,prop,familyMotTy,[true],
    indexedFormerOpening rs ann Γ,⟨rfl,rfl⟩,rfl,rfl,?_,
    ⟨localOrder,motiveShape,recursorShape,?_⟩⟩
  · repeat' first | exact .occurs_leaf _ _ rfl | refine .occurs_pi _ _ _ false false ?_ ?_
  · intro j c minor flag ctorHere minorHere flagHere
    cases j with
    | zero =>
      obtain rfl := Option.some.inj ctorHere
      obtain rfl := Option.some.inj minorHere
      obtain rfl := Option.some.inj flagHere
      exact indexedCtor rs ann Γ
    | succ j => simp [member] at ctorHere
  · exact recursorFormed (publishedType Γ rs _ formerEntry (.head _))
      (publishedType Γ rs _ constructorEntry (.tail _ (.head _)))

theorem familyStep (rs : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    FamilyStep rs ann Γ block (published rs Γ block) := by
  apply FamilyStep.nonrecursive member (certified rs ann (withColumns Γ block rs))
  · decide
  · decide
  · rfl
  · intro e he
    change e ∈ [formerEntry,constructorEntry,recursorEntry] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩
  · intro c hc
    change c ∈ [ctor] at hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨rfl,rfl,by decide⟩

end VLean.TermAdmission.NatWitnessHEq
