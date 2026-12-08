import Proof.TermAdmission.PointStepLift
import Proof.Families.EquationClosure
import Proof.Families.Equality
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomCorollaries
import Proof.TermAdmission.HistoryNames
import Proof.TermAdmission.PropextWitness
import Proof.Families.NestedLiteralRules

/- Non-vacuity of the standard `Classical.choice` axiom. The history admits the
user-visible family `Nonempty` at slots 20 to 22 through the nonrecursive indexed
arm (one parameter at `Sort u`, no index, one field of the parameter type, a Prop
motive), then the point `Classical.choice` at slot 23 with the pinned type. The
family certificates hold over any preceding context. -/
set_option autoImplicit false
namespace VLean.TermAdmission.ClassicalChoiceWitness
open Core Core.Admission Core.Families CoreSoundness
open Core.Families.Example
open Core.Recursive (baseFull)

def u : Level := .param 0
def sortU : Expr := .sort u
def prop : Expr := .sort .zero
def formerType : Expr := .pi sortU prop
def familyHead : Expr := .const 20 [u]
def introHead : Expr := .const 21 [u]
def recHead : Expr := .const 22 [u]
def constructorType : Expr := .pi sortU (.pi (.bvar 0) (.app (.const 20 [u]) (.bvar 1)))
def A : Expr := .fvar 0 sortU
def target (x : Expr) : Expr := apps familyHead [x]
def motiveType : Expr := .pi (target A) prop
def motive : Expr := .fvar 1 motiveType
def field : Expr := .fvar 3 A
def ctorApp : Expr := apps introHead [A, field]
def minorType : Expr := close true [field] (.app motive ctorApp)
def minor : Expr := .fvar 2 minorType
def major : Expr := .fvar 3 (target A)
def pre : List Expr := [A, motive, minor]
def recursorType : Expr := close true [major, minor, motive, A] (.app motive major)
def rhs : Expr := close false [field, minor, motive, A] (.app minor field)

def formerName : ConLeche.Name := ConLeche.nonemptyName
def constructor : Constructor := ⟨⟨21, ConLeche.nonemptyIntroName, constructorType⟩, 1, rhs⟩
def member : Member :=
  ⟨⟨20, formerName, formerType⟩, 0, [constructor], ⟨22, ConLeche.nonemptyRecName, recursorType⟩, false⟩
def block : Block := ⟨1, 1, [member], false, false⟩

theorem recursorTypeEq : recursorType = .pi sortU (.pi (.pi (.app (.const 20 [u]) (.bvar 0)) prop)
    (.pi (.pi (.bvar 1) (.app (.bvar 1) (.app (.app (.const 21 [u]) (.bvar 2)) (.bvar 0))))
      (.pi (.app (.const 20 [u]) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))) := rfl

private theorem atomicStrips {ann : Nat → Option Nat} {e : Expr}
    (atom : occurrenceLeaf e = true) : Strips ann e e := by
  refine .keep (.spine_head e (fun f a eq => ?_)) (fun c us eq => ?_)
  · subst e; contradiction
  · subst e; contradiction

local macro "openBinders" : tactic => `(tactic|
  repeat' first
  | exact .nil _ rfl
  | refine .pi (.inl rfl) (fun _ => atomicStrips rfl) (.inl rfl) (.inl rfl)
        ⟨by decide,by decide⟩ (by simp [Core.TermScoped,sortU,A,Expr.fvb,Expr.lbr]) rfl (plugCorrect _ rfl _ 0 (by decide)) ?_)

private theorem openFormer {Γ : Context} {ann : Nat → Option Nat} :
    Opens ann Γ false 0 formerType [A] [sortU] prop := by
  openBinders

private theorem openConstructor {Γ : Context} {ann : Nat → Option Nat} :
    Opens ann Γ true 1 constructorType [A, field] [sortU, A] (target A) := by
  openBinders

local macro "closeBinders" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,pre,major,minor,minorType,motive,motiveType,field,ctorApp,
    A,sortU,prop,target,familyHead,introHead,Expr.fvb,Expr.lbr])

private theorem motiveClosed : ClosePi Abs (.pi (apps familyHead [A]) (.sort .zero)) [] motiveType :=
  .close_pi_nil _ rfl

private theorem minorClosed : ClosePi Abs (.app motive ctorApp) [field] minorType :=
  closePis [field] _ (by closeBinders)

private theorem recursorClosed : ClosePi Abs (apps motive [major]) (pre ++ [] ++ [major]) recursorType :=
  closePis [major,minor,motive,A] _ (by closeBinders)

private theorem rhsClosed : CloseLam Abs (apps minor [field]) (pre ++ [field]) rhs :=
  closeLams [field,minor,motive,A] _ (by closeBinders)

private theorem binderOrder : LocalsAfter (pre ++ [] ++ [major]) 0 := by
  exact .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [A,motive] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [A] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))

local macro "universeInstantiation" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_param
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param)

private theorem formerShift : LInst formerType [u] formerType := by universeInstantiation
private theorem constructorShift : LInst constructorType [u] constructorType := by universeInstantiation
private theorem rhsIdentity : LInstS rhs [u] rhs := by universeInstantiation
private theorem recursorIdentity : LInstS recursorType [u] recursorType := by universeInstantiation

variable {Γ : Context}

private theorem sortChecked (l : Level) : Core.Check Γ.1 Γ.2 (.sort l) (.sort (.succ l)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

private theorem paramChecked : Core.Check Γ.1 Γ.2 A sortU :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem fieldChecked : Core.Check Γ.1 Γ.2 field A :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem formerFormed : ∃ w, HasSort Γ formerType w := by
  refine ⟨.max (.succ u) (.succ .zero), _, piCheck (Γ := Γ) (A := sortU) (B := prop)
    (sortChecked u) (sortChecked .zero) (by familyImaxFact) rfl, .inl rfl⟩

private theorem checkedFormer (hit : Γ.1.constType 20 1 formerType 0) :
    Core.Check Γ.1 Γ.2 familyHead formerType := by
  apply baseFull
  exact .check_const _ _ 0 _ _ _ rfl hit (by universeInstantiation) ⟨rfl,rfl⟩

private theorem checkedCtor (hit : Γ.1.constType 21 1 constructorType 0) :
    Core.Check Γ.1 Γ.2 introHead constructorType := by
  apply baseFull
  exact .check_const _ _ 0 _ _ _ rfl hit (by universeInstantiation) ⟨rfl,rfl⟩

private theorem targetChecked (former : Core.Check Γ.1 Γ.2 familyHead formerType) :
    Core.Check Γ.1 Γ.2 (target A) prop :=
  appCheck (Γ := Γ) (A := sortU) (B := prop) former paramChecked rfl (by decide) ⟨rfl,rfl⟩

private theorem ctorAppChecked (ctor : Core.Check Γ.1 Γ.2 introHead constructorType) :
    Core.Check Γ.1 Γ.2 ctorApp (target A) := by
  have h := appCheck (Γ := Γ) (B := .pi (.bvar 0) (.app (.const 20 [u]) (.bvar 1)))
    ctor paramChecked rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := A) (B := .app (.const 20 [u]) A) h fieldChecked
    rfl (by decide) ⟨rfl,rfl⟩

private theorem ctorFormed (hit : Γ.1.constType 20 1 formerType 0) : HasSort Γ constructorType .zero := by
  have form := checkedFormer hit
  have f := appCheck (Γ := Γ) (A := sortU) (B := prop) form paramChecked rfl (by decide) ⟨rfl,rfl⟩
  have cl := piCheck (Γ := Γ) (A := A) (B := target A) paramChecked f (.limax_zero_r _) rfl
  exact ⟨_,piCheck (Γ := Γ) (A := sortU) (B := .pi (.bvar 0) (.app (.const 20 [u]) (.bvar 1)))
    (sortChecked u) cl (.limax_zero_r _) rfl,.inl rfl⟩

private theorem closeOneChecked {d : Nat} {D B : Expr} {i j k : Level}
    (dom : Core.Check Γ.1 Γ.2 D (.sort i)) (cod : Core.Check Γ.1 Γ.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi D (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d D] 0 (bind d 0 B) = B)
    (cl : (Expr.pi D (bind d 0 B)).lbr = 0) : Core.Check Γ.1 Γ.2 (.pi D (bind d 0 B)) (.sort k) := by
  have opened := plugCorrect [.fvar d D] rfl (bind d 0 B) 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

private theorem motiveAt {x : Expr} (cx : Core.Check Γ.1 Γ.2 x (target A)) (sx : x.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.app motive x) prop :=
  appCheck (Γ := Γ) (A := target A) (B := prop) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) cx sx (by decide)
    ⟨by change max 0 x.lbr = 0; simp [sx],rfl⟩

private theorem minorFormed (ctor : Core.Check Γ.1 Γ.2 introHead constructorType) :
    Core.Check Γ.1 Γ.2 minorType prop :=
  closeOneChecked (Γ := Γ) (d := 3) (D := A) (B := .app motive ctorApp) (i := u) (j := .zero)
    paramChecked (motiveAt (ctorAppChecked ctor) rfl) (.limax_zero_r _) (by decide) (by decide) rfl rfl

private theorem recFormed (fe : Γ.1.constType 20 1 formerType 0)
    (ce : Γ.1.constType 21 1 constructorType 0) : ∃ w, Core.Check Γ.1 Γ.2 recursorType (.sort w) := by
  have targetTy := targetChecked (checkedFormer fe)
  have ma : Core.Check Γ.1 Γ.2 major (target A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have output := motiveAt ma rfl
  have first := closeOneChecked (Γ := Γ) (d := 3) targetTy output
    (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have second := closeOneChecked (Γ := Γ) (d := 2) (minorFormed (checkedCtor ce)) first
    (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have motBody := piCheck (Γ := Γ) (A := target A) (B := prop) targetTy (sortChecked .zero) (.limax_zero_l _) rfl
  have motTy : Core.Check Γ.1 Γ.2 motiveType (.sort (.succ .zero)) := motBody
  have third := closeOneChecked (Γ := Γ) (d := 1) motTy second
    (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,closeOneChecked (Γ := Γ) (d := 0) (sortChecked u) third
    (.limax_zero_r _) (by decide) (by decide) rfl rfl⟩

private theorem equation (hit : Γ.1.constType 22 1 recursorType 0) :
    Core.Infer Γ.1 Γ.2 (.app (apps recHead (pre ++ [])) ctorApp) (.app motive ctorApp) ∧
    Core.Infer Γ.1 Γ.2 (.app minor field) (.app motive ctorApp) := by
  have head : Core.Infer Γ.1 Γ.2 recHead recursorType :=
    baseFull (.infer_const 22 1 0 [u] recursorType recursorType rfl hit recursorIdentity ⟨rfl,rfl⟩)
  have f := appInfer (Γ := Γ) (x := A) head rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := Γ) (x := motive) f rfl (by decide) ⟨rfl,rfl⟩
  have h := appInfer (Γ := Γ) (x := minor) g rfl (by decide) ⟨rfl,rfl⟩
  have minorInfer : Core.Infer Γ.1 Γ.2 minor minorType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨appInfer (Γ := Γ) (x := ctorApp) h rfl (by decide) ⟨rfl,rfl⟩,
    appInfer (Γ := Γ) (x := field) minorInfer rfl (by decide) ⟨rfl,rfl⟩⟩

private def formerEntry : Entry := ⟨member.former, .former 0, 1⟩
private def constructorEntry : Entry := ⟨constructor.toConstant, .ctor 0 0, 1⟩
private def recursorEntry : Entry := ⟨member.recursor, .recursor 0, 1⟩

private theorem publishedEntry (Γ : Context) {roles : Roles} {es : List Entry} (e : Entry) (mem : e ∈ es) :
    (withTypes Γ block roles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem constructorAdmission (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    IndexedConstructor ann (withTypes Γ block roles block.formers)
      (withTypes Γ block roles block.entries) block member constructor [A] pre motive minor .zero false := by
  constructor
  · exact ⟨.zero,ctorFormed (publishedEntry Γ formerEntry (.head _))⟩
  · refine ⟨_,[field],[sortU],[A],[],2,minorType,[u],
      ⟨constructorShift,openConstructor,rfl,rfl,rfl,
        .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _),?_,?_⟩,
      ⟨rfl,?_,?_⟩,⟨rfl,minorClosed,rhsClosed⟩,
      ⟨rhs,.app (.bvar 1) (.bvar 0),.app minor field,.app motive ctorApp,.app motive ctorApp,
        rhsIdentity,?_,?_,?_,?_,.inl rfl⟩⟩
    · intro p hp
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at hp
      rcases hp with rfl | rfl <;> exact .occurs_leaf _ _ rfl
    · intro p hp
      simp at hp
    · intro i a l ha hl
      cases i with
      | zero =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hl
        exact ⟨⟨_,paramChecked,.inl rfl⟩,.inl .lz_zero⟩
      | succ i => simp at ha
    · constructor
      · intro bad; simp at bad
      · intro all
        have := all 0 field u rfl rfl
        simp [u,Level.isZero] at this
    · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
    · exact plugCorrect _ rfl (.app (.bvar 1) (.bvar 0)) 0 (by decide)
    · exact (equation (publishedEntry Γ recursorEntry (.tail _ (.tail _ (.head _))))).1
    · exact (equation (publishedEntry Γ recursorEntry (.tail _ (.tail _ (.head _))))).2

/-- One parameter at `Sort u`, no index, one field of the parameter type and a Prop
motive: the nonrecursive indexed arm with a single constructor. -/
theorem certified (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    IndexedMember roles ann Γ block member := by
  refine ⟨rfl,rfl,formerFormed,?_,.zero,.zero,[A],[],[sortU],[],[minor],1,3,_,prop,
    motiveType,[false],⟨rfl,rfl,rfl,formerShift,openFormer,?_,.inl rfl,.inl rfl⟩,⟨rfl,rfl⟩,
    rfl,rfl,?_,⟨binderOrder,motiveClosed,recursorClosed,?_⟩⟩
  · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)
  · intro domain mem
    simp at mem
  · intro j c x flag hc hx hf
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hf
      exact constructorAdmission roles ann Γ
    | succ j => simp [member] at hc
  · exact recFormed (publishedEntry Γ formerEntry (.head _)) (publishedEntry Γ constructorEntry (.tail _ (.head _)))

theorem admission (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) :
    FamilyStep roles ann Γ block (published roles Γ block) := by
  apply FamilyStep.nonrecursive member (certified roles ann _)
  · decide
  · decide
  · rfl
  · intro e he
    change e ∈ [formerEntry,constructorEntry,recursorEntry] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩
  · exact (certified roles ann (withColumns Γ block roles)).bodies

/-! The point `Classical.choice.{u} (α : Sort u) : Nonempty α → α` at slot 23. -/

def choiceType : Expr := .pi sortU (.pi (.app familyHead (.bvar 0)) (.bvar 1))
def choice : Point := ⟨23, ConLeche.choiceName, 1, choiceType, .axiomDecl⟩

abbrev h1 : List Declaration := .family block :: PropextWitness.h8
abbrev c1 : Context := published (Reserved.roles (canonical PropextWitness.h8)) PropextWitness.c8 block
abbrev h2 : List Declaration := .point choice :: h1
abbrev c2 : Context := publishPoint c1 choice

private theorem notProtected (e : Entry) (mem : e ∈ block.entries) :
    e.constant.name ∉ Reserved.protectedNames := by
  change e ∈ [formerEntry,constructorEntry,recursorEntry] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide

private theorem freshBefore (i : Nat) (hi : 11 < i) : Fresh PropextWitness.c8 i := by
  intro u t q typed
  obtain ⟨name,mem⟩ := (typeInHistory PropextWitness.history i).mp ⟨u,t,q,typed⟩
  have bounded : (historyEntries PropextWitness.h8).all (fun info => decide (info.1 ≤ 11)) = true := by
    decide
  exact (Nat.not_le_of_lt hi) (of_decide_eq_true (List.all_eq_true.mp bounded _ mem))

theorem familyHistory : Admits h1 c1 := by
  refine .family PropextWitness.history ?_ (by unfold NewNames; decide)
    (fun e he pin => (notProtected e he pin).elim) (admission _ _ _)
  intro e he
  change e ∈ [formerEntry,constructorEntry,recursorEntry] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> exact freshBefore _ (by decide)

private theorem formerHit : c1.1.constType 20 1 formerType 0 :=
  publishedEntry (roles := Reserved.roles (canonical PropextWitness.h8))
    PropextWitness.c8 formerEntry (.head _)

private theorem checkChoice : Core.Check c1.1 c1.2 choiceType (.sort (.imax (.succ u) u)) := by
  have targetTy := targetChecked (checkedFormer formerHit)
  have inner : Core.Check c1.1 c1.2 (.pi (target A) A) (.sort u) :=
    piCheck (Γ := c1) (A := target A) (B := A) (u := .zero) (v := u) targetTy paramChecked
      (.limax_zero_l _) rfl
  exact piCheck (Γ := c1) (A := sortU) (B := .pi (.app familyHead (.bvar 0)) (.bvar 1))
    (u := .succ u) (v := u) (sortChecked u) inner (by familyImaxFact) rfl


/-- Only the family's slots 20 to 22 carry types before the point. -/
private theorem freshAtChoice : Fresh c1 23 := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact freshBefore 23 (by decide) _ _ _ old
  · change e ∈ [formerEntry,constructorEntry,recursorEntry] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact absurd eq (by decide)

private theorem choiceStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical h1) p = true)
    c1 choice c2 :=
  .admit freshAtChoice (fun h => absurd h (by decide)) ⟨rfl,rfl,by decide⟩ _
    ⟨_,checkChoice,.inl rfl⟩ (fun _ bad => by cases bad) (fun _ bad => by cases bad)

theorem history : Admits h2 c2 :=
  .point familyHistory (by unfold NewNames; decide) choiceStep.dispatch

theorem covered : ∀ x ∈ h2, Covered x := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact fun h => absurd h (by decide)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inl notProtected
  exact PropextWitness.covered x mem

private theorem signature : choice.universes = ConLeche.choiceA.levelParams.length ∧
    inputValue (inputNames h1) choice.name choice.universes choice.type =
      ConLeche.choiceA.atLps (inputValue (inputNames h1) choice.name choice.universes choice.type).levelParams := by
  exact ⟨rfl,rfl⟩

private theorem standardChoice : StandardAxiom h1 choice := by
  refine ⟨rfl,.inr (.inl ⟨signature,?_,?_,?_⟩)⟩
  · refine ⟨[.num .anonymous 0],rfl,by decide,(ConLeche.constantsOf (translate h1))[12]'(by decide),
      List.getElem_mem _,rfl,?_⟩
    exact trivial
  · refine ⟨[.num .anonymous 0],rfl,by decide,(ConLeche.constantsOf (translate h1))[13]'(by decide),
      List.getElem_mem _,rfl,?_⟩
    exact ⟨rfl,rfl,rfl⟩
  · refine ⟨[.num .anonymous 0],rfl,by decide,(ConLeche.constantsOf (translate h1))[14]'(by decide),
      List.getElem_mem _,rfl,?_⟩
    exact ⟨rfl,rfl⟩


theorem standardAxiomsOnly : StandardAxiomsOnly h2 := by
  intro later p prior eq isAxiom
  cases later with
  | nil =>
    obtain ⟨hp,rfl⟩ := List.cons.inj eq.symm
    obtain rfl := Declaration.point.inj hp
    exact standardChoice
  | cons x rest =>
    obtain ⟨_,tail⟩ := List.cons.inj eq.symm
    cases rest with
    | nil =>
      have bad : Declaration.family block = .point p := (List.cons.inj tail.symm).1
      cases bad
    | cons _ rest =>
      exact PropextWitness.standardAxiomsOnly rest p prior (List.cons.inj tail.symm).2 isAxiom

end VLean.TermAdmission.ClassicalChoiceWitness

namespace VLean.TermAdmission
open Core Core.Admission ClassicalChoiceWitness

/-- All three standard axioms and the four quotient entries occur in a single covered
history with no nonstandard axioms. -/
theorem allStandardAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      (∀ d ∈ h.declarations, Covered d) ∧ StandardAxiomsOnly h.declarations ∧
      (∀ name ∈ [ConLeche.propextName, ConLeche.choiceName, ConLeche.quotSoundName],
        ∃ p : Point, Declaration.point p ∈ h.declarations ∧ p.name = name ∧ p.value = .axiomDecl) ∧
      (∀ k : QuotientPackage.Part, ∃ q : QuotientEntry,
        Declaration.quotient q ∈ h.declarations ∧ q.part = k) ∧
      (∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) := by
  refine ⟨c2,⟨h2,history⟩,covered,standardAxiomsOnly,?_,?_,
    coveredSoundnessStandard V c2 ⟨h2,history⟩ covered standardAxiomsOnly⟩
  · intro name mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨PropextWitness.propext,.tail _ (.tail _ (.head _)),rfl,rfl⟩
    · exact ⟨ClassicalChoiceWitness.choice,.head _,rfl,rfl⟩
    · exact ⟨QuotientSoundWitness.sound,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),rfl,rfl⟩
  · let Q := QuotientHistoryExample.decl
    have old : QuotientHistoryExample.h4 <:+ ClassicalChoiceWitness.h2 := by
      exact ⟨[.point ClassicalChoiceWitness.choice,.family ClassicalChoiceWitness.block,.point PropextWitness.propext,
        .family PropextWitness.block,.point QuotientSoundWitness.sound],rfl⟩
    intro k
    cases k with
    | former => exact ⟨Q 3 .former,old.subset (.tail _ (.tail _ (.tail _ (.head _)))),rfl⟩
    | ctor => exact ⟨Q 4 .ctor,old.subset (.tail _ (.tail _ (.head _))),rfl⟩
    | lift => exact ⟨Q 5 .lift,old.subset (.tail _ (.head _)),rfl⟩
    | ind => exact ⟨Q 6 .ind,old.subset (.head _),rfl⟩

end VLean.TermAdmission
