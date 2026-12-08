import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Spec.Rules.Families.Recursive
import Proof.Families.NestedRejectionWNatBlocks

/-!
The ordinary recursive family `W (α β : Type) | mk : (β → W α β) → W α β` satisfies the recursive
member certificate in any context typing nothing at its slots 4–6: two shared parameters and one
function field whose codomain is the recursive occurrence.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRejection.WFamily
open VLean.Core VLean.Core.Families VLean.Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)

def U := Level.param 0
def S1 : Expr := .sort one
def α : Expr := .fvar 0 S1
def β : Expr := .fvar 1 S1
def Wab : Expr := apps wE [α, β]
def motiveType : Expr := .pi Wab (.sort U)
def motive : Expr := .fvar 2 motiveType
def fieldType : Expr := .pi β Wab
def field : Expr := .fvar 4 fieldType
def arg : Expr := .fvar 5 β
def hypType : Expr := close true [arg] (.app motive (.app field arg))
def hyp : Expr := .fvar 5 hypType
def mkApp : Expr := apps wmkE [α, β, field]
def minorType : Expr := close true [hyp, field] (.app motive mkApp)
def minor : Expr := .fvar 3 minorType
def pre : List Expr := [α, β, motive, minor]
def major : Expr := .fvar 4 Wab
def recHead : Expr := .const 6 [U]
def call : Expr := close false [arg] (.app (apps recHead pre) (.app field arg))
def reduct : Expr := apps minor [field, call]

theorem recType_eq : close true [major, minor, motive, β, α] (.app motive major) = wRecType := rfl
theorem rhs_eq : close false [field, minor, motive, β, α] reduct = wRhs := rfl

private theorem strips {ann : Nat → Option Nat} {e : Expr} (head : ∀ f a, e ≠ .app f a)
    (notConst : ∀ c us, e ≠ .const c us) : Strips ann e e :=
  .keep (.spine_head _ head) (fun c us h => (notConst c us h).elim)

local macro "closeW" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,U,one,pre,major,minor,minorType,motive,motiveType,field,fieldType,arg,
    hyp,hypType,mkApp,Wab,α,β,S1,wE,wmkE,recHead,call,reduct,recursiveFamily,wBlock,wMember,universes,
    Expr.lbr,Expr.fvb])

private theorem wSpine : Spine Wab (.const 4 []) [α, β] :=
  .spine_app _ _ _ _ (.spine_app _ _ _ _ (.spine_head _ (fun _ _ h => by cases h)))

private theorem targetApp : IndApp Wab [recursiveFamily wBlock wMember] 0 [] [α, β] 0 :=
  .ind_app _ _ _ _ _ _ _ _ _ wSpine (.get_last [] _ _ rfl) (.ind_args_base _ _) rfl

private theorem wOccurs : Occurs Wab [recursiveFamily wBlock wMember] true :=
  .occurs_app _ _ _ true false
    (.occurs_app _ _ _ true false
      (.occurs_const _ _ _ true (.ind_member_snoc _ _ _ [] false (.ind_member_nil _)))
      (.occurs_leaf _ _ rfl))
    (.occurs_leaf _ _ rfl)

variable {ann : Nat → Option Nat}

private theorem fieldOpen {Γ : Context} : Opens ann Γ false 0 fieldType [arg] [β] Wab := by
  refine .pi (.inl rfl) (fun _ => strips (fun _ _ h => by cases h) (fun _ _ h => by cases h)) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,β,S1,Expr.lbr,Expr.fvb]) rfl
    (plugCorrect _ rfl _ 0 (by decide)) (.nil _ rfl)

private theorem fieldView {Γ : Context} :
    RecursiveFieldView ann Γ wBlock wMember [α, β]
      (max (arrayFvb [field]) (arrayFvb pre)) fieldType Wab [arg] [β] Wab := by
  refine ⟨.occurs_pi _ _ _ false true (.occurs_leaf _ _ rfl) wOccurs,
    .uniform_pi _ _ _ _ _ (.uniform_plain _ _ _ _ (.occurs_leaf _ _ rfl)) (.uniform_target _ _ _ _ 0 targetApp),
    .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _),fieldOpen,
    .inl rfl,?_⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact .occurs_leaf _ _ rfl

private theorem fieldFold {Γ : Context} :
    RecursiveFields ann Γ wBlock wMember [α, β] (max (arrayFvb [field]) (arrayFvb pre))
      motive (apps recHead pre) [field] [fieldType] [hyp] [call]
        [closeArguments [arg] [β] Wab] [field] true :=
  .recursive [] [] [] [] [] [] [arg] [β] [] field fieldType Wab Wab hypType call 5 false .nil fieldView rfl
    targetApp (closePis [arg] _ (by closeW)) (closeLams [arg] _ (by closeW))

private abbrev ΓF (Γ : Context) (roles : Roles) := withTypes Γ wBlock roles wBlock.formers
private abbrev ΓR (Γ : Context) (roles : Roles) := withTypes Γ wBlock roles wBlock.entries

variable {Γ : Context} {roles : Roles}

private theorem checkedConst {G : Context} {k : Nat} {t : Expr} (hit : G.1.constType k 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (cl : t.lbr = 0) :
    Core.Check G.1 G.2 (.const k []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,cl⟩)

private theorem checkPiAt {G : Context} {d : Nat} {D B : Expr} {i j k : Level}
    (dom : Core.Check G.1 G.2 D (.sort i)) (cod : Core.Check G.1 G.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi D (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d D] 0 (bind d 0 B) = B)
    (cl : (Expr.pi D (bind d 0 B)).lbr = 0) : Core.Check G.1 G.2 (.pi D (bind d 0 B)) (.sort k) := by
  have opened := plugCorrect [.fvar d D] rfl (bind d 0 B) 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

/-- `W α β : Type` in any stage typing `W` at its declared type. -/
private theorem checkW {G : Context} (stored : G.1.constType 4 0 wType 0) {a b : Expr}
    (ha : Core.Check G.1 G.2 a S1) (hb : Core.Check G.1 G.2 b S1) (la : a.lbr = 0) (lb : b.lbr = 0) :
    Core.Check G.1 G.2 (apps wE [a, b]) S1 := by
  have w : Core.Check G.1 G.2 wE wType := checkedConst stored rfl rfl rfl
  have wa := appCheck (Γ := G) (B := .pi S1 S1) w ha la (by decide) ⟨by simp [Expr.lbr,wE,la],rfl⟩
  exact appCheck (Γ := G) (B := S1) wa hb lb (by decide) ⟨by simp [Expr.lbr,wE,la,lb],rfl⟩

private theorem stageStored (e : Entry) (mem : e ∈ wBlock.entries) :
    (ΓR Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem wR : (ΓR Γ roles).1.constType 4 0 wType 0 := stageStored ⟨wMember.former,.former 0,0⟩ (.head _)
private theorem wF : (ΓF Γ roles).1.constType 4 0 wType 0 := .inr ⟨⟨wMember.former,.former 0,0⟩,.head _,rfl,rfl,rfl⟩

private theorem sortOneCheck {G : Context} : Core.Check G.1 G.2 S1 (.sort (.succ one)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

private theorem wmkR : (ΓR Γ roles).1.constType 5 0 wmkType 0 :=
  stageStored ⟨wmkCtor.toConstant,.ctor 0 0,0⟩ (.tail _ (.head _))

private theorem motiveAt {G : Context} {x : Expr} (check : Core.Check G.1 G.2 x Wab) (cl : x.lbr = 0) :
    Core.Check G.1 G.2 (.app motive x) (.sort U) :=
  appCheck (Γ := G) (B := .sort U) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) check cl (by decide)
    ⟨by simp [Expr.lbr,motive,motiveType,Wab,apps,α,β,S1,wE,cl],rfl⟩

private theorem fieldAt {G : Context} (x : Expr) (check : Core.Check G.1 G.2 x β) (cl : x.lbr = 0) :
    Core.Check G.1 G.2 (.app field x) Wab :=
  appCheck (Γ := G) (B := Wab) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) check cl (by decide)
    ⟨by simp [Expr.lbr,field,fieldType,Wab,apps,α,β,S1,wE,cl],rfl⟩

private theorem mkCheck {G : Context} (stored : G.1.constType 5 0 wmkType 0) (fieldC : Core.Check G.1 G.2 field fieldType) :
    Core.Check G.1 G.2 mkApp Wab := by
  have m : Core.Check G.1 G.2 wmkE wmkType := checkedConst stored rfl rfl rfl
  have a := appCheck (Γ := G) (x := α) (A := S1)
    (B := .pi S1 (.pi (.pi (.bvar 0) (apps wE [.bvar 2,.bvar 1])) (apps wE [.bvar 2,.bvar 1])))
    m (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have b := appCheck (Γ := G) (x := β) (A := S1)
    (B := .pi (.pi (.bvar 0) (apps wE [α,.bvar 1])) (apps wE [α,.bvar 1]))
    a (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := fieldType) (B := Wab) b fieldC rfl (by decide) ⟨rfl,rfl⟩

private def afterHyp := close true [hyp] (.app motive mkApp)
private def afterMajor := close true [major] (.app motive major)
private def afterMinor := close true [minor] afterMajor
private def afterMotive := close true [motive] afterMinor
private def afterBeta := close true [β] afterMotive

private theorem recFormed : ∃ u, Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 wRecType (.sort u) := by
  let G := ΓR Γ roles
  have S1C : Core.Check G.1 G.2 S1 (.sort (.succ one)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have αC : Core.Check G.1 G.2 α S1 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have βC : Core.Check G.1 G.2 β S1 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have WabC : Core.Check G.1 G.2 Wab S1 := checkW wR αC βC rfl rfl
  have motC : Core.Check G.1 G.2 motiveType (.sort (.max one (.succ U))) :=
    piCheck (Γ := G) WabC (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  have fieldC : Core.Check G.1 G.2 fieldType (.sort one) := piCheck (Γ := G) βC WabC (.limax_same _) rfl
  have fieldV : Core.Check G.1 G.2 field fieldType := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have argC : Core.Check G.1 G.2 arg β := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have fa : Core.Check G.1 G.2 (.app motive (.app field arg)) (.sort U) := motiveAt (fieldAt arg argC rfl) rfl
  have hypC : Core.Check G.1 G.2 hypType (.sort U) :=
    checkPiAt (G := G) (d := 5) βC fa (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have resultC : Core.Check G.1 G.2 (.app motive mkApp) (.sort U) := motiveAt (mkCheck wmkR fieldV) rfl
  have afterH : Core.Check G.1 G.2 afterHyp (.sort U) :=
    checkPiAt (G := G) (d := 5) hypC resultC (.limax_same _) (by decide) (by decide) rfl rfl
  have minorC : Core.Check G.1 G.2 minorType (.sort U) :=
    checkPiAt (G := G) (d := 4) fieldC afterH (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have endC : Core.Check G.1 G.2 (.app motive major) (.sort U) :=
    motiveAt (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
  have majorC : Core.Check G.1 G.2 afterMajor (.sort U) :=
    checkPiAt (G := G) (d := 4) WabC endC (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have minorPi : Core.Check G.1 G.2 afterMinor (.sort U) :=
    checkPiAt (G := G) (d := 3) minorC majorC (.limax_same _) (by decide) (by decide) rfl rfl
  have motPi : Core.Check G.1 G.2 afterMotive (.sort (.imax (.max one (.succ U)) U)) :=
    checkPiAt (G := G) (d := 2) motC minorPi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have betaPi : Core.Check G.1 G.2 afterBeta (.sort (.imax (.succ one) (.imax (.max one (.succ U)) U))) :=
    checkPiAt (G := G) (d := 1) S1C motPi (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_, checkPiAt (G := G) (d := 0) S1C betaPi (by familyImaxFact) (by decide) (by decide) rfl rfl⟩

local macro "wLevels" : tactic => `(tactic|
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

private theorem recApplied :
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 (apps recHead pre) (.pi Wab (.app motive (.bvar 0))) := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 recHead wRecType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (stageStored ⟨wMember.recursor,.recursor 0,1⟩ (.tail _ (.tail _ (.head _))))
      (by wLevels) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := α) r rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := β) a rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := G) (x := motive) b rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩

private def bodyTail : Expr := apps (.bvar 1)
  [.bvar 0,.lam (.bvar 3) (.app (apps recHead [.bvar 5,.bvar 4,.bvar 3,.bvar 2]) (.app (.bvar 1) (.bvar 0)))]

private theorem equation : IndexedEquation (ΓR Γ roles) 1 pre [field] [] recHead mkApp wRhs := by
  refine ⟨wRhs,bodyTail,reduct,.app motive mkApp,.app motive mkApp,?_,?_,?_,?_,?_,.inl rfl⟩
  · wLevels
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl bodyTail 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := Wab) (B := .app motive (.bvar 0))
      recApplied rfl (by decide) ⟨rfl,rfl⟩
  · let G := ΓR Γ roles
    have m : Core.Infer G.1 G.2 minor minorType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
    have f := appInfer (Γ := G) (x := field) m rfl (by decide) ⟨rfl,rfl⟩
    exact appInfer (Γ := G) (x := call) f rfl (by decide) ⟨rfl,rfl⟩

private theorem twoOne : LIMaxS (.succ one) one (.succ one) := by
  have off : LOffset .zero .zero 0 := .loffset_base _ (by intro a h; cases h)
  exact .limax_pos _ _ _ rfl (.lmax_offset _ _ .zero 2 1
    (.loffset_succ _ _ _ (.loffset_succ _ _ _ off)) (.loffset_succ _ _ _ off))

private theorem formedCtor : ∃ u, HasSort (ΓF Γ roles) wmkType u := by
  let G := ΓF Γ roles
  have S1C : Core.Check G.1 G.2 S1 (.sort (.succ one)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have αC : Core.Check G.1 G.2 α S1 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have βC : Core.Check G.1 G.2 β S1 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have WabC : Core.Check G.1 G.2 Wab S1 := checkW wF αC βC rfl rfl
  have fieldC : Core.Check G.1 G.2 fieldType (.sort one) := piCheck (Γ := G) βC WabC (.limax_same _) rfl
  have inner : Core.Check G.1 G.2 (.pi fieldType Wab) (.sort one) :=
    piCheck (Γ := G) fieldC WabC (.limax_same _) rfl
  have mid : Core.Check G.1 G.2
      (.pi S1 (.pi (.pi (.bvar 0) (apps wE [α,.bvar 1])) (apps wE [α,.bvar 1]))) (.sort (.succ one)) :=
    piCheck (Γ := G) S1C inner twoOne rfl
  exact ⟨_,_,piCheck (Γ := G) S1C mid (.limax_same _) rfl,.inl rfl⟩

local macro "openW" : tactic => `(tactic|
  refine .pi (.inl rfl) ?_ (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    (by simp [Core.TermScoped,α,β,S1,Wab,apps,wE,fieldType,Expr.fvb,Expr.lbr]) rfl
    (plugCorrect _ rfl _ 0 (by decide)) ?_)

private theorem openCtor : Opens ann (ΓF Γ roles) true 2 wmkType [α, β, field] [S1, S1, fieldType]
    (apps (recursiveFamily wBlock wMember) ([α, β] ++ [])) := by
  openW
  · intro h; cases h
  · openW
    · intro h; cases h
    · openW
      · intro _; exact strips (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      · exact .nil _ rfl

private theorem openFormer : Opens ann (ΓF Γ roles) false 0 wType [α, β] [S1, S1] S1 := by
  openW
  · intro _; exact strips (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · openW
    · intro _; exact strips (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    · exact .nil _ rfl

private theorem normOne : LNorm one one :=
  .lnorm_atom _ _ 1 (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h))) (.inl rfl)

private theorem constructorCertificate :
    RecursiveConstructor ann (ΓF Γ roles) (ΓR Γ roles) wBlock wMember wmkCtor [α, β] pre
      motive minor one false true := by
  let G := ΓF Γ roles
  have αC : Core.Check G.1 G.2 α S1 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have βC : Core.Check G.1 G.2 β S1 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have WabC : Core.Check G.1 G.2 Wab S1 := checkW wF αC βC rfl rfl
  have fieldC : Core.Check G.1 G.2 fieldType (.sort one) := piCheck (Γ := G) βC WabC (.limax_same _) rfl
  refine ⟨formedCtor,wmkType,[field],[S1,S1],[fieldType],[],[hyp],[call],[closeArguments [arg] [β] Wab],[field],
    3,minorType,[one],
    ⟨.linst_skip _ _ rfl rfl,openCtor,rfl,rfl,rfl,?_,?_,?_,by simp⟩,
    ⟨rfl,?_,?_⟩,fieldFold,?_,⟨rfl,?_,?_,?_⟩,equation⟩
  · exact .locals_after_snoc [α,β] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [α] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))
  · exact .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
  · intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self] at ha
    subst ha; exact .occurs_leaf _ _ rfl
  · intro i a l ha hl
    cases i with
    | zero =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,fieldC,.inl rfl⟩,.inr (.geq_eq one one one normOne normOne)⟩
    | succ i => simp at ha
  · simp only [Bool.false_eq_true,false_iff]
    intro all
    have no := all 0 field one rfl rfl
    simp [one,Level.isZero] at no
  · constructor
    · intro i j depth T D hi hr before hj
      have ilt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      have jlt : j < 1 := (List.getElem?_eq_some_iff.mp hj).1
      omega
    · simp
  · exact .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
  · exact closePis [hyp,field] _ (by closeW)
  · exact closeLams [field,minor,motive,β,α] _ (by closeW)

theorem certificate :
    RecursiveMember roles ann (withColumns Γ wBlock roles) wBlock wMember := by
  let G := withColumns Γ wBlock roles
  have S1C : Core.Check G.1 G.2 S1 (.sort (.succ one)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have inner : Core.Check G.1 G.2 (.pi S1 S1) (.sort (.succ one)) := piCheck (Γ := G) S1C S1C (.limax_same _) rfl
  refine ⟨rfl,rfl,⟨_,_,piCheck (Γ := G) S1C inner (.limax_same _) rfl,.inl rfl⟩,
    .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
      (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)),
    one,one,[α,β],[],[S1,S1],[],[minor],2,4,wType,S1,motiveType,[false],[true],
    ⟨rfl,rfl,rfl,.linst_skip _ _ rfl rfl,openFormer,by simp,.inl rfl,.inl rfl⟩,
    ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,?_,⟨?_,.close_pi_nil _ rfl,?_,recFormed⟩⟩
  · intro i c x erased recursive hc hx he hr
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact constructorCertificate
    | succ i => simp [wMember] at hc
  · exact .locals_after_snoc pre _ _ _ (by decide) (by decide)
      (.locals_after_snoc [α,β,motive] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [α,β] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [α] _ _ _ (by decide) (by decide)
            (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))))
  · exact closePis [major,minor,motive,β,α] _ (by closeW)

end VLean.FamilySoundness.NestedRejection.WFamily
