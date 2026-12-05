import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Spec.Rules.Families.Recursive

set_option autoImplicit false
namespace VLean.Core.Families.Example.FunctionTreeAfter
open CoreSoundness
open Core.Recursive (baseFull)

def U := Level.param 0
def one := Level.succ .zero
def tag := Expr.const 0 []
def tree := Expr.const 4 []
def node := Expr.const 5 []
def recHead := Expr.const 6 [U]
def fieldType := Expr.pi tag tree
def motiveType := Expr.pi tree (.sort U)
def motive := Expr.fvar 0 motiveType
def field := Expr.fvar 2 fieldType
def after := Expr.fvar 3 tag
def arg := Expr.fvar 4 tag
def hypType := close true [arg] (.app motive (.app field arg))
def hyp := Expr.fvar 4 hypType
def minorType := close true [hyp,after,field] (.app motive (apps node [field,after]))
def minor := Expr.fvar 1 minorType
def pre := [motive,minor]
def major := Expr.fvar 2 tree
def recType := close true [major,minor,motive] (.app motive major)
def call := close false [arg] (.app (apps recHead pre) (.app field arg))
def reduct := apps minor [field,after,call]
def rhs := close false [after,field,minor,motive] reduct

def name := ConLeche.Name.str .anonymous "FunctionTreeAfter"
def ctor : Constructor := ⟨⟨5,name.str "node",.pi fieldType (.pi tag tree)⟩,2,rhs⟩
def member : Member := ⟨⟨4,name,.sort one⟩,0,[ctor],⟨6,name.str "rec",recType⟩,false⟩
def block : Block := ⟨0,0,[member],true,true⟩

private theorem strips {e : Expr} (head : ∀ f a, e ≠ .app f a) : Strips (fun _ => none) e e :=
  .keep (.spine_head _ head) (fun _ _ _ => by simp)

local macro "closeTree" : tactic => `(tactic|
  simp [closable,agrees,close,bind,apps,pre,major,minor,minorType,motive,motiveType,
    field,fieldType,arg,after,hyp,hypType,tree,node,tag,recHead,call,reduct,recursiveFamily,block,member,universes,Expr.lbr,Expr.fvb])

private theorem fieldOpen {Γ : Context} :
    Opens (fun _ => none) Γ false 0 fieldType [arg] [tag] tree := by
  refine .pi (.inl rfl) (fun _ => strips (fun _ _ h => by contradiction)) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,tag,Expr.lbr,Expr.fvb]) rfl
    (plugCorrect _ rfl _ 0 (by decide)) (.nil _ rfl)

private theorem targetApp : IndApp tree [recursiveFamily block member] 0 [] [] 0 :=
  .ind_app _ _ _ _ _ _ _ _ _ (.spine_head _ (fun _ _ h => by contradiction))
    (.get_last [] _ _ rfl) (.ind_args_base _ _) rfl

private theorem fieldView {Γ : Context} :
    RecursiveFieldView (fun _ => none) Γ block member []
      (max (arrayFvb [field,after]) (arrayFvb pre)) fieldType tree [arg] [tag] tree := by
  refine ⟨.occurs_pi _ _ _ false true ?_ ?_,.uniform_pi _ _ _ _ _ ?_ ?_,
    .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _),fieldOpen,
    .inl rfl,?_⟩
  · exact .occurs_const _ _ _ false (.ind_member_snoc _ _ _ [] false (.ind_member_nil _))
  · exact .occurs_const _ _ _ true (.ind_member_snoc _ _ _ [] false (.ind_member_nil _))
  · exact .uniform_plain _ _ _ _ (.occurs_const _ _ _ false
      (.ind_member_snoc _ _ _ [] false (.ind_member_nil _)))
  · exact .uniform_target _ _ _ _ 0 targetApp
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact .occurs_const _ _ _ false (.ind_member_snoc _ _ _ [] false (.ind_member_nil _))

private theorem fieldFold {Γ : Context} :
    RecursiveFields (fun _ => none) Γ block member [] (max (arrayFvb [field,after]) (arrayFvb pre))
      motive (apps recHead pre) [field,after] [fieldType,tag] [hyp] [call]
        [closeArguments [arg] [tag] tree,tag] [field] true := by
  refine .plain [field] [fieldType] [hyp] [call] [closeArguments [arg] [tag] tree] [field]
    after tag true ?_ ?_
  · refine .recursive [] [] [] [] [] [] [arg] [tag] [] field fieldType tree tree hypType call 4 false .nil ?_ rfl targetApp ?_ ?_
    · exact fieldView
    · exact closePis [arg] _ (by closeTree)
    · exact closeLams [arg] _ (by closeTree)
  · exact .occurs_const _ _ _ false (.ind_member_snoc _ _ _ [] false (.ind_member_nil _))

private abbrev ΓF (Γ : Context) (roles : Roles) := withTypes Γ block roles block.formers
private abbrev ΓR (Γ : Context) (roles : Roles) := withTypes Γ block roles block.entries

variable {Γ : Context} {roles : Roles}

private theorem checkedConst {G : Context} {k : Nat} {t : Expr} (hit : G.1.constType k 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (cl : t.lbr = 0) :
    Core.Check G.1 G.2 (.const k []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,cl⟩)

private theorem motiveAt {G : Context} {x : Expr} (check : Core.Check G.1 G.2 x tree) (cl : x.lbr = 0) :
    Core.Check G.1 G.2 (.app motive x) (.sort U) :=
  appCheck (Γ := G) (B := .sort U) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) check cl (by decide)
    ⟨by simp [Expr.lbr,motive,motiveType,tree,cl],rfl⟩

private theorem fieldAt {G : Context} (x : Expr) (check : Core.Check G.1 G.2 x tag) (cl : x.lbr = 0) :
    Core.Check G.1 G.2 (.app field x) tree :=
  appCheck (Γ := G) (B := tree) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) check cl (by decide)
    ⟨by simp [Expr.lbr,field,fieldType,tag,tree,cl],rfl⟩

private theorem checkPiAt {G : Context} {d : Nat} {D B : Expr} {i j k : Level}
    (dom : Core.Check G.1 G.2 D (.sort i)) (cod : Core.Check G.1 G.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi D (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d D] 0 (bind d 0 B) = B)
    (cl : (Expr.pi D (bind d 0 B)).lbr = 0) : Core.Check G.1 G.2 (.pi D (bind d 0 B)) (.sort k) := by
  have opened := plugCorrect [.fvar d D] rfl (bind d 0 B) 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

private theorem stageStored (e : Entry) (mem : e ∈ block.entries) :
    (ΓR Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem treeR : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 tree (.sort one) :=
  checkedConst (stageStored ⟨member.former,.former 0,0⟩ (.head _)) rfl rfl rfl

private theorem nodeR : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 node (.pi fieldType (.pi tag tree)) :=
  checkedConst (stageStored ⟨ctor.toConstant,.ctor 0 0,0⟩ (.tail _ (.head _))) rfl rfl rfl

private def afterMajor := close true [major] (.app motive major)
private def afterMinor := close true [minor] afterMajor
private def afterHyp := close true [hyp] (.app motive (apps node [field,after]))

private theorem recFormed (tagType : Γ.1.constType 0 0 (.sort one) 0) :
    ∃ u, Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 recType (.sort u) := by
  let G := ΓR Γ roles
  have tagC : Core.Check G.1 G.2 tag (.sort one) := checkedConst (.inl tagType) rfl rfl rfl
  have fieldC : Core.Check G.1 G.2 fieldType (.sort one) := piCheck (Γ := G) tagC treeR (.limax_same _) rfl
  have fieldVar : Core.Check G.1 G.2 field fieldType := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have argC : Core.Check G.1 G.2 arg tag := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have fa : Core.Check G.1 G.2 (.app motive (.app field arg)) (.sort U) := motiveAt (fieldAt arg argC rfl) rfl
  have hypC : Core.Check G.1 G.2 hypType (.sort U) :=
    checkPiAt (G := G) (d := 4) tagC fa (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have nodeC : Core.Check G.1 G.2 (apps node [field,after]) tree :=
    appCheck (Γ := G) (B := tree)
      (appCheck (Γ := G) (B := .pi tag tree) nodeR fieldVar rfl (by decide) ⟨rfl,rfl⟩)
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have resultC : Core.Check G.1 G.2 (.app motive (apps node [field,after])) (.sort U) := motiveAt nodeC rfl
  have afterH : Core.Check G.1 G.2 afterHyp (.sort U) :=
    checkPiAt (G := G) (d := 4) hypC resultC (.limax_same _) (by decide) (by decide) rfl rfl
  have afterA : Core.Check G.1 G.2 (close true [after] afterHyp) (.sort U) :=
    checkPiAt (G := G) (d := 3) tagC afterH (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have minorC : Core.Check G.1 G.2 minorType (.sort U) :=
    checkPiAt (G := G) (d := 2) fieldC afterA (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have endC : Core.Check G.1 G.2 (.app motive major) (.sort U) :=
    motiveAt (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
  have majorC : Core.Check G.1 G.2 afterMajor (.sort U) :=
    checkPiAt (G := G) (d := 2) treeR endC (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have minorPi : Core.Check G.1 G.2 afterMinor (.sort U) :=
    checkPiAt (G := G) (d := 1) minorC majorC (.limax_same _) (by decide) (by decide) rfl rfl
  have motC : Core.Check G.1 G.2 motiveType (.sort (.max one (.succ U))) :=
    piCheck (Γ := G) treeR (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  exact ⟨_,checkPiAt (G := G) (d := 0) motC minorPi (by familyImaxFact) (by decide) (by decide) rfl rfl⟩

local macro "treeLevels" : tactic => `(tactic|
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
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 (apps recHead pre) (.pi tree (.app motive (.bvar 0))) := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 recHead recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (stageStored ⟨member.recursor,.recursor 0,1⟩ (.tail _ (.tail _ (.head _))))
      (by treeLevels) ⟨rfl,rfl⟩)
  have f := appInfer (Γ := G) (x := motive) r rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := minor) f rfl (by decide) ⟨rfl,rfl⟩

private def bodyTail := apps (.bvar 2)
  [.bvar 1,.bvar 0,.lam tag (apps recHead [.bvar 4,.bvar 3,.app (.bvar 2) (.bvar 0)])]

private theorem equation : IndexedEquation (ΓR Γ roles) 1 pre [field,after] [] recHead (apps node [field,after]) rhs := by
  refine ⟨rhs,bodyTail,reduct,.app motive (apps node [field,after]),.app motive (apps node [field,after]),
    ?_,?_,?_,?_,?_,.inl rfl⟩
  · treeLevels
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl bodyTail 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := tree) (B := .app motive (.bvar 0))
      recApplied rfl (by decide) ⟨rfl,rfl⟩
  · let G := ΓR Γ roles
    have m : Core.Infer G.1 G.2 minor minorType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
    have f := appInfer (Γ := G) (x := field) m rfl (by decide) ⟨rfl,rfl⟩
    have g := appInfer (Γ := G) (x := after) f rfl (by decide) ⟨rfl,rfl⟩
    exact appInfer (Γ := G) (x := call) g rfl (by decide) ⟨rfl,rfl⟩

private theorem treeF : Core.Check (ΓF Γ roles).1 (ΓF Γ roles).2 tree (.sort one) :=
  checkedConst (.inr ⟨⟨member.former,.former 0,0⟩,.head _,rfl,rfl,rfl⟩) rfl rfl rfl

private theorem constructorCertificate (tagType : Γ.1.constType 0 0 (.sort one) 0) :
    RecursiveConstructor (fun _ => none) (ΓF Γ roles) (ΓR Γ roles) block member ctor [] pre
      motive minor one false true := by
  let G := ΓF Γ roles
  have tagC : Core.Check G.1 G.2 tag (.sort one) := checkedConst (.inl tagType) rfl rfl rfl
  have fieldC : Core.Check G.1 G.2 fieldType (.sort one) :=
    piCheck (Γ := G) tagC treeF (.limax_same _) rfl
  have ctorC : Core.Check G.1 G.2 ctor.type (.sort one) :=
    piCheck (Γ := G) fieldC (piCheck (Γ := G) tagC treeF (.limax_same _) rfl) (.limax_same _) rfl
  refine ⟨⟨one,_,ctorC,.inl rfl⟩,ctor.type,[field,after],[],[fieldType,tag],[],[hyp],[call],[closeArguments [arg] [tag] tree,tag],[field],1,minorType,[one,one],
    ⟨.linst_skip _ _ rfl rfl,?_,rfl,rfl,rfl,?_,?_,by simp,by simp⟩,
    ⟨rfl,?_,?_⟩,fieldFold,?_,⟨rfl,?_,?_,?_⟩,equation⟩
  · refine .pi (.inl rfl) (fun _ => strips (fun _ _ h => by contradiction)) (.inl rfl) (.inl rfl)
      ⟨by decide,by decide⟩ (by simp [Core.TermScoped,fieldType,tag,tree,Expr.fvb,Expr.lbr]) rfl
      (plugCorrect _ rfl _ 0 (by decide)) ?_
    refine .pi (.inl rfl) (fun _ => strips (fun _ _ h => by contradiction)) (.inl rfl) (.inl rfl)
      ⟨by decide,by decide⟩ (by simp [Core.TermScoped,tag,Expr.fvb,Expr.lbr]) rfl
      (plugCorrect _ rfl _ 0 (by decide)) (.nil _ rfl)
  · exact .locals_after_snoc [field] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
  · exact .locals_after_snoc [field] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
  · intro i a l ha hl
    cases i with
    | zero =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hl
      refine ⟨⟨_,fieldC,.inl rfl⟩,.inr (.geq_eq one one one ?_ ?_)⟩ <;>
        exact .lnorm_atom _ _ 1 (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h))) (.inl rfl)
    | succ i =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hl
        refine ⟨⟨_,tagC,.inl rfl⟩,.inr (.geq_eq one one one ?_ ?_)⟩ <;>
          exact .lnorm_atom _ _ 1 (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h))) (.inl rfl)
      | succ i => simp at ha
  · simp only [Bool.false_eq_true,false_iff]
    intro all
    have no := all 0 field one rfl rfl
    simp [one,Level.isZero] at no
  · constructor
    · intro i j depth T D hi hr before hj
      have ilt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      have jlt : j < 2 := (List.getElem?_eq_some_iff.mp hj).1
      have zi : i = 0 := by omega
      have oj : j = 1 := by omega
      subst i; subst j
      obtain rfl := Option.some.inj hj
      rfl
    · simp
  · exact .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
  · exact closePis [hyp,after,field] _ (by closeTree)
  · exact closeLams [after,field,minor,motive] _ (by closeTree)

theorem certificate (tagType : Γ.1.constType 0 0 (.sort one) 0) :
    RecursiveMember roles (fun _ => none) (withColumns Γ block roles) block member := by
  refine ⟨rfl,rfl,⟨.succ one,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩,
    .occurs_leaf _ _ rfl,one,one,[],[],[],[],[minor],0,2,.sort one,.sort one,motiveType,
    [false],[true],⟨rfl,rfl,rfl,.linst_skip _ _ rfl rfl,.nil _ rfl,by simp,.inl rfl,.inl rfl⟩,
    ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,?_,⟨?_,.close_pi_nil _ rfl,?_,recFormed tagType⟩⟩
  · intro i c x erased recursive hc hx he hr
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact constructorCertificate tagType
    | succ i => simp [member] at hc
  · exact .locals_after_snoc pre _ _ _ (by decide) (by decide)
      (.locals_after_snoc [motive] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))
  · exact closePis [major,minor,motive] _ (by closeTree)

end VLean.Core.Families.Example.FunctionTreeAfter
