import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Spec.Rules.Families.Recursive
import Spec.TermAdmission.Reserved

/-! A binary tree admitted by the general recursive family rule: `leaf : T`
and `node : T → T → T`. The node constructor has two recursive fields, so its
minor premise receives two induction hypotheses and its equation two recursive
calls, in field order. Slots: 0 the former, 1 leaf, 2 node, 3 the recursor. -/

set_option autoImplicit false
namespace VLean.Core.Families.Example.BinaryTree
open CoreSoundness
open Core.Recursive (baseFull)

def U := Level.param 0
def one := Level.succ .zero
def T := Expr.const 0 []
def Lf := Expr.const 1 []
def Nd := Expr.const 2 []
def R := Expr.const 3 [U]
def nodeAt (a b : Expr) := apps Nd [a,b]
def nodeDeclType := Expr.pi T (.pi T T)
def motType := Expr.pi T (.sort U)
def motive := Expr.fvar 0 motType
def leafType := Expr.app motive Lf
def minorL := Expr.fvar 1 leafType
def left := Expr.fvar 3 T
def right := Expr.fvar 4 T
def ihl := Expr.fvar 5 (.app motive left)
def ihr := Expr.fvar 6 (.app motive right)
def nodeType := close true [ihr,ihl,right,left] (.app motive (nodeAt left right))
def minorN := Expr.fvar 2 nodeType
def prefixVars := [motive,minorL,minorN]
def major := Expr.fvar 3 T
def recType := close true [major,minorN,minorL,motive] (.app motive major)
def callL := Expr.app (apps R prefixVars) left
def callR := Expr.app (apps R prefixVars) right
def openedNode := apps minorN [left,right,callL,callR]
def leafBody := close false [minorN,minorL,motive] minorL
def nodeBody := close false [right,left,minorN,minorL,motive] openedNode

def root : ConLeche.Name := .str .anonymous "BinaryTree"
def leafCtor : Constructor := ⟨⟨1,root.str "leaf",T⟩,0,leafBody⟩
def nodeCtor : Constructor := ⟨⟨2,root.str "node",nodeDeclType⟩,2,nodeBody⟩
def member : Member := ⟨⟨0,root,.sort one⟩,0,[leafCtor,nodeCtor],⟨3,root.str "rec",recType⟩,false⟩
def block : Block := ⟨0,0,[member],true,true⟩

def formerEntry : Entry := ⟨member.former,.former 0,0⟩
def leafEntry : Entry := ⟨leafCtor.toConstant,.ctor 0 0,0⟩
def nodeEntry : Entry := ⟨nodeCtor.toConstant,.ctor 0 1,0⟩
def recEntry : Entry := ⟨member.recursor,.recursor 0,1⟩

theorem entries : block.entries = [formerEntry,leafEntry,nodeEntry,recEntry] := rfl

local macro "closeTree" : tactic => `(tactic|
  simp [closable,agrees,close,bind,apps,prefixVars,minorN,minorL,nodeType,leafType,motive,motType,
    major,left,right,ihl,ihr,T,Lf,Nd,R,U,nodeAt,callL,callR,openedNode,recursiveFamily,block,member,
    universes,Expr.fvb,Expr.lbr])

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

section Certificate
variable {Γ : Context} {roles : Roles} {ann : Nat → Option Nat}

abbrev ΓF (Γ : Context) (roles : Roles) := withTypes Γ block roles block.formers
abbrev ΓR (Γ : Context) (roles : Roles) := withTypes Γ block roles block.entries

private theorem checkedConst {G : Context} {k : Nat} {t : Expr} (hit : G.1.constType k 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (cl : t.lbr = 0) :
    Core.Check G.1 G.2 (.const k []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,cl⟩)

private theorem fvarChecked {G : Context} (d : Nat) (A : Expr) (lc : A.lbr = 0) :
    Core.Check G.1 G.2 (.fvar d A) A :=
  baseFull (.check_fvar _ _ ⟨rfl,lc⟩)

private theorem checkPiAt {G : Context} {d : Nat} {D B : Expr} {i j k : Level}
    (dom : Core.Check G.1 G.2 D (.sort i)) (cod : Core.Check G.1 G.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi D (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d D] 0 (bind d 0 B) = B)
    (cl : (Expr.pi D (bind d 0 B)).lbr = 0) : Core.Check G.1 G.2 (.pi D (bind d 0 B)) (.sort k) := by
  have opened := plugCorrect [.fvar d D] rfl (bind d 0 B) 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

private theorem stored {es : List Entry} (e : Entry) (mem : e ∈ es) :
    (withTypes Γ block roles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem treeF : Core.Check (ΓF Γ roles).1 (ΓF Γ roles).2 T (.sort one) :=
  checkedConst (stored (Γ := Γ) (roles := roles) formerEntry (.head _)) rfl rfl rfl
private theorem treeR : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 T (.sort one) :=
  checkedConst (stored (Γ := Γ) (roles := roles) formerEntry (.head _)) rfl rfl rfl
private theorem leafR : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 Lf T :=
  checkedConst (stored (Γ := Γ) (roles := roles) leafEntry (.tail _ (.head _))) rfl rfl rfl
private theorem nodeR : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 Nd nodeDeclType :=
  checkedConst (stored (Γ := Γ) (roles := roles) nodeEntry (.tail _ (.tail _ (.head _)))) rfl rfl rfl

private theorem nodeChecked {G : Context} (nd : Core.Check G.1 G.2 Nd nodeDeclType) {a b : Expr}
    (ca : Core.Check G.1 G.2 a T) (cb : Core.Check G.1 G.2 b T) (la : a.lbr = 0) (lb : b.lbr = 0) :
    Core.Check G.1 G.2 (nodeAt a b) T := by
  have f := appCheck (Γ := G) (B := .pi T T) nd ca la (by decide) ⟨by simp [Expr.lbr,Nd,la],rfl⟩
  exact appCheck (Γ := G) (B := T) f cb lb (by decide) ⟨by simp [Expr.lbr,Nd,la,lb],rfl⟩

private theorem motiveAt {G : Context} {x : Expr} (check : Core.Check G.1 G.2 x T) (cl : x.lbr = 0) :
    Core.Check G.1 G.2 (.app motive x) (.sort U) :=
  appCheck (Γ := G) (B := .sort U) (fvarChecked 0 motType rfl) check cl (by decide)
    ⟨by simp [Expr.lbr,motive,motType,T,cl],rfl⟩

private def afterIhl := close true [ihr] (.app motive (nodeAt left right))
private def afterRight := close true [ihr,ihl] (.app motive (nodeAt left right))
private def afterMajor := close true [major] (.app motive major)
private def afterMinorN := close true [minorN] afterMajor
private def afterMinorL := close true [minorL] afterMinorN

private theorem recFormed : ∃ u, Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 recType (.sort u) := by
  let G := ΓR Γ roles
  have cl : Core.Check G.1 G.2 left T := fvarChecked 3 T rfl
  have cr : Core.Check G.1 G.2 right T := fvarChecked 4 T rfl
  have res : Core.Check G.1 G.2 (.app motive (nodeAt left right)) (.sort U) :=
    motiveAt (nodeChecked nodeR cl cr rfl rfl) rfl
  have h2 : Core.Check G.1 G.2 afterIhl (.sort U) :=
    checkPiAt (G := G) (d := 6) (motiveAt cr rfl) res (.limax_same _) (by decide) (by decide) rfl rfl
  have h1 : Core.Check G.1 G.2 afterRight (.sort U) :=
    checkPiAt (G := G) (d := 5) (motiveAt cl rfl) h2 (.limax_same _) (by decide) (by decide) rfl rfl
  have f2 : Core.Check G.1 G.2 (close true [ihr,ihl,right] (.app motive (nodeAt left right))) (.sort U) :=
    checkPiAt (G := G) (d := 4) treeR h1 (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have nt : Core.Check G.1 G.2 nodeType (.sort U) :=
    checkPiAt (G := G) (d := 3) treeR f2 (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have lt : Core.Check G.1 G.2 leafType (.sort U) := motiveAt leafR rfl
  have endC : Core.Check G.1 G.2 (.app motive major) (.sort U) := motiveAt (fvarChecked 3 T rfl) rfl
  have e1 : Core.Check G.1 G.2 afterMajor (.sort U) :=
    checkPiAt (G := G) (d := 3) treeR endC (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have e2 : Core.Check G.1 G.2 afterMinorN (.sort U) :=
    checkPiAt (G := G) (d := 2) nt e1 (.limax_same _) (by decide) (by decide) rfl rfl
  have e3 : Core.Check G.1 G.2 afterMinorL (.sort U) :=
    checkPiAt (G := G) (d := 1) lt e2 (.limax_same _) (by decide) (by decide) rfl rfl
  have motC : Core.Check G.1 G.2 motType (.sort (.max one (.succ U))) :=
    piCheck (Γ := G) treeR (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  exact ⟨_,checkPiAt (G := G) (d := 0) motC e3 (by familyImaxFact) (by decide) (by decide) rfl rfl⟩

private theorem recApplied :
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 (apps R prefixVars) (.pi T (.app motive (.bvar 0))) := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 R recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (stored (Γ := Γ) (roles := roles) recEntry (.tail _ (.tail _ (.tail _ (.head _)))))
      (by treeLevels) ⟨rfl,rfl⟩)
  have f := appInfer (Γ := G) (x := motive) r rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := G) (x := minorL) f rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := minorN) g rfl (by decide) ⟨rfl,rfl⟩

private theorem leafEquation :
    IndexedEquation (ΓR Γ roles) 1 prefixVars [] [] R Lf leafBody := by
  constructor
  refine ⟨leafBody,.bvar 1,minorL,leafType,leafType,?_,?_,?_,?_,?_,.inl rfl⟩
  · treeLevels
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect prefixVars.reverse rfl (.bvar 1) 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := T) (B := .app motive (.bvar 0))
      recApplied rfl (by decide) ⟨rfl,rfl⟩
  · exact baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)

private def nodeTail : Expr := apps (.bvar 2)
  [.bvar 1,.bvar 0,apps R [.bvar 4,.bvar 3,.bvar 2,.bvar 1],apps R [.bvar 4,.bvar 3,.bvar 2,.bvar 0]]

private def mNode := Expr.app motive (nodeAt left right)

private theorem inferNode :
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 openedNode mNode := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 minorN nodeType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := left) r rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := right) a rfl (by decide) ⟨rfl,rfl⟩
  have c := appInfer (Γ := G) (x := callL) b rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := callR) c rfl (by decide) ⟨rfl,rfl⟩

private theorem nodeEquation :
    IndexedEquation (ΓR Γ roles) 1 prefixVars [left,right] [] R (nodeAt left right) nodeBody := by
  constructor
  refine ⟨nodeBody,nodeTail,openedNode,mNode,mNode,?_,?_,?_,?_,inferNode,.inl rfl⟩
  · treeLevels
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl nodeTail 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := T) (B := .app motive (.bvar 0))
      recApplied rfl (by decide) ⟨rfl,rfl⟩

theorem stripT (h0 : ann 0 = none) : Strips ann T T :=
  .keep (.spine_head _ (fun _ _ eq => nomatch eq)) (fun c us eq => by
    cases eq; simp [h0])

private theorem treeOccurs : Occurs T [recursiveFamily block member] true :=
  .occurs_const 0 [] _ true (.ind_member_snoc 0 0 [] [] false (.ind_member_nil _))

private theorem treeApp : IndApp T [recursiveFamily block member] 0 [] [] 0 :=
  .ind_app _ _ _ _ _ _ _ _ _ (.spine_head _ (fun _ _ h => nomatch h))
    (.get_last [] _ _ rfl) (.ind_args_base _ _) rfl

private theorem treeView {G : Context} {minDepth : Nat} :
    RecursiveFieldView ann G block member [] minDepth T T [] [] T :=
  ⟨treeOccurs,.uniform_target _ _ _ _ 0 treeApp,.locals_after_nil _,.nil _ rfl,.inl rfl,by simp⟩

private theorem nodeFields :
    RecursiveFields ann (ΓF Γ roles) block member [] (max (arrayFvb [left,right]) (arrayFvb prefixVars))
      motive (apps R prefixVars) [left,right] [T,T] [ihl,ihr] [callL,callR] [T,T] [left,right] true := by
  refine .recursive [left] [T] [ihl] [callL] [T] [left] [] [] [] right T T T (.app motive right) callR 6 true
    ?_ treeView rfl treeApp (.close_pi_nil _ rfl) (.close_lam_nil _ rfl)
  exact .recursive [] [] [] [] [] [] [] [] [] left T T T (.app motive left) callL 5 false
    .nil treeView rfl treeApp (.close_pi_nil _ rfl) (.close_lam_nil _ rfl)

private theorem oneNorm : LNorm one one :=
  .lnorm_atom _ _ _ (.loffset_succ _ _ _ (.loffset_base _ (fun _ h => nomatch h))) (.inl rfl)

local macro "openTreeBinder" : tactic => `(tactic|
  refine .pi (.inl rfl) ?_ (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
      (by simp [Core.TermScoped,T,Expr.fvb,Expr.lbr]) rfl (plugCorrect _ rfl _ 0 (by decide)) ?_)

private theorem openNode (h0 : ann 0 = none) :
    Opens ann (ΓF Γ roles) true 0 nodeDeclType [left,right] [T,T] T := by
  openTreeBinder
  · intro _; exact stripT h0
  · openTreeBinder
    · intro _; exact stripT h0
    · exact .nil _ rfl

private theorem leafCert :
    RecursiveConstructor ann (ΓF Γ roles) (ΓR Γ roles) block member leafCtor [] prefixVars
      motive minorL one true false := by
  refine ⟨⟨one,_,treeF,.inl rfl⟩,T,[],[],[],[],[],[],[],[],1,leafType,[],
    ⟨.linst_skip _ _ rfl rfl,.nil _ rfl,rfl,rfl,rfl,.locals_after_nil _,.locals_after_nil _,by simp,by simp⟩,
    ⟨rfl,by simp,by simp⟩,.nil,by simp [RecursiveSeparation],
    ⟨rfl,.locals_after_nil _,.close_pi_nil _ rfl,?_⟩,leafEquation⟩
  exact closeLams [minorN,minorL,motive] _ (by closeTree)

private theorem nodeCert (h0 : ann 0 = none) :
    RecursiveConstructor ann (ΓF Γ roles) (ΓR Γ roles) block member nodeCtor [] prefixVars
      motive minorN one false true := by
  let G := ΓF Γ roles
  have ctorC : Core.Check G.1 G.2 nodeDeclType (.sort one) :=
    piCheck (Γ := G) treeF (piCheck (Γ := G) treeF treeF (.limax_same _) rfl) (.limax_same _) rfl
  refine ⟨⟨one,_,ctorC,.inl rfl⟩,nodeDeclType,[left,right],[],[T,T],[],[ihl,ihr],[callL,callR],[T,T],
    [left,right],2,nodeType,[one,one],
    ⟨.linst_skip _ _ rfl rfl,openNode h0,rfl,rfl,rfl,?_,?_,by simp,by simp⟩,
    ⟨rfl,?_,?_⟩,nodeFields,?_,⟨rfl,?_,?_,?_⟩,nodeEquation⟩
  · exact .locals_after_snoc [left] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
  · exact .locals_after_snoc [left] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
  · intro i a l ha hl
    have field : a = T ∧ l = one := by
      rcases i with _ | _ | i <;> simp at ha hl <;> exact ⟨ha.symm,hl.symm⟩
    obtain ⟨rfl,rfl⟩ := field
    exact ⟨⟨_,treeF,.inl rfl⟩,.inr (.geq_eq _ _ _ oneNorm oneNorm)⟩
  · simp only [Bool.false_eq_true,false_iff]
    intro all
    have no := all 0 left one rfl rfl
    simp [one,Level.isZero,left] at no
  · constructor
    · intro i j depth A D _ _ _ hj
      have walked : D = T := by
        rcases j with _ | _ | j <;> simp at hj <;> exact hj.symm
      subst walked
      rfl
    · simp
  · exact .locals_after_snoc [ihl] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
  · exact closePis [ihr,ihl,right,left] _ (by closeTree)
  · exact closeLams [right,left,minorN,minorL,motive] _ (by closeTree)

theorem certificate (h0 : ann 0 = none) :
    RecursiveMember roles ann (withColumns Γ block roles) block member := by
  refine ⟨rfl,rfl,⟨.succ one,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩,
    .occurs_leaf _ _ rfl,one,one,[],[],[],[],[minorL,minorN],0,3,.sort one,.sort one,motType,
    [true,false],[false,true],⟨rfl,rfl,rfl,.linst_skip _ _ rfl rfl,.nil _ rfl,by simp,.inl rfl,.inl rfl⟩,
    ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,?_,⟨?_,.close_pi_nil _ rfl,?_,recFormed⟩⟩
  · intro i c x erased recursive hc hx he hr
    match i, hc, hx, he, hr with
    | 0, hc, hx, he, hr =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact leafCert
    | 1, hc, hx, he, hr =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact nodeCert h0
  · exact .locals_after_snoc prefixVars _ _ _ (by decide) (by decide)
      (.locals_after_snoc [motive,minorL] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [motive] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))
  · exact closePis [major,minorN,minorL,motive] _ (by closeTree)

end Certificate

theorem typeBounds : ∀ e ∈ block.entries, Closed e.universes e.constant.type := by
  intro e he
  rw [entries] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩

theorem ruleBounds : ∀ c ∈ member.ctors, Closed 1 c.rhs := by
  intro c hc
  change c ∈ [leafCtor,nodeCtor] at hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩

theorem familyStep {Γ : Context} {roles : Roles} {ann : Nat → Option Nat} (h0 : ann 0 = none) :
    FamilyStep roles ann Γ block (published roles Γ block) :=
  .recursive member (certificate h0) (by decide) (by decide) rfl typeBounds ruleBounds

end VLean.Core.Families.Example.BinaryTree
