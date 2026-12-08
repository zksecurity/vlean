/- The List certificate at the disjoint slots of the literal-export witness. -/
import Proof.Families.ExampleTyping
import Proof.TermAdmission.NatWitnessBitwise
import Proof.Families.ExampleLevels
import Spec.Rules.Families.Recursive
import Spec.TermAdmission.Reserved

set_option autoImplicit false
namespace VLean.Core.Families.Example.ListStringSlots
open CoreSoundness
open Core.Recursive (baseFull)

def v := Level.param 0
def u := Level.param 1
def l := Level.succ u
def T := Expr.sort (.succ u)
def A := Expr.fvar 0 T
def F := Expr.const 200 [u]
def N := Expr.const 209 [u]
def C := Expr.const 210 [u]
def R := Expr.const 218 [v,u]
def familyAt (x : Expr) := Expr.app F x
def nilAt (x : Expr) := Expr.app N x
def consAt (x a as : Expr) := apps C [x,a,as]
def L := familyAt A
def motType := Expr.pi L (.sort v)
def motive := Expr.fvar 1 motType
def nilType := Expr.app motive (nilAt A)
def minorN := Expr.fvar 2 nilType
def head := Expr.fvar 4 A
def tail := Expr.fvar 5 L
def ih := Expr.fvar 6 (.app motive tail)
def consType := close true [ih,tail,head] (.app motive (consAt A head tail))
def minorC := Expr.fvar 3 consType
def prefixVars := [A,motive,minorN,minorC]
def major := Expr.fvar 4 L
def recursorType := close true [major,minorC,minorN,motive,A] (.app motive major)
def call := Expr.app (apps R prefixVars) tail
def openedCons := apps minorC [head,tail,call]
def nilBody := close false [minorC,minorN,motive,A] minorN
def consBody := close false [tail,head,minorC,minorN,motive,A] openedCons

def formerType := Expr.pi (.sort (.succ v)) (.sort (.succ v))
def nilDeclType := Expr.pi (.sort (.succ v)) (.app (.const 200 [v]) (.bvar 0))
def consDeclType := Expr.pi (.sort (.succ v)) (.pi (.bvar 0)
  (.pi (.app (.const 200 [v]) (.bvar 1)) (.app (.const 200 [v]) (.bvar 2))))
-- The same block under any root spelling. Canonical List uses ConLeche.listName.
section Spelling
variable (root : ConLeche.Name)

def nilCtorAt : Constructor := ⟨⟨209,root.str "nil",nilDeclType⟩,0,nilBody⟩
def consCtorAt : Constructor := ⟨⟨210,root.str "cons",consDeclType⟩,2,consBody⟩
def memberAt : Member := ⟨⟨200,root,formerType⟩,0,[nilCtorAt root,consCtorAt root],
  ⟨218,root.str "rec",recursorType⟩,false⟩
def blockAt : Block := ⟨1,1,[memberAt root],true,true⟩

end Spelling

abbrev nilCtor : Constructor := nilCtorAt ConLeche.listName
abbrev consCtor : Constructor := consCtorAt ConLeche.listName
abbrev member : Member := memberAt ConLeche.listName
abbrev block : Block := blockAt ConLeche.listName

section Proofs
variable {root : ConLeche.Name}

private abbrev ΓF (root : ConLeche.Name) (Γ : Context) (roles : Roles) := withTypes Γ (blockAt root) roles (blockAt root).formers
private abbrev ΓR (root : ConLeche.Name) (Γ : Context) (roles : Roles) := withTypes Γ (blockAt root) roles (blockAt root).entries

variable {Γ : Context} {roles : Roles} {ann : Nat → Option Nat}

private theorem atomicStrip {e : Expr} (atom : occurrenceLeaf e = true) : Strips ann e e := by
  refine .keep (.spine_head e (fun f a eq => ?_)) (fun c us eq => ?_)
  · subst e; contradiction
  · subst e; contradiction

private theorem listSpine {x : Expr} : Spine (familyAt x) F [x] :=
  .spine_app _ _ _ _ (.spine_head _ (fun _ _ h => by change Expr.const 200 [u] = _ at h; contradiction))

private theorem listApp : IndApp L [recursiveFamily (blockAt root) (memberAt root)] 0 [u] [A] 0 :=
  .ind_app _ _ _ _ _ _ _ _ _ listSpine (.get_last [] _ _ rfl) (.ind_args_base _ _) rfl

private theorem listStrip (notWrapper : ann 200 ≠ some 1) : Strips ann L L := by
  refine .keep listSpine ?_
  intro c us eq
  have eq' : Expr.const 200 [u] = .const c us := eq
  obtain ⟨rfl,rfl⟩ := Expr.const.inj eq'
  exact notWrapper

private abbrev formerAt (w : Level) := Expr.pi (.sort (.succ w)) (.sort (.succ w))
private abbrev nilAtType (w : Level) := Expr.pi (.sort (.succ w)) (.app (.const 200 [w]) (.bvar 0))
private abbrev consAtType (w : Level) := Expr.pi (.sort (.succ w)) (.pi (.bvar 0)
  (.pi (.app (.const 200 [w]) (.bvar 1)) (.app (.const 200 [w]) (.bvar 2))))

local macro "listLevels" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_succ
  | apply LInstL.linstl_param
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

private theorem substFormer (w : Level) : LInstS formerType [w] (formerAt w) := by
  listLevels

private theorem substNil (w : Level) : LInstS nilDeclType [w] (nilAtType w) := by
  listLevels

private theorem substCons (w : Level) : LInstS consDeclType [w] (consAtType w) := by
  listLevels

private theorem formedFormer : ∃ w, HasSort Γ formerType w := by
  refine ⟨.succ (.succ v),_,?_,.inl rfl⟩
  exact piCheck (Γ := Γ) (A := .sort (.succ v)) (B := .sort (.succ v))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (.limax_same _) rfl

private theorem typeFormerStored : (ΓF root Γ roles).1.constType 200 1 formerType 0 :=
  .inr ⟨⟨(memberAt root).former,.former 0,1⟩,.head _,rfl,rfl,rfl⟩

private theorem checkFormer {G : Context} (stored : G.1.constType 200 1 formerType 0) (w : Level)
    {A : Expr} (check : Core.Check G.1 G.2 A (.sort (.succ w))) (sc : A.lbr = 0) :
    Core.Check G.1 G.2 (.app (.const 200 [w]) A) (.sort (.succ w)) :=
  appCheck (Γ := G) (B := .sort (.succ w))
    (baseFull (.check_const _ _ 0 _ _ _ rfl stored (substFormer w) ⟨rfl,rfl⟩)) check sc (Nat.zero_le _)
    ⟨by simpa [Expr.lbr] using sc,rfl⟩

private theorem outerLevel : LIMaxS (.succ (.succ v)) (.succ v) (.succ (.succ v)) := by
  have off : LOffset v v 0 := .loffset_base _ (by intro a h; cases h)
  exact .limax_pos _ _ _ rfl (.lmax_offset _ _ v 2 1
    (.loffset_succ _ _ _ (.loffset_succ _ _ _ off)) (.loffset_succ _ _ _ off))

private theorem formNil : HasSort (ΓF root Γ roles) nilDeclType (.succ (.succ v)) := by
  let G := ΓF root Γ roles
  have h : Core.Check G.1 G.2 (.fvar 0 (.sort (.succ v))) (.sort (.succ v)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  refine ⟨_,piCheck (Γ := G) (A := .sort (.succ v)) (B := .app (.const 200 [v]) (.bvar 0))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (checkFormer typeFormerStored v h rfl) outerLevel rfl,.inl rfl⟩

private theorem formCons : HasSort (ΓF root Γ roles) consDeclType (.succ (.succ v)) := by
  let G := ΓF root Γ roles
  let P := Expr.fvar 0 (.sort (.succ v))
  let F₀ := Expr.const 200 [v]
  have h : Core.Check G.1 G.2 P (.sort (.succ v)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f := checkFormer typeFormerStored v h rfl
  have dom : Core.Check G.1 G.2 (.pi (.app F₀ P) (.app F₀ P)) (.sort (.succ v)) :=
    piCheck (Γ := G) f f (.limax_same _) rfl
  have below : Core.Check G.1 G.2 (.pi P (.pi (.app F₀ P) (.app F₀ P))) (.sort (.succ v)) :=
    piCheck (Γ := G) h dom (.limax_same _) rfl
  refine ⟨_,piCheck (Γ := G) (A := .sort (.succ v))
    (B := .pi (.bvar 0) (.pi (.app F₀ (.bvar 1)) (.app F₀ (.bvar 2))))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) below outerLevel rfl,.inl rfl⟩

private theorem stageRStored (e : Entry) (mem : e ∈ (blockAt root).entries) :
    (ΓR root Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem stagedRFormer : (ΓR root Γ roles).1.constType 200 1 formerType 0 :=
  stageRStored ⟨(memberAt root).former,.former 0,1⟩ (.head _)

private theorem stagedRNil : (ΓR root Γ roles).1.constType 209 1 nilDeclType 0 :=
  stageRStored ⟨(nilCtorAt root).toConstant,.ctor 0 0,1⟩ (.tail _ (.head _))

private theorem stagedRCons : (ΓR root Γ roles).1.constType 210 1 consDeclType 0 :=
  stageRStored ⟨(consCtorAt root).toConstant,.ctor 0 1,1⟩ (.tail _ (.tail _ (.head _)))

private theorem checkedL : Core.Check (ΓR root Γ roles).1 (ΓR root Γ roles).2 L (.sort l) :=
  checkFormer stagedRFormer u (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl

private theorem checkedNil : Core.Check (ΓR root Γ roles).1 (ΓR root Γ roles).2 (nilAt A) L :=
  appCheck (Γ := ΓR root Γ roles) (B := .app F (.bvar 0))
    (baseFull (.check_const _ _ 0 _ _ _ rfl stagedRNil (substNil u) ⟨rfl,rfl⟩))
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩

private theorem checkedCons {h t : Expr}
    (hc : Core.Check (ΓR root Γ roles).1 (ΓR root Γ roles).2 h A)
    (tc : Core.Check (ΓR root Γ roles).1 (ΓR root Γ roles).2 t L)
    (clh : h.lbr = 0) (clt : t.lbr = 0) :
    Core.Check (ΓR root Γ roles).1 (ΓR root Γ roles).2 (consAt A h t) L := by
  let G := ΓR root Γ roles
  have c : Core.Check G.1 G.2 C (consAtType u) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl stagedRCons (substCons u) ⟨rfl,rfl⟩)
  have z : Core.Check G.1 G.2 (.app C A) (.pi A (.pi L L)) :=
    appCheck (Γ := G) (B := .pi (.bvar 0) (.pi (.app F (.bvar 1)) (.app F (.bvar 2)))) c
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have x : Core.Check G.1 G.2 (apps C [A,h]) (.pi L L) :=
    appCheck (Γ := G) (B := .pi L L) z hc clh (by decide)
      ⟨by simp [Expr.lbr,C,A,clh],rfl⟩
  exact appCheck (Γ := G) (B := L) x tc clt (by decide)
    ⟨by simp [apps,Expr.lbr,C,A,clh,clt],rfl⟩

private theorem checkedMotive {x : Expr} (hx : Core.Check (ΓR root Γ roles).1 (ΓR root Γ roles).2 x L)
    (clx : x.lbr = 0) :
    Core.Check (ΓR root Γ roles).1 (ΓR root Γ roles).2 (.app motive x) (.sort v) :=
  appCheck (Γ := ΓR root Γ roles) (B := .sort v)
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) hx clx (by decide)
    ⟨by simp [Expr.lbr,motive,motType,L,familyAt,F,A,T,clx],rfl⟩

private theorem checkPiAt {G : Context} {d : Nat} {D B : Expr} {i j k : Level}
    (dom : Core.Check G.1 G.2 D (.sort i)) (cod : Core.Check G.1 G.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi D (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d D] 0 (bind d 0 B) = B)
    (cl : (Expr.pi D (bind d 0 B)).lbr = 0) : Core.Check G.1 G.2 (.pi D (bind d 0 B)) (.sort k) := by
  have opened := plugCorrect [.fvar d D] rfl (bind d 0 B) 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

private def mCons := Expr.app motive (consAt A head tail)
private def mTail := Expr.app motive tail
private def underIh := close true [ih] mCons
private def underTail := close true [ih,tail] mCons
private def atMajor := Expr.app motive major
private def underMajor := close true [major] atMajor
private def underCons := close true [minorC] underMajor
private def underNil := close true [minorN] underCons
private def underMotive := close true [motive] underNil

local macro "listImax" : tactic => `(tactic|
  apply LIMaxS.limax_plain <;> first | rfl | (intro h; simp_all [l,u,v]) | familyDistinctFact)

private theorem sortRecursor : ∃ k, Core.Check (ΓR root Γ roles).1 (ΓR root Γ roles).2 recursorType (.sort k) := by
  let G := ΓR root Γ roles
  have a : Core.Check G.1 G.2 A T := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have st : Core.Check G.1 G.2 T (.sort (.succ l)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have h : Core.Check G.1 G.2 head A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have t : Core.Check G.1 G.2 tail L := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have Ls : Core.Check G.1 G.2 L (.sort l) := checkedL
  have t1 : Core.Check G.1 G.2 mTail (.sort v) := checkedMotive t rfl
  have t2 : Core.Check G.1 G.2 mCons (.sort v) := checkedMotive (checkedCons h t rfl rfl) rfl
  have ti : Core.Check G.1 G.2 underIh (.sort v) :=
    checkPiAt (G := G) (d := 6) t1 t2 (.limax_same _) (by decide) (by decide) rfl rfl
  let iTail := Level.imax l v
  let iCons := Level.imax l iTail
  let iUnderCons := Level.imax iCons iTail
  let iUnderNil := Level.imax v iUnderCons
  let iMot := Level.max l (.succ v)
  let iUnderMotive := Level.imax iMot iUnderNil
  have ct : Core.Check G.1 G.2 underTail (.sort iTail) :=
    checkPiAt (G := G) (d := 5) Ls ti (by listImax) (by decide) (by decide) rfl rfl
  have cs : Core.Check G.1 G.2 consType (.sort iCons) :=
    checkPiAt (G := G) (d := 4) a ct (by listImax) (by decide) (by decide) rfl rfl
  have z : Core.Check G.1 G.2 nilType (.sort v) := checkedMotive checkedNil rfl
  have m : Core.Check G.1 G.2 major L := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have m1 : Core.Check G.1 G.2 atMajor (.sort v) := checkedMotive m rfl
  have e1 : Core.Check G.1 G.2 underMajor (.sort iTail) :=
    checkPiAt (G := G) (d := 4) Ls m1 (by listImax) (by decide) (by decide) rfl rfl
  have e2 : Core.Check G.1 G.2 underCons (.sort iUnderCons) :=
    checkPiAt (G := G) (d := 3) cs e1 (by listImax) (by decide) (by decide) rfl rfl
  have e3 : Core.Check G.1 G.2 underNil (.sort iUnderNil) :=
    checkPiAt (G := G) (d := 2) z e2 (by listImax) (by decide) (by decide) rfl rfl
  have ms : Core.Check G.1 G.2 motType (.sort iMot) :=
    piCheck (Γ := G) Ls (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  have e4 : Core.Check G.1 G.2 underMotive (.sort iUnderMotive) :=
    checkPiAt (G := G) (d := 1) ms e3 (by listImax) (by decide) (by decide) rfl rfl
  exact ⟨.imax (.succ l) iUnderMotive,checkPiAt (G := G) (d := 0) st e4
    (by listImax) (by decide) (by decide) rfl rfl⟩

private theorem inferRecursor :
    Core.Infer (ΓR root Γ roles).1 (ΓR root Γ roles).2 (apps R prefixVars) (.pi L (.app motive (.bvar 0))) := by
  let G := ΓR root Γ roles
  have r : Core.Infer G.1 G.2 R recursorType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl
      (stageRStored ⟨(memberAt root).recursor,.recursor 0,2⟩ (.tail _ (.tail _ (.tail _ (.head _)))))
      (by listLevels) ⟨rfl,rfl⟩)
  have f := appInfer (Γ := G) (x := A) r rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := G) (x := motive) f rfl (by decide) ⟨rfl,rfl⟩
  have n := appInfer (Γ := G) (x := minorN) g rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := minorC) n rfl (by decide) ⟨rfl,rfl⟩

private theorem inferCons :
    Core.Infer (ΓR root Γ roles).1 (ΓR root Γ roles).2 openedCons mCons := by
  let G := ΓR root Γ roles
  have r : Core.Infer G.1 G.2 minorC consType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := head) r rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := tail) a rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := call) b rfl (by decide) ⟨rfl,rfl⟩

private theorem nilEquation :
    IndexedEquation (ΓR root Γ roles) 2 prefixVars [] [] R (nilAt A) nilBody := by
  constructor
  refine ⟨nilBody,.bvar 1,minorN,nilType,nilType,?_,?_,?_,?_,?_,.inl rfl⟩
  · listLevels
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect prefixVars.reverse rfl (.bvar 1) 0 (by decide)
  · exact appInfer (Γ := ΓR root Γ roles) (A := L) (B := .app motive (.bvar 0))
      inferRecursor rfl (by decide) ⟨rfl,rfl⟩
  · exact baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)

private def consTail : Expr := apps (.bvar 2)
  [.bvar 1,.bvar 0,apps R [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 0]]

private theorem consEquation :
    IndexedEquation (ΓR root Γ roles) 2 prefixVars [head,tail] [] R (consAt A head tail) consBody := by
  constructor
  refine ⟨consBody,consTail,openedCons,mCons,mCons,?_,?_,?_,?_,inferCons,.inl rfl⟩
  · listLevels
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl consTail 0 (by decide)
  · exact appInfer (Γ := ΓR root Γ roles) (A := L) (B := .app motive (.bvar 0))
      inferRecursor rfl (by decide) ⟨rfl,rfl⟩

private abbrev shiftedNil := nilAtType u
private abbrev shiftedCons := consAtType u

local macro "openListBinder" : tactic => `(tactic|
  refine .pi (.inl rfl) ?_ (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
      (by simp [Core.TermScoped,A,T,L,familyAt,F,Expr.fvb,Expr.lbr]) rfl (plugCorrect _ rfl _ 0 (by decide)) ?_)

private theorem openFormer : Opens ann (ΓF root Γ roles) false 0 (formerAt u) [A] [T] (.sort l) := by
  openListBinder
  · intro _; exact atomicStrip rfl
  · exact .nil _ rfl

private theorem openNil : Opens ann (ΓF root Γ roles) true 1 shiftedNil [A] [T] L := by
  openListBinder
  · simp
  · exact .nil _ rfl

private theorem openCons (notWrapper : ann 200 ≠ some 1) :
    Opens ann (ΓF root Γ roles) true 1 shiftedCons [A,head,tail] [T,A,L] L := by
  openListBinder
  · simp
  · openListBinder
    · intro _; exact atomicStrip rfl
    · openListBinder
      · intro _; exact listStrip notWrapper
      · exact .nil _ rfl

local macro "orderedListBinders" : tactic => `(tactic|
  repeat' first | exact .locals_after_nil _ |
    refine .locals_after_snoc _ _ _ _ (by decide) (by decide) ?_)

local macro "closeListBinders" : tactic => `(tactic|
  simp [closable,agrees,close,bind,apps,prefixVars,minorC,minorN,consType,nilType,motive,motType,
    major,head,tail,ih,A,T,L,familyAt,nilAt,consAt,F,N,C,R,call,openedCons,recursiveFamily,blockAt,memberAt,universes,u,Expr.fvb,Expr.lbr])

private theorem nilCert :
    RecursiveConstructor ann (ΓF root Γ roles) (ΓR root Γ roles) (blockAt root) (memberAt root) (nilCtorAt root) [A] prefixVars
      motive minorN l true false := by
  refine ⟨⟨.succ (.succ v),formNil⟩,shiftedNil,[],[T],[],[],[],[],[],[],2,nilType,[],
    ⟨by listLevels,openNil,rfl,rfl,rfl,?_,.locals_after_nil _,?_,?_⟩,
    ⟨rfl,?_,?_⟩,.nil,by simp [RecursiveSeparation],⟨rfl,.locals_after_nil _,.close_pi_nil _ rfl,?_⟩,nilEquation⟩
  · exact .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
  · intro a ha; obtain rfl := List.mem_singleton.mp ha; exact .occurs_leaf _ _ rfl
  · simp
  · simp
  · simp
  · exact closeLams [minorC,minorN,motive,A] _ (by closeListBinders)

private theorem normU : LNorm u u := .lnorm_atom _ _ 0 (.loffset_base _ (by intro a h; cases h))
  (.inr ⟨1,rfl⟩)
private theorem normL : LNorm l l := .lnorm_atom _ _ 1
  (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h))) (.inr ⟨1,rfl⟩)

private theorem headBound : Leq u l :=
  .geq_offset _ _ _ _ _ _ 1 0 normL normU
    (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h)
    (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h)))
    (.loffset_base _ (by intro a h; cases h)) (.inr rfl) (by decide)

private theorem consFields :
    RecursiveFields ann (ΓF root Γ roles) (blockAt root) (memberAt root) [A] (max (arrayFvb [head,tail]) (arrayFvb prefixVars))
      motive (apps R prefixVars) [head,tail] [A,L] [ih] [call] [A,L] [tail] true := by
  refine .recursive [head] [A] [] [] [A] [] [] [] [] tail L L L (.app motive tail) call 6 false ?_ ?_ rfl
    listApp (.close_pi_nil _ rfl) (.close_lam_nil _ rfl)
  · exact .plain [] [] [] [] [] [] head A false .nil (.occurs_leaf _ _ rfl)
  · refine ⟨?_,.uniform_target _ _ _ _ 0 listApp,.locals_after_nil _,.nil _ rfl,.inl rfl,by simp⟩
    exact .occurs_app _ _ _ true false
      (.occurs_const _ _ _ true (.ind_member_snoc _ _ _ [] false (.ind_member_nil _)))
      (.occurs_leaf _ _ rfl)

private theorem consCert (notWrapper : ann 200 ≠ some 1) :
    RecursiveConstructor ann (ΓF root Γ roles) (ΓR root Γ roles) (blockAt root) (memberAt root) (consCtorAt root) [A] prefixVars
      motive minorC l false true := by
  refine ⟨⟨.succ (.succ v),formCons⟩,shiftedCons,[head,tail],[T],[A,L],[],[ih],[call],[A,L],[tail],3,consType,[l,l],
    ⟨by listLevels,openCons notWrapper,rfl,rfl,rfl,?_,?_,?_,?_⟩,
    ⟨rfl,?_,?_⟩,consFields,?_,
    ⟨rfl,?_,?_,?_⟩,consEquation⟩
  · exact .locals_after_snoc [A,head] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [A] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))
  · exact .locals_after_snoc [head] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))
  · intro a ha; obtain rfl := List.mem_singleton.mp ha; exact .occurs_leaf _ _ rfl
  · simp
  · intro i a q ha hq
    cases i with
    | zero =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hq
      exact ⟨⟨_,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩,.inr (.geq_eq _ _ _ normL normL)⟩
    | succ i =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hq
        exact ⟨⟨_,checkFormer typeFormerStored u (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl,
          .inl rfl⟩,.inr (.geq_eq _ _ _ normL normL)⟩
      | succ i => simp at ha
  · simp only [Bool.false_eq_true,false_iff]
    intro all
    have no := all 1 tail l rfl rfl
    simp [l,Level.isZero] at no
  · constructor
    · intro i j depth T D hi hr before hj
      have ilt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      have jlt : j < 2 := (List.getElem?_eq_some_iff.mp hj).1
      have zero : i = 0 := by omega
      subst i
      have eq : Expr.fvar depth T = head := (Option.some.inj hi).symm
      rw [eq] at hr
      change head ∈ [tail] at hr
      simp [head,tail] at hr
    · simp
  · exact .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)
  · exact closePis [ih,tail,head] _ (by closeListBinders)
  · exact closeLams [tail,head,minorC,minorN,motive,A] _ (by closeListBinders)

/-- The polymorphic List family exercises sharing a parameter, a plain
field, a recursive field, and type-checking the resulting recursive call. -/
theorem certificateAt (notWrapper : ann 200 ≠ some 1) :
    RecursiveMember roles ann (withColumns Γ (blockAt root) roles) (blockAt root) (memberAt root) := by
  refine ⟨rfl,rfl,formedFormer,?_,l,l,[A],[],[T],[],[minorN,minorC],1,4,formerAt u,.sort l,
    motType,[true,false],[false,true],⟨rfl,rfl,rfl,by listLevels,openFormer,by simp,.inl rfl,.inl rfl⟩,
    ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,?_,⟨?_,.close_pi_nil _ rfl,?_,sortRecursor⟩⟩
  · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)
  · intro i c x erasure recursive hc hx he hr
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr
      exact nilCert
    | succ i =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj hc
        obtain rfl := Option.some.inj hx
        obtain rfl := Option.some.inj he
        obtain rfl := Option.some.inj hr
        exact consCert notWrapper
      | succ i => simp [memberAt] at hc
  · exact .locals_after_snoc prefixVars _ _ _ (by decide) (by decide)
      (.locals_after_snoc [A,motive,minorN] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [A,motive] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [A] _ _ _ (by decide) (by decide)
            (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))))
  · exact closePis [major,minorC,minorN,motive,A] _ (by closeListBinders)

end Proofs

theorem certificate {Γ : Context} {roles : Roles} {ann : Nat → Option Nat} (notWrapper : ann 200 ≠ some 1) :
    RecursiveMember roles ann (withColumns Γ block roles) block member :=
  certificateAt notWrapper

theorem typeBoundsAt (root : ConLeche.Name) :
    ∀ e ∈ (blockAt root).entries, Closed e.universes e.constant.type := by
  intro e he
  change e ∈ [⟨(memberAt root).former,.former 0,1⟩,⟨(nilCtorAt root).toConstant,.ctor 0 0,1⟩,
    ⟨(consCtorAt root).toConstant,.ctor 0 1,1⟩,⟨(memberAt root).recursor,.recursor 0,2⟩] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,Nat.le_of_ble_eq_true rfl⟩

theorem ruleBoundsAt (root : ConLeche.Name) : ∀ c ∈ (memberAt root).ctors, Closed 2 c.rhs := by
  intro c hc
  change c ∈ [nilCtorAt root,consCtorAt root] at hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl,rfl,Nat.le_of_ble_eq_true rfl⟩

theorem typeBounds : ∀ e ∈ block.entries, Closed e.universes e.constant.type :=
  typeBoundsAt ConLeche.listName

theorem ruleBounds : ∀ c ∈ member.ctors, Closed 2 c.rhs := ruleBoundsAt ConLeche.listName



namespace CasesOn
local macro "listLevels" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_succ
  | apply LInstL.linstl_param
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

local macro "listImax" : tactic => `(tactic|
  apply LIMaxS.limax_plain <;> first | rfl | (intro h; simp_all [l,u,v]) | familyDistinctFact)


open VLean.TermAdmission.NatWitnessBitwise (lamBind)
open VLean.TermAdmission.NatAddWitness.PUnitBlock (piAt)
open Core.Admission

def m := Expr.fvar 1 motType
def z := Expr.fvar 2 L
def nn := Expr.fvar 3 (.app m (nilAt A))
def hh := Expr.fvar 5 A
def tt := Expr.fvar 6 L
def rr := Expr.fvar 7 (.app m tt)
def hit := Expr.app m (consAt A hh tt)
def cDom := close true [tt,hh] hit
def cc := Expr.fvar 4 cDom
def cm := close false [rr,tt,hh] (apps cc [hh,tt])
def result := Expr.app m z
def cTy := close true [cc,nn,z,m,A] result
def cVal := close false [cc,nn,z,m,A] (apps R [A,m,nn,cm,z])
def point : Point := ⟨360,ConLeche.listName.str "casesOn",2,cTy,.definition cVal⟩

structure Slots (G : Context) : Prop where
  former : G.1.constType 200 1 formerType 0
  nil : G.1.constType 209 1 nilDeclType 0
  cons : G.1.constType 210 1 consDeclType 0
  recursor : G.1.constType 218 2 recursorType 0

theorem typeA (G : Context) : Core.Check G.1 G.2 A T :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem typeL {G : Context} (s : Slots G) : Core.Check G.1 G.2 L (.sort l) :=
  checkFormer s.former u (typeA G) rfl
theorem typeMot {G : Context} (s : Slots G) : Core.Check G.1 G.2 motType (.sort (.max l (.succ v))) :=
  piCheck (Γ := G) (B := .sort v) (typeL s) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (by familyImaxFact) rfl
theorem typeM {G : Context} {x : Expr} (tx : Core.Check G.1 G.2 x L) (cx : x.lbr = 0) :
    Core.Check G.1 G.2 (.app m x) (.sort v) :=
  appCheck (Γ := G) (A := L) (B := .sort v)
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) tx cx (by decide)
    ⟨by simp [Expr.lbr,m,motType,L,familyAt,F,A,T,cx],rfl⟩
private theorem nilT {G : Context} (s : Slots G) : Core.Check G.1 G.2 (nilAt A) L :=
  appCheck (Γ := G) (B := .app F (.bvar 0))
    (baseFull (.check_const _ _ 0 _ _ _ rfl s.nil (substNil u) ⟨rfl,rfl⟩))
    (typeA G) rfl (by decide) ⟨rfl,rfl⟩
private theorem consT {G : Context} (s : Slots G) : Core.Check G.1 G.2 (consAt A hh tt) L := by
  have t : Core.Check G.1 G.2 C (consAtType u) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cons (substCons u) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (x := A) t (typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have y := appCheck (Γ := G) (x := hh) f (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (x := tt) y (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    rfl (by decide) ⟨rfl,rfl⟩

private theorem typeConsDom {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 cDom (.sort (.imax l (.imax l v))) :=
  piAt (Γ := G) (d := 5) (typeA G)
    (piAt (d := 6) (typeL s) (typeM (consT s) rfl) (by listImax) (by decide) (by decide) rfl rfl)
    (by listImax) (by decide) (by decide) rfl rfl

private theorem formed {G : Context} (s : Slots G) : ∃ k, HasSort G cTy k := by
  have tyA : Core.Check G.1 G.2 T (.sort (.succ l)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have tz : Core.Check G.1 G.2 z L := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body : Core.Check G.1 G.2 result (.sort v) := typeM tz rfl
  have pc := piAt (Γ := G) (d := 4) (typeConsDom s) body (by listImax)
    (by decide) (by decide) rfl rfl
  have pn := piAt (Γ := G) (d := 3) (typeM (nilT s) rfl) pc (by listImax)
    (by decide) (by decide) rfl rfl
  have pz := piAt (Γ := G) (d := 2) (typeL s) pn (by listImax) (by decide) (by decide) rfl rfl
  have pm := piAt (Γ := G) (d := 1) (typeMot s) pz (by listImax) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) tyA pm (by listImax) (by decide) (by decide) rfl rfl,.inl rfl⟩

local macro "casesScope" : tactic => `(tactic|
  simp [agrees,Example.bind,close,hh,tt,rr,cc,hit,cDom,cTy,cVal,cm,result,
    A,T,L,m,motType,z,nn,nilAt,consAt,familyAt,F,N,C,R,apps,Expr.lbr])

private theorem checkedCons {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 cm (close true [rr,tt,hh] hit) := by
  have ch : Core.Check G.1 G.2 hh A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have ct : Core.Check G.1 G.2 tt L := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f : Core.Check G.1 G.2 cc cDom := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have g := appCheck (Γ := G) (x := hh) f ch rfl (by decide) ⟨rfl,rfl⟩
  have body : Core.Check G.1 G.2 (apps cc [hh,tt]) hit :=
    appCheck (Γ := G) (x := tt) g ct rfl (by decide) ⟨rfl,rfl⟩
  have l7 := lamBind (d := 7) (typeM ct rfl) body (by decide) ⟨rfl,rfl⟩
    (by casesScope) (by decide) rfl
  have l6 := lamBind (d := 6) (typeL s) l7 (by decide) ⟨rfl,rfl⟩
    (by casesScope) (by decide) rfl
  exact lamBind (d := 5) (typeA G) l6 (by decide) ⟨rfl,rfl⟩ (by casesScope) (by decide) rfl

private theorem checkedBody {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (apps R [A,m,nn,cm,z]) result := by
  have r : Core.Check G.1 G.2 R recursorType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.recursor (by listLevels) ⟨rfl,rfl⟩)
  have p := appCheck (Γ := G) (x := A) r (typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have q := appCheck (Γ := G) (x := m) p (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    rfl (by decide) ⟨rfl,rfl⟩
  have a := appCheck (Γ := G) (x := nn) q (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    rfl (by decide) ⟨rfl,rfl⟩
  have b := appCheck (Γ := G) (x := cm) a (checkedCons s) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (x := z) b (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    rfl (by decide) ⟨rfl,rfl⟩

private theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 cVal cTy := by
  have a := lamBind (G := G) (d := 4) (typeConsDom s) (checkedBody s)
    (by decide) ⟨rfl,rfl⟩ (by casesScope) (by decide) rfl
  have b := lamBind (G := G) (d := 3) (typeM (nilT s) rfl) a
    (by decide) ⟨rfl,rfl⟩ (by casesScope) (by decide) rfl
  have c := lamBind (G := G) (d := 2) (typeL s) b
    (by decide) ⟨rfl,rfl⟩ (by casesScope) (by decide) rfl
  have d := lamBind (G := G) (d := 1) (typeMot s) c
    (by decide) ⟨rfl,rfl⟩ (by casesScope) (by decide) rfl
  exact lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) d
    (by decide) ⟨rfl,rfl⟩ (by casesScope) (by decide) rfl

theorem step {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 360)
    (matched : auth point) : PointStep auth G point (publishPoint G point) := by
  obtain ⟨k,form⟩ := formed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ k form ?_ (fun _ h => nomatch h)
  intro w h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s,.inl rfl⟩

private def reference : Reserved.History := fun
  | 200 => some ConLeche.listName
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 218 => some (ConLeche.listName.str "rec")
  | _ => none

theorem exactRecord : Reserved.pointMatches reference point = true := by decide

end CasesOn

end VLean.Core.Families.Example.ListStringSlots
