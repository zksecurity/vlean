/- The exported LE class at slots 71 to 73. It is a one-field structure over `Type u` whose
field `le : α → α → Prop` has sort `max (u+1) 1`, so its certificate needs no Nat slot. -/
import Proof.TermAdmission.NatLtWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessLE
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plugCorrect appCheck appInfer piCheck bind close closable closePis closeLams)
open Core.Families.Example.Natural (N L)
open NatAddWitness.PProdBlock (piAt publishedType)

def key : ConLeche.Name := .str .anonymous "LE"

private abbrev u : Level := .param 0
private abbrev v : Level := .param 1
private abbrev S (w : Level) : Level := .succ w
private def Pr : Expr := .sort .zero
private def F (w : Level) : Expr := .const 71 [w]
private def C (w : Level) : Expr := .const 72 [w]
private def A (w : Level) : Expr := .fvar 0 (.sort (S w))
private def fieldTy (w : Level) : Expr := .pi (A w) (.pi (A w) Pr)
private def x (w : Level) : Expr := .fvar 3 (fieldTy w)
private def atA (w : Level) : Expr := .app (F w) (A w)
private def value (w : Level) : Expr := apps (C w) [A w,x w]
private def motTy : Expr := .pi (atA v) (.sort u)
private def mot : Expr := .fvar 1 motTy
private def minorTy := close true [x v] (.app mot (value v))
private def minor : Expr := .fvar 2 minorTy
private def major : Expr := .fvar 3 (atA v)
private def pre : List Expr := [A v,mot,minor]

def formerType : Expr := .pi (.sort (S u)) (.sort (S u))
def ctorType : Expr := .pi (.sort (S u)) (.pi (.pi (.bvar 0) (.pi (.bvar 1) Pr)) (.app (.const 71 [u]) (.bvar 1)))
def recType : Expr := close true [major,minor,mot,A v] (.app mot major)
def rhs : Expr := close false [x v,minor,mot,A v] (apps minor [x v])
def ctor : Constructor := ⟨⟨72,key.str "mk",ctorType⟩,1,rhs⟩
def member : Member := ⟨⟨71,key,formerType⟩,0,[ctor],⟨73,key.str "rec",recType⟩,false⟩
def block : Block := ⟨1,1,[member],false,true⟩

private def fe : Entry := ⟨member.former,.former 0,1⟩
private def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,1⟩
private def re : Entry := ⟨member.recursor,.recursor 0,2⟩

private def formerAt (w : Level) : Expr := .pi (.sort (S w)) (.sort (S w))
private def ctorAt (w : Level) : Expr :=
  .pi (.sort (S w)) (.pi (.pi (.bvar 0) (.pi (.bvar 1) Pr)) (.app (F w) (.bvar 1)))

local macro "leLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

private theorem instF (w : Level) : LInstS formerType [w] (formerAt w) := by leLevels
private theorem instC (w : Level) : LInstS ctorType [w] (ctorAt w) := by leLevels


private abbrev ML (w : Level) : Level := .max (S w) (S .zero)

private theorem typeF {G : Context} (decl : G.1.constType 71 1 formerType 0) (w : Level) :
    Core.Check G.1 G.2 (F w) (formerAt w) :=
  baseFull (.check_const _ _ 0 _ _ _ rfl decl (instF w) ⟨rfl,rfl⟩)

private theorem localA {G : Context} (w : Level) : Core.Check G.1 G.2 (A w) (.sort (S w)) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem typeAtA {G : Context} (decl : G.1.constType 71 1 formerType 0) (w : Level) :
    Core.Check G.1 G.2 (atA w) (.sort (S w)) :=
  appCheck (Γ := G) (A := .sort (S w)) (B := .sort (S w)) (typeF decl w) (localA w) rfl
    (by simp [Expr.lbr,A,F,atA]) ⟨rfl,rfl⟩

private theorem typeField {G : Context} (i : Nat) :
    Core.Check G.1 G.2 (fieldTy (.param i)) (.sort (ML (.param i))) := by
  have inner := piAt (Γ := G) (d := 1) (A := A (.param i)) (B := Pr) (localA (.param i))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (k := ML (.param i)) (by familyImaxFact)
    (by simp [Expr.fvb,Example.bind,A,Pr]) (by simp [Expr.lbr,Example.bind,A,Pr]) rfl rfl
  have outer := piAt (Γ := G) (d := 1) (A := A (.param i)) (B := .pi (A (.param i)) Pr)
    (localA (.param i)) inner (by familyImaxFact)
    (by simp [Expr.fvb,Example.bind,A,Pr]) (by simp [Expr.lbr,Example.bind,A,Pr]) rfl rfl
  exact outer


private theorem typeValue {G : Context} (decl : G.1.constType 72 1 ctorType 0) (w : Level) :
    Core.Check G.1 G.2 (value w) (atA w) := by
  have hc : Core.Check G.1 G.2 (C w) (ctorAt w) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl decl (instC w) ⟨rfl,rfl⟩)
  have ha := appCheck (Γ := G) (A := .sort (S w)) (B := .pi (.pi (.bvar 0) (.pi (.bvar 1) Pr)) (.app (F w) (.bvar 1)))
    hc (localA w) rfl (by simp [Expr.lbr,A,F,Pr,fieldTy]) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := fieldTy w) (B := atA w) ha
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by simp [Expr.lbr,A,F,atA]) ⟨rfl,rfl⟩

private theorem formedFormer {G : Context} : ∃ w, HasSort G formerType w :=
  ⟨_,_,piCheck (Γ := G) (A := .sort (S u)) (B := .sort (S u)) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl,.inl rfl⟩


private theorem formedCtor {G : Context} (hit : G.1.constType 71 1 formerType 0) :
    ∃ w, HasSort G ctorType w := by
  have field := piAt (Γ := G) (d := 1) (A := fieldTy u) (B := atA u) (typeField 0) (typeAtA hit u)
    (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,Pr,fieldTy,atA,F]) (by simp [Expr.lbr,Example.bind,A,Pr,fieldTy,atA,F])
    (by simp [Example.plug,Example.bind,A,Pr,fieldTy,atA,F]) (by simp [Expr.lbr,Example.bind,A,Pr,fieldTy,atA,F])
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort (S u)) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    field (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,Pr,fieldTy,atA,F]) (by simp [Expr.lbr,Example.bind,A,Pr,fieldTy,atA,F])
    (by simp [Example.plug,Example.bind,A,Pr,fieldTy,atA,F]) (by simp [Expr.lbr,Example.bind,A,Pr,fieldTy,atA,F]),.inl rfl⟩


private theorem recTy_eq : recType = close true [major,minor,mot,A v] (.app mot major) := rfl
private theorem rhs_eq : rhs = close false [x v,minor,mot,A v] (apps minor [x v]) := rfl

variable (roles : Roles) (ann : Nat → Option Nat)

private theorem recursorFormed (G : Context) :
    let R := withTypes G block roles block.entries
    ∃ w, Core.Check R.1 R.2 recType (.sort w) := by
  let R := withTypes G block roles block.entries
  have f : R.1.constType 71 1 formerType 0 := publishedType roles G block.entries fe (.head _)
  have c : R.1.constType 72 1 ctorType 0 := publishedType roles G block.entries ce (.tail _ (.head _))
  have an := typeAtA f v
  have mc : Core.Check R.1 R.2 mot motTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mj : Core.Check R.1 R.2 (.app mot major) (.sort u) :=
    appCheck (Γ := R) (A := atA v) (B := .sort u) mc (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
      (by decide) ⟨rfl,rfl⟩
  have mv : Core.Check R.1 R.2 (.app mot (value v)) (.sort u) :=
    appCheck (Γ := R) (A := atA v) (B := .sort u) mc (typeValue c v) rfl (by decide) ⟨rfl,rfl⟩
  have mt : Core.Check R.1 R.2 motTy (.sort _) :=
    piCheck (Γ := R) (A := atA v) (B := .sort u) an (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl
  have tail := piAt (Γ := R) (d := 3) an mj (by familyImaxFact) (by decide) (by decide) rfl rfl
  have field := piAt (Γ := R) (d := 3) (typeField 1) mv (by familyImaxFact) (by decide) (by decide) rfl rfl
  have mi := piAt (Γ := R) (d := 2) field tail (by familyImaxFact) (by decide) (by decide) rfl rfl
  have m := piAt (Γ := R) (d := 1) mt mi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have top := piAt (Γ := R) (d := 0) (A := .sort (S v)) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    m (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,top⟩


private theorem recLevels : LInstS recType [u,v] recType := by leLevels
private theorem rhsLevels : LInstS rhs [u,v] rhs := by leLevels

private theorem equation (G : Context) :
    let R := withTypes G block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 73 [u,v]) pre) (value v)) (.app mot (value v)) ∧
    Core.Infer R.1 R.2 (apps minor [x v]) (.app mot (value v)) := by
  let R := withTypes G block roles block.entries
  have head : Core.Infer R.1 R.2 (.const 73 [u,v]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G block.entries re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have a := appInfer (Γ := R) (x := A v) head rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := mot) a rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨appInfer (Γ := R) (x := value v) i rfl (by decide) ⟨rfl,rfl⟩,
    appInfer (Γ := R) (x := x v) im rfl (by decide) ⟨rfl,rfl⟩⟩


private theorem instFP : LInst formerType [v] (formerAt v) := by
  apply LInst.linst_pi <;> try rfl
  · exact .linst_sort _ _ _ rfl (.linstl_succ _ _ _ (.linstl_param 0 _ _ (.lget_last [] _ _ rfl)))
  · exact .linst_sort _ _ _ rfl (.linstl_succ _ _ _ (.linstl_param 0 _ _ (.lget_last [] _ _ rfl)))
private theorem instCP : LInst ctorType [v] (ctorAt v) := by
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_succ
  | apply LInstL.linstl_param

private theorem formerOpen {G : Context} :
    Opens ann G false 0 (formerAt v) [A v] [.sort (S v)] (.sort (S v)) := by
  refine .pi (A := .sort (S v)) (X := .sort (S v)) (B := .sort (S v)) (.inl rfl)
    (fun _ => NatAddWitness.PProdBlock.sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

private theorem fieldScoped : Core.TermScoped (fun _ => True) (.fvar 3 (fieldTy v)) := by
  simp [Core.TermScoped,fieldTy,A,S,Expr.lbr,Expr.fvb,Pr]

private theorem ctorOpen {G : Context} :
    Opens ann G true 1 (ctorAt v) [A v,x v] [.sort (S v),fieldTy v] (atA v) := by
  refine .pi (A := .sort (S v)) (X := .sort (S v))
    (B := .pi (.pi (.bvar 0) (.pi (.bvar 1) Pr)) (.app (F v) (.bvar 1)))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [A v] rfl _ 0 (by decide)) ?_
  exact .pi (A := fieldTy v) (X := fieldTy v) (B := atA v) (.inl rfl)
    (fun _ => .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h)) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ fieldScoped rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

private theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [A v,mot] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [A v] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))

private theorem fieldOrder : LocalsAfter [x v] (arrayFvb pre) :=
  .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)


local macro "leBinders" : tactic => `(tactic|
  simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,value,pre,minor,minorTy,mot,motTy,
    major,x,A,atA,fieldTy,F,C,Pr,N,Expr.fvb,Expr.lbr])

private theorem minorClosed : ClosePi Abs (.app mot (value v)) [x v] minorTy :=
  closePis [x v] _ (by leBinders)

private theorem recClosed : ClosePi Abs (.app mot major) (pre ++ [major]) recType := by
  rw [recTy_eq]
  exact closePis [major,minor,mot,A v] _ (by leBinders)

private theorem ruleClosed : CloseLam Abs (apps minor [x v]) (pre ++ [x v]) rhs := by
  rw [rhs_eq]
  exact closeLams [x v,minor,mot,A v] _ (by leBinders)

private theorem leqField : Leq (ML v) (S v) := by
  have off1 : LOffset (S v) v 1 := .loffset_succ _ _ _ (NatAddWitness.PProdBlock.offParam 1)
  have offO : LOffset (S .zero) .zero 1 := NatAddWitness.PProdBlock.offOne
  have atom : LNorm (S v) (S v) := .lnorm_atom _ _ _ off1 (.inr ⟨1,rfl⟩)
  have nonS : nonMax (S v) := fun _ _ h => nomatch h
  have small : LNorm (ML v) (S v) := by
    refine .lnorm_max _ (S v) (S .zero) _ (S v) 0 1 [S v] (.loffset_base _ (fun _ h => nomatch h)) ?_ ?_
    · exact .lnlist_one _ (S v) v (S v) 0 1
        (.lnorm_arg _ _ (S v) (S v) (S v) (.lflat_l _ _ _ (.lflat_leaf _ nonS)) atom (.lflat_leaf _ nonS)) off1 off1
    · refine .ldom_max _ _ _ (.ldom_leaf _ _ _ nonS atom ?_)
        (.ldom_leaf _ _ _ NatAddWitness.PProdBlock.nonMaxOne NatAddWitness.PProdBlock.normOne ?_)
      · exact .ldomn_leaf _ (S v) v v _ 0 1 1 nonS (.lget_last [] _ _ rfl) off1 off1 (Nat.le_refl _) (.inr rfl)
      · exact .ldomn_leaf _ (S v) .zero v _ 0 1 1 NatAddWitness.PProdBlock.nonMaxOne (.lget_last [] _ _ rfl) offO off1
          (Nat.le_refl _) (.inl rfl)
  exact .geq_eq _ _ _ atom small


private theorem constructorAdmission {G : Context} :
    PlainConstructor ann (withTypes G block roles block.formers) (withTypes G block roles block.entries)
      block member ctor [A v] pre mot minor (S v) false := by
  let T := withTypes G block roles block.formers
  have declared : T.1.constType 71 1 formerType 0 := publishedType roles G block.formers fe (.head _)
  refine ⟨formedCtor declared,?_⟩
  refine ⟨ctorAt v,[x v],[.sort (S v)],[fieldTy v],2,minorTy,[ML v],instCP,ctorOpen ann,rfl,rfl,
    fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.bvar 1) (.bvar 0),apps minor [x v],.app mot (value v),.app mot (value v),
    rhsLevels,?_,?_,(equation roles G).1,(equation roles G).2,.inl rfl⟩
  · intro t h
    change t ∈ [.sort (S v),fieldTy v] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl
    · exact .occurs_leaf _ _ rfl
    · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
        (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl))
  · intro i t l ht hl
    cases i with
    | zero =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typeField 1,.inl rfl⟩,.inr leqField⟩
    | succ i => cases ht
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.bvar 1) (.bvar 0)) 0 (by decide)

private theorem plainMember {G : Context} :
    PlainMember roles ann (withColumns G block roles) block member := by
  refine ⟨rfl,rfl,rfl,formedFormer,?_,?_⟩
  · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)
  refine ⟨S v,S v,[A v],[.sort (S v)],[minor],1,3,formerAt v,.sort (S v),[false],rfl,
    ordered,instFP,formerOpen ann,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,recClosed,recursorFormed roles _⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann
  | succ i => cases hc

theorem familyStep {G : Context} :
    FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann) (by decide) (by decide) rfl
    (by
      intro e he
      change e ∈ [fe,ce,re] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩)
    (by
      intro c hc
      change c ∈ [ctor] at hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨rfl,rfl,by decide⟩)

end VLean.TermAdmission.NatWitnessLE
