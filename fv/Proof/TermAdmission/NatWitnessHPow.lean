/- The exported HPow class at slots 318 to 320: a one-field structure over `Type u`, `Type v` and the
`outParam` result `Type w`, whose field is `α → β → γ` with `γ` the stripped parameter. -/
import Proof.TermAdmission.NatWitnessOutParam
import Proof.TermAdmission.NatWitnessPow

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessHPow
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plugCorrect appCheck appInfer piCheck bind close closable closePis closeLams)
open Core.Families.Example.Natural (N L)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatAddWitnessCases.MatchOne (appCheckC)
open NatWitnessOutParam (outP outConv outConv')
open NatAddWitness.PProdBlock (offParam)

def key : ConLeche.Name := .str .anonymous "HPow"

private abbrev S (w : Level) : Level := .succ w
private abbrev mx (a b c : Level) : Level := .max (.max (S a) (S b)) (S c)
private def F (a b c : Level) : Expr := .const 318 [a,b,c]
private def Cm (a b c : Level) : Expr := .const 319 [a,b,c]
private def A (a : Level) : Expr := .fvar 0 (.sort (S a))
private def B (b : Level) : Expr := .fvar 1 (.sort (S b))
private def Cc (c : Level) : Expr := .fvar 2 (.sort (S c))
private def fieldTy (a b c : Level) : Expr := .pi (A a) (.pi (B b) (Cc c))
private def x (a b c : Level) : Expr := .fvar 5 (fieldTy a b c)
private def atA (a b c : Level) : Expr := apps (F a b c) [A a,B b,Cc c]
private def value (a b c : Level) : Expr := apps (Cm a b c) [A a,B b,Cc c,x a b c]
private abbrev u : Level := .param 0
private abbrev l1 : Level := .param 1
private abbrev l2 : Level := .param 2
private abbrev l3 : Level := .param 3
private def motTy : Expr := .pi (atA l1 l2 l3) (.sort u)
private def mot : Expr := .fvar 3 motTy
private def minorTy := close true [x l1 l2 l3] (.app mot (value l1 l2 l3))
private def minor : Expr := .fvar 4 minorTy
private def major : Expr := .fvar 5 (atA l1 l2 l3)
private def pre : List Expr := [A l1,B l2,Cc l3,mot,minor]

private def formerAt (a b c : Level) : Expr :=
  .pi (.sort (S a)) (.pi (.sort (S b)) (.pi (outP c) (.sort (mx a b c))))
private def ctorAt (a b c : Level) : Expr :=
  .pi (.sort (S a)) (.pi (.sort (S b)) (.pi (outP c) (.pi (.pi (.bvar 2) (.pi (.bvar 2) (.bvar 2)))
    (.app (.app (.app (F a b c) (.bvar 3)) (.bvar 2)) (.bvar 1)))))

def formerType : Expr := formerAt (.param 0) (.param 1) (.param 2)
def ctorType : Expr := ctorAt (.param 0) (.param 1) (.param 2)
def recType : Expr := close true [major,minor,mot,Cc l3,B l2,A l1] (.app mot major)
def rhs : Expr := close false [x l1 l2 l3,minor,mot,Cc l3,B l2,A l1] (apps minor [x l1 l2 l3])
def ctor : Constructor := ⟨⟨319,key.str "mk",ctorType⟩,1,rhs⟩
def member : Member := ⟨⟨318,key,formerType⟩,0,[ctor],⟨320,key.str "rec",recType⟩,false⟩
def block : Block := ⟨3,3,[member],false,true⟩

private def fe : Entry := ⟨member.former,.former 0,3⟩
private def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,3⟩
private def re : Entry := ⟨member.recursor,.recursor 0,4⟩

local macro "hmLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_last [_,_,_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_,_] _ _ 2 (by decide) (.lget_last [_,_] _ _ rfl)
  | exact .lget_prev [_,_,_] _ _ 1 (by decide) (.lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl))
  | exact .lget_prev [_,_,_] _ _ 0 (by decide) (.lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)))
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | decide | skip
  | familyMaxFact
  | apply LInstLS.linstls_param)

private theorem instF : LInstS formerType [l1,l2,l3] (formerAt l1 l2 l3) := by
  unfold formerType formerAt NatWitnessOutParam.outP; hmLevels


private theorem instC : LInstS ctorType [l1,l2,l3] (ctorAt l1 l2 l3) := by
  unfold ctorType ctorAt NatWitnessOutParam.outP; hmLevels

private theorem opLift {G : Context} (s : NatWitnessOutParam.Slots G) (roles : Roles) (es : List Entry) :
    NatWitnessOutParam.Slots (withTypes G block roles es) :=
  ⟨.inl s.type,s.value,s.cls,s.elim⟩

private theorem opLiftP {G : Context} (s : NatWitnessOutParam.Slots G) (roles : Roles) :
    NatWitnessOutParam.Slots (published roles G block) :=
  ⟨.inl s.type,s.value,s.cls,s.elim⟩

private theorem typeF {G : Context} (decl : G.1.constType 318 3 formerType 0) :
    Core.Check G.1 G.2 (F l1 l2 l3) (formerAt l1 l2 l3) :=
  baseFull (.check_const _ _ 0 _ _ _ rfl decl instF ⟨rfl,rfl⟩)

private theorem localA {G : Context} (a : Level) : Core.Check G.1 G.2 (A a) (.sort (S a)) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem localB {G : Context} (b : Level) : Core.Check G.1 G.2 (B b) (.sort (S b)) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem localC {G : Context} (c : Level) : Core.Check G.1 G.2 (Cc c) (.sort (S c)) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem typeAtA {G : Context} (op : NatWitnessOutParam.Slots G) (decl : G.1.constType 318 3 formerType 0) :
    Core.Check G.1 G.2 (atA l1 l2 l3) (.sort (mx l1 l2 l3)) := by
  have f1 := appCheck (Γ := G) (A := .sort (S l1)) (B := .pi (.sort (S l2)) (.pi (outP l3) (.sort (mx l1 l2 l3))))
    (typeF decl) (localA l1) rfl (by simp [Expr.lbr,A,F,atA,outP]) ⟨rfl,rfl⟩
  have f2 := appCheck (Γ := G) (A := .sort (S l2)) (B := .pi (outP l3) (.sort (mx l1 l2 l3))) f1 (localB l2) rfl
    (by simp [Expr.lbr,A,F,atA,outP]) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (A := outP l3) (A' := .sort (S l3)) (B := .sort (mx l1 l2 l3)) f2 (localC l3)
    (fun _ => NatWitnessOutParam.outConv op l3) rfl (by simp [Expr.lbr,A,F,atA,outP]) ⟨rfl,rfl⟩


private abbrev NL (a b c : Level) : Level := .max (S a) (.max (S b) (S c))

private theorem piAtR {Γ : Context} {d : Nat} {A B : Expr} {i j k : Level} {t : Expr}
    (dom : Core.Check Γ.1 Γ.2 A (.sort i)) (cod : Core.Check Γ.1 Γ.2 B t)
    (bs : t = .sort j ∨ Core.Red Γ.1 Γ.2 t (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi A (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : Example.plug [.fvar d A] 0 (bind d 0 B) = B)
    (cl : (Expr.pi A (bind d 0 B)).lbr = 0) :
    Core.Check Γ.1 Γ.2 (.pi A (bind d 0 B)) (.sort k) :=
  baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh
    (by have h := plugCorrect [.fvar d A] rfl (bind d 0 B) 0 bound; rwa [restore] at h)
    dom (.inl rfl) cod bs imax ⟨cl,rfl⟩)

private theorem typeFieldStripped {G : Context} :
    Core.Check G.1 G.2 (fieldTy l1 l2 l3) (.sort (NL l1 l2 l3)) := by
  have inner := piAt (Γ := G) (d := 3) (A := B l2) (B := Cc l3) (localB l2) (localC l3)
    (k := .max (S l2) (S l3)) (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,B,Cc,fieldTy])
    (by simp [Expr.lbr,Example.bind,A,B,Cc,fieldTy]) (by simp [Example.plug,Example.bind,A,B,Cc,fieldTy])
    (by simp [Expr.lbr,Example.bind,A,B,Cc,fieldTy])
  exact piAt (Γ := G) (d := 3) (A := A l1) (B := .pi (B l2) (Cc l3)) (localA l1) inner
    (k := NL l1 l2 l3) (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,B,Cc,fieldTy])
    (by simp [Expr.lbr,Example.bind,A,B,Cc,fieldTy]) (by simp [Example.plug,Example.bind,A,B,Cc,fieldTy])
    (by simp [Expr.lbr,Example.bind,A,B,Cc,fieldTy])


private theorem typeValue {G : Context} (op : NatWitnessOutParam.Slots G) (decl : G.1.constType 319 3 ctorType 0) :
    Core.Check G.1 G.2 (value l1 l2 l3) (atA l1 l2 l3) := by
  have hc : Core.Check G.1 G.2 (Cm l1 l2 l3) (ctorAt l1 l2 l3) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl decl instC ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := .sort (S l1))
    (B := .pi (.sort (S l2)) (.pi (outP l3) (.pi (.pi (.bvar 2) (.pi (.bvar 2) (.bvar 2)))
      (.app (.app (.app (F l1 l2 l3) (.bvar 3)) (.bvar 2)) (.bvar 1))))) hc (localA l1) rfl
    (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  have h2 := appCheck (Γ := G) (A := .sort (S l2))
    (B := .pi (outP l3) (.pi (.pi (A l1) (.pi (.bvar 2) (.bvar 2)))
      (.app (.app (.app (F l1 l2 l3) (A l1)) (.bvar 2)) (.bvar 1)))) h1 (localB l2) rfl
    (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  have h3 := appCheckC (Γ := G) (A := outP l3) (A' := .sort (S l3))
    (B := .pi (.pi (A l1) (.pi (B l2) (.bvar 2))) (.app (.app (.app (F l1 l2 l3) (A l1)) (B l2)) (.bvar 1))) h2
    (localC l3) (fun _ => NatWitnessOutParam.outConv op l3) rfl
    (by simp [Expr.lbr,A,B,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := fieldTy l1 l2 l3) (B := atA l1 l2 l3) h3
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by simp [Expr.lbr,A,B,Cc,F,fieldTy,atA,apps]) ⟨rfl,rfl⟩


private abbrev q0 : Level := .param 0
private abbrev q1 : Level := .param 1
private abbrev q2 : Level := .param 2

private theorem formedFormer {G : Context} (op : NatWitnessOutParam.Slots G) : ∃ w, HasSort G formerType w := by
  have inner := piAt (Γ := G) (d := 2) (A := outP q2) (B := .sort (mx q0 q1 q2)) (NatWitnessOutParam.outChecked op q2)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) (by decide) (by decide) rfl rfl
  have mid := piAt (Γ := G) (d := 1) (A := .sort (S q1)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) inner
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort (S q0)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) mid
    (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩


private def Cout (c : Level) : Expr := .fvar 2 (outP c)
private def fieldOut (a b c : Level) : Expr := .pi (A a) (.pi (B b) (Cout c))
private def atOut (a b c : Level) : Expr := apps (F a b c) [A a,B b,Cout c]

private theorem instF0 : LInstS formerType [q0,q1,q2] (formerAt q0 q1 q2) := by
  unfold formerType formerAt NatWitnessOutParam.outP; hmLevels

private theorem formedCtor {G : Context} (op : NatWitnessOutParam.Slots G) (decl : G.1.constType 318 3 formerType 0) :
    ∃ w, HasSort G ctorType w := by
  have hF : Core.Check G.1 G.2 (F q0 q1 q2) (formerAt q0 q1 q2) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl decl instF0 ⟨rfl,rfl⟩)
  have f1 := appCheck (Γ := G) (A := .sort (S q0)) (B := .pi (.sort (S q1)) (.pi (outP q2) (.sort (mx q0 q1 q2))))
    hF (localA q0) rfl (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  have f2 := appCheck (Γ := G) (A := .sort (S q1)) (B := .pi (outP q2) (.sort (mx q0 q1 q2))) f1 (localB q1) rfl
    (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  have f3 : Core.Check G.1 G.2 (atOut q0 q1 q2) (.sort (mx q0 q1 q2)) :=
    appCheck (Γ := G) (A := outP q2) (B := .sort (mx q0 q1 q2)) f2 (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
      (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  have cOut : Core.Check G.1 G.2 (Cout q2) (outP q2) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have inner := piAtR (Γ := G) (d := 3) (A := B q1) (B := Cout q2) (localB q1) cOut (.inr (NatWitnessOutParam.outRed op q2))
    (k := .max (S q1) (S q2)) (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,B,Cout,fieldOut])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut]) (by simp [Example.plug,Example.bind,A,B,Cout,fieldOut])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut])
  have field := piAt (Γ := G) (d := 3) (A := A q0) (B := .pi (B q1) (Cout q2)) (localA q0) inner
    (k := NL q0 q1 q2) (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,B,Cout,fieldOut])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut]) (by simp [Example.plug,Example.bind,A,B,Cout,fieldOut])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut])
  have res := piAt (Γ := G) (d := 3) (A := fieldOut q0 q1 q2) (B := atOut q0 q1 q2) field f3
    (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,B,Cout,fieldOut,atOut,F,apps])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut,atOut,F,apps]) (by simp [Example.plug,Example.bind,A,B,Cout,fieldOut,atOut,F,apps])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut,atOut,F,apps])
  have c3 := piAt (Γ := G) (d := 2) (A := outP q2) (NatWitnessOutParam.outChecked op q2) res
    (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
    (by simp [Example.plug,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
  have c2 := piAt (Γ := G) (d := 1) (A := .sort (S q1)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) c3
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort (S q0)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) c2
    (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩


private theorem recTy_eq : recType = close true [major,minor,mot,Cc l3,B l2,A l1] (.app mot major) := rfl
private theorem rhs_eq : rhs = close false [x l1 l2 l3,minor,mot,Cc l3,B l2,A l1] (apps minor [x l1 l2 l3]) := rfl

variable (roles : Roles) (ann : Nat → Option Nat)

private theorem recursorFormed (G : Context) (op : NatWitnessOutParam.Slots G) :
    let R := withTypes G block roles block.entries
    ∃ w, Core.Check R.1 R.2 recType (.sort w) := by
  let R := withTypes G block roles block.entries
  have opR : NatWitnessOutParam.Slots R := opLift op roles block.entries
  have f : R.1.constType 318 3 formerType 0 := publishedType roles G block.entries fe (.head _)
  have c : R.1.constType 319 3 ctorType 0 := publishedType roles G block.entries ce (.tail _ (.head _))
  have an := typeAtA opR f
  have mc : Core.Check R.1 R.2 mot motTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mj : Core.Check R.1 R.2 (.app mot major) (.sort u) :=
    appCheck (Γ := R) (A := atA l1 l2 l3) (B := .sort u) mc (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
      (by decide) ⟨rfl,rfl⟩
  have mv : Core.Check R.1 R.2 (.app mot (value l1 l2 l3)) (.sort u) :=
    appCheck (Γ := R) (A := atA l1 l2 l3) (B := .sort u) mc (typeValue opR c) rfl (by decide) ⟨rfl,rfl⟩
  have mt : Core.Check R.1 R.2 motTy (.sort _) :=
    piCheck (Γ := R) (A := atA l1 l2 l3) (B := .sort u) an (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl
  have tail := piAt (Γ := R) (d := 5) an mj (by familyImaxFact) (by decide) (by decide) rfl rfl
  have field := piAt (Γ := R) (d := 5) (typeFieldStripped (G := R)) mv (by familyImaxFact) (by decide) (by decide) rfl rfl
  have mi := piAt (Γ := R) (d := 4) field tail (by familyImaxFact) (by decide) (by decide) rfl rfl
  have m := piAt (Γ := R) (d := 3) mt mi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have cc := piAt (Γ := R) (d := 2) (A := .sort (S l3)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) m
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have bb := piAt (Γ := R) (d := 1) (A := .sort (S l2)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) cc
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have top := piAt (Γ := R) (d := 0) (A := .sort (S l1)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) bb
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,top⟩

private theorem recLevels : LInstS recType [u,l1,l2,l3] recType := by
  unfold recType close
  hmLevels
private theorem rhsLevels : LInstS rhs [u,l1,l2,l3] rhs := by
  unfold rhs close
  hmLevels


private theorem equation (G : Context) :
    let R := withTypes G block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 320 [u,l1,l2,l3]) pre) (value l1 l2 l3)) (.app mot (value l1 l2 l3)) ∧
    Core.Infer R.1 R.2 (apps minor [x l1 l2 l3]) (.app mot (value l1 l2 l3)) := by
  let R := withTypes G block roles block.entries
  have head : Core.Infer R.1 R.2 (.const 320 [u,l1,l2,l3]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G block.entries re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have a := appInfer (Γ := R) (x := A l1) head rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := R) (x := B l2) a rfl (by decide) ⟨rfl,rfl⟩
  have c := appInfer (Γ := R) (x := Cc l3) b rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := mot) c rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨appInfer (Γ := R) (x := value l1 l2 l3) i rfl (by decide) ⟨rfl,rfl⟩,
    appInfer (Γ := R) (x := x l1 l2 l3) im rfl (by decide) ⟨rfl,rfl⟩⟩

private theorem instFP : LInst formerType [l1,l2,l3] (formerAt l1 l2 l3) := by
  unfold formerType formerAt NatWitnessOutParam.outP
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_succ
  | apply LInstL.linstl_max
  | apply LInstL.linstl_param


private theorem instCP : LInst ctorType [l1,l2,l3] (ctorAt l1 l2 l3) := by
  unfold ctorType ctorAt NatWitnessOutParam.outP
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | refine LInstA.linsta_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstA.linsta_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | apply LInstL.linstl_succ
  | apply LInstL.linstl_max
  | apply LInstL.linstl_param

private theorem stripOut (hann : ann 81 = some 1) (w : Level) : Strips ann (outP w) (.sort (S w)) :=
  .wrapper (IotaWitness.spine 81 [S (S w)] [.sort (S w)]) hann
    (NatAddWitness.PProdBlock.sortKept ann _)

private theorem sortTyped {G : Context} (w : Level) : ∃ k, HasSort G (.sort (S w)) k :=
  ⟨_,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩

private theorem formerOpen {G : Context} (op : NatWitnessOutParam.Slots G) (hann : ann 81 = some 1) :
    Opens ann G false 0 (formerAt l1 l2 l3) [A l1,B l2,Cc l3] [.sort (S l1),.sort (S l2),outP l3]
      (.sort (mx l1 l2 l3)) := by
  refine .pi (A := .sort (S l1)) (X := .sort (S l1)) (B := .pi (.sort (S l2)) (.pi (outP l3) (.sort (mx l1 l2 l3))))
    (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) ?_
  refine .pi (A := .sort (S l2)) (X := .sort (S l2)) (B := .pi (outP l3) (.sort (mx l1 l2 l3)))
    (.inl rfl) (fun _ => NatAddWitness.PProdBlock.sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) ?_
  exact .pi (A := outP l3) (X := .sort (S l3)) (B := .sort (mx l1 l2 l3)) (.inl rfl) (fun _ => stripOut ann hann l3)
    (.inr (NatWitnessOutParam.outConv' op l3)) (.inr (sortTyped l3)) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)


/-! Level facts: `max u' (max v' w')` and `max (max u' v') w'` share a normal form. -/
private def p1 : Level := .param 1
private def p2 : Level := .param 2
private def p3 : Level := .param 3
private def L1 : Level := S p1
private def L2 : Level := S p2
private def L3 : Level := S p3
private def N3 : Level := .max L1 (.max L2 L3)

private theorem offS (i : Nat) : LOffset (S (.param i)) (.param i) 1 := .loffset_succ _ _ _ (offParam i)
private theorem nonMaxS (i : Nat) : nonMax (S (.param i)) := fun _ _ h => nomatch h
private theorem normS' (i : Nat) : LNorm (S (.param i)) (S (.param i)) := .lnorm_atom _ _ _ (offS i) (.inr ⟨i,rfl⟩)
private theorem lt12 : LLt p1 p2 := .llt_param _ _ 0 0 1 2 (offParam 1) (offParam 2) (by decide)
private theorem lt23 : LLt p2 p3 := .llt_param _ _ 0 0 2 3 (offParam 2) (offParam 3) (by decide)

private theorem normGen {a b : Level} (a1 : LArg (.max a b) L1) (a2 : LArg (.max a b) L2) (a3 : LArg (.max a b) L3)
    (dom : LDom (.max a b) [L3,L2,L1]) : LNorm (.max a b) N3 := by
  refine .lnorm_max _ a b _ L1 0 1 [L3,L2,L1] (.loffset_base _ (fun _ h => nomatch h)) ?_ dom
  refine .lnlist_snoc _ L1 p1 (.max L2 L3) L2 p2 L1 N3 0 1 1 1 1 [L3,L2] a1 (offS 1) (by simp) ?_ (offS 2) lt12
    (offS 1) ?_ rfl (fun h => nomatch h)
  · exact .lnlist_snoc _ L2 p2 L3 L3 p3 L2 (.max L2 L3) 0 1 1 1 1 [L3] a2 (offS 2) (by simp)
      (.lnlist_one _ L3 p3 L3 0 1 a3 (offS 3) (offS 3)) (offS 3) lt23 (offS 2) (by show LMaxS (S (.param 2)) (S (.param 3)) (.max (S (.param 2)) (S (.param 3))); familyMaxFact) rfl
      (fun h => nomatch h)
  · show LMaxS (S (.param 1)) (.max (S (.param 2)) (S (.param 3))) (.max (S (.param 1)) (.max (S (.param 2)) (S (.param 3))))
    familyMaxFact


private theorem domLeaf1 : LDom L1 [L3,L2,L1] :=
  .ldom_leaf _ _ _ (nonMaxS 1) (normS' 1)
    (.ldomn_leaf _ L1 p1 p1 _ 2 1 1 (nonMaxS 1) (.lget_last [L3,L2] _ _ rfl) (offS 1) (offS 1) (Nat.le_refl _) (.inr rfl))
private theorem domLeaf2 : LDom L2 [L3,L2,L1] :=
  .ldom_leaf _ _ _ (nonMaxS 2) (normS' 2)
    (.ldomn_leaf _ L2 p2 p2 _ 1 1 1 (nonMaxS 2) (.lget_prev [L3,L2] _ _ 1 (by decide) (.lget_last [L3] _ _ rfl))
      (offS 2) (offS 2) (Nat.le_refl _) (.inr rfl))
private theorem domLeaf3 : LDom L3 [L3,L2,L1] :=
  .ldom_leaf _ _ _ (nonMaxS 3) (normS' 3)
    (.ldomn_leaf _ L3 p3 p3 _ 0 1 1 (nonMaxS 3)
      (.lget_prev [L3,L2] _ _ 0 (by decide) (.lget_prev [L3] _ _ 0 (by decide) (.lget_last [] _ _ rfl)))
      (offS 3) (offS 3) (Nat.le_refl _) (.inr rfl))

/-- The right-nested sorted form is normal. -/
private theorem normN3 : LNorm N3 N3 :=
  normGen (a := L1) (b := .max L2 L3)
    (.lnorm_arg _ _ L1 L1 L1 (.lflat_l _ _ _ (.lflat_leaf _ (nonMaxS 1))) (normS' 1) (.lflat_leaf _ (nonMaxS 1)))
    (.lnorm_arg _ _ L2 L2 L2 (.lflat_r _ _ _ (.lflat_l _ _ _ (.lflat_leaf _ (nonMaxS 2)))) (normS' 2) (.lflat_leaf _ (nonMaxS 2)))
    (.lnorm_arg _ _ L3 L3 L3 (.lflat_r _ _ _ (.lflat_r _ _ _ (.lflat_leaf _ (nonMaxS 3)))) (normS' 3) (.lflat_leaf _ (nonMaxS 3)))
    (.ldom_max _ _ _ domLeaf1 (.ldom_max _ _ _ domLeaf2 domLeaf3))

/-- The left-nested form normalizes to it. -/
private theorem normLeft : LNorm (.max (.max L1 L2) L3) N3 :=
  normGen (a := .max L1 L2) (b := L3)
    (.lnorm_arg _ _ L1 L1 L1 (.lflat_l _ _ _ (.lflat_l _ _ _ (.lflat_leaf _ (nonMaxS 1)))) (normS' 1) (.lflat_leaf _ (nonMaxS 1)))
    (.lnorm_arg _ _ L2 L2 L2 (.lflat_l _ _ _ (.lflat_r _ _ _ (.lflat_leaf _ (nonMaxS 2)))) (normS' 2) (.lflat_leaf _ (nonMaxS 2)))
    (.lnorm_arg _ _ L3 L3 L3 (.lflat_r _ _ _ (.lflat_leaf _ (nonMaxS 3))) (normS' 3) (.lflat_leaf _ (nonMaxS 3)))
    (.ldom_max _ _ _ (.ldom_max _ _ _ domLeaf1 domLeaf2) domLeaf3)

private theorem leqFieldGeneral : Leq N3 (.max (.max L1 L2) L3) := .geq_eq _ _ _ normLeft normN3


private theorem leqField : Leq (NL l1 l2 l3) (mx l1 l2 l3) := leqFieldGeneral


private theorem fieldScoped : Core.TermScoped (fun _ => True) (.fvar 5 (fieldTy l1 l2 l3)) := by
  simp [Core.TermScoped,fieldTy,A,B,Cc,S,Expr.lbr,Expr.fvb]

private theorem ctorOpen {G : Context} (op : NatWitnessOutParam.Slots G) :
    Opens ann G true 3 (ctorAt l1 l2 l3) [A l1,B l2,Cc l3,x l1 l2 l3]
      [.sort (S l1),.sort (S l2),outP l3,fieldTy l1 l2 l3] (atA l1 l2 l3) := by
  refine .pi (A := .sort (S l1)) (X := .sort (S l1))
    (B := .pi (.sort (S l2)) (.pi (outP l3) (.pi (.pi (.bvar 2) (.pi (.bvar 2) (.bvar 2)))
      (.app (.app (.app (F l1 l2 l3) (.bvar 3)) (.bvar 2)) (.bvar 1)))))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [A l1] rfl _ 0 (by decide)) ?_
  refine .pi (A := .sort (S l2)) (X := .sort (S l2))
    (B := .pi (outP l3) (.pi (.pi (A l1) (.pi (.bvar 2) (.bvar 2)))
      (.app (.app (.app (F l1 l2 l3) (A l1)) (.bvar 2)) (.bvar 1))))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [B l2] rfl _ 0 (by decide)) ?_
  refine .pi (A := outP l3) (X := .sort (S l3))
    (B := .pi (.pi (A l1) (.pi (B l2) (.bvar 2))) (.app (.app (.app (F l1 l2 l3) (A l1)) (B l2)) (.bvar 1)))
    (.inl rfl) (fun h => nomatch h) (.inr (NatWitnessOutParam.outConv' op l3)) (.inr (sortTyped l3))
    ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [Cc l3] rfl _ 0 (by decide)) ?_
  exact .pi (A := fieldTy l1 l2 l3) (X := fieldTy l1 l2 l3) (B := atA l1 l2 l3) (.inl rfl)
    (fun _ => .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h)) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ fieldScoped rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

private theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [A l1,B l2,Cc l3,mot] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [A l1,B l2,Cc l3] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [A l1,B l2] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [A l1] _ _ _ (by decide) (by decide)
            (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))))

private theorem fieldOrder : LocalsAfter [x l1 l2 l3] (arrayFvb pre) :=
  .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)

local macro "hmBinders" : tactic => `(tactic|
  simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,value,pre,minor,minorTy,mot,motTy,
    major,x,A,B,Cc,atA,fieldTy,F,Cm,N,Expr.fvb,Expr.lbr])

private theorem minorClosed : ClosePi Abs (.app mot (value l1 l2 l3)) [x l1 l2 l3] minorTy :=
  closePis [x l1 l2 l3] _ (by hmBinders)

private theorem recClosed : ClosePi Abs (.app mot major) (pre ++ [major]) recType := by
  rw [recTy_eq]
  exact closePis [major,minor,mot,Cc l3,B l2,A l1] _ (by hmBinders)

private theorem ruleClosed : CloseLam Abs (apps minor [x l1 l2 l3]) (pre ++ [x l1 l2 l3]) rhs := by
  rw [rhs_eq]
  exact closeLams [x l1 l2 l3,minor,mot,Cc l3,B l2,A l1] _ (by hmBinders)


private theorem constructorAdmission {G : Context} (op : NatWitnessOutParam.Slots G) (hann : ann 81 = some 1) :
    PlainConstructor ann (withTypes G block roles block.formers) (withTypes G block roles block.entries)
      block member ctor [A l1,B l2,Cc l3] pre mot minor (mx l1 l2 l3) false := by
  let T := withTypes G block roles block.formers
  have declared : T.1.constType 318 3 formerType 0 := publishedType roles G block.formers fe (.head _)
  have opT : NatWitnessOutParam.Slots T := opLift op roles block.formers
  refine ⟨formedCtor opT declared,?_⟩
  refine ⟨ctorAt l1 l2 l3,[x l1 l2 l3],[.sort (S l1),.sort (S l2),outP l3],[fieldTy l1 l2 l3],4,minorTy,
    [NL l1 l2 l3],instCP,ctorOpen ann opT,rfl,rfl,fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.bvar 1) (.bvar 0),apps minor [x l1 l2 l3],.app mot (value l1 l2 l3),.app mot (value l1 l2 l3),
    rhsLevels,?_,?_,(equation roles G).1,(equation roles G).2,.inl rfl⟩
  · intro t h
    change t ∈ [.sort (S l1),.sort (S l2),outP l3,fieldTy l1 l2 l3] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact .occurs_leaf _ _ rfl
    · exact .occurs_leaf _ _ rfl
    · exact .occurs_app _ _ _ false false
        (.occurs_const 81 [S (S l3)] _ false (.ind_member_snoc 81 318 [] [] false (.ind_member_nil _)))
        (.occurs_leaf _ _ rfl)
    · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
        (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl))
  · intro i t l ht hl
    cases i with
    | zero =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typeFieldStripped,.inl rfl⟩,.inr leqField⟩
    | succ i => cases ht
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.bvar 1) (.bvar 0)) 0 (by decide)

private theorem plainMember {G : Context} (op : NatWitnessOutParam.Slots G) (hann : ann 81 = some 1) :
    PlainMember roles ann (withColumns G block roles) block member := by
  have opC : NatWitnessOutParam.Slots (withColumns G block roles) := ⟨op.type,op.value,op.cls,op.elim⟩
  refine ⟨rfl,rfl,rfl,formedFormer opC,?_,?_⟩
  · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
      (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
        (.occurs_pi _ _ _ false false
          (.occurs_app _ _ _ false false
            (.occurs_const 81 [S (S q2)] _ false (.ind_member_snoc 81 318 [] [] false (.ind_member_nil _)))
            (.occurs_leaf _ _ rfl))
          (.occurs_leaf _ _ rfl)))
  refine ⟨mx l1 l2 l3,mx l1 l2 l3,[A l1,B l2,Cc l3],[.sort (S l1),.sort (S l2),outP l3],[minor],3,5,
    formerAt l1 l2 l3,.sort (mx l1 l2 l3),[false],rfl,
    ordered,instFP,formerOpen ann (opLift opC roles block.formers) hann,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,recClosed,recursorFormed roles _ opC⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann opC hann
  | succ i => cases hc

theorem familyStep {G : Context} (op : NatWitnessOutParam.Slots G) (hann : ann 81 = some 1) :
    FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann op hann) (by decide) (by decide) rfl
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


/-! The projection `HPow.hPow` at slot 321. -/

structure Slots (G : Context) : Prop where
  data : G.2.indData 318 3 0 1 0
  parent : G.2.ctorOf 319 318 0
  fields : G.2.ctorData 319 3 1 0
  universes : G.2.universeCount 318 = 3
  former : G.1.constType 318 3 formerType 0
  ctor : G.1.constType 319 3 ctorType 0

theorem publishedSlots (G : Context) : Slots (published roles G block) :=
  ⟨.inr ⟨member,.head _,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨member,.head _,ctor,rfl,rfl,rfl⟩,.inr ⟨member,.head _,ctor,.head _,rfl,rfl,rfl⟩,rfl,
    publishedType roles G block.entries fe (.head _),publishedType roles G block.entries ce (.tail _ (.head _))⟩

theorem Slots.point {G : Context} (s : Slots G) {p : Point} (off : p.index ≠ 318) :
    Slots (publishPoint G p) := by
  refine ⟨s.data,s.parent,s.fields,?_,.inl s.former,.inl s.ctor⟩
  change (if 318 = p.index then p.universes else G.2.universeCount 318) = 3
  rw [ite_eq_right (Ne.symm off),s.universes]

def projType : Expr :=
  .pi (.sort (S q0)) (.pi (.sort (S q1)) (.pi (outP q2)
    (.pi (.app (.app (.app (F q0 q1 q2) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.pi (.bvar 3) (.pi (.bvar 3) (.bvar 3))))))
def projValue : Expr :=
  .lam (.sort (S q0)) (.lam (.sort (S q1)) (.lam (outP q2)
    (.lam (.app (.app (.app (F q0 q1 q2) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.proj 318 0 (.bvar 0)))))
def projName : ConLeche.Name := key.str "hPow"
def projPoint : Point := ⟨321,projName,3,projType,.definition projValue⟩

private theorem instC0 : LInstS ctorType [q0,q1,q2] (ctorAt q0 q1 q2) := by
  unfold ctorType ctorAt NatWitnessOutParam.outP; hmLevels

private def self0 : Expr := .fvar 3 (atOut q0 q1 q2)

private theorem typeProjection {G : Context} (s : Slots G) (op : NatWitnessOutParam.Slots G)
    (decl : G.1.constType 318 3 formerType 0) :
    Core.Check G.1 G.2 (.proj 318 0 self0) (fieldOut q0 q1 q2) := by
  have hF : Core.Infer G.1 G.2 (F q0 q1 q2) (formerAt q0 q1 q2) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.former instF0 ⟨rfl,rfl⟩)
  have f1 := appInfer (Γ := G) (x := A q0) (A := .sort (S q0))
    (B := .pi (.sort (S q1)) (.pi (outP q2) (.sort (mx q0 q1 q2)))) hF rfl
    (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  have f2 := appInfer (Γ := G) (x := B q1) (A := .sort (S q1)) (B := .pi (outP q2) (.sort (mx q0 q1 q2))) f1 rfl
    (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  have f3 : Core.Infer G.1 G.2 (atOut q0 q1 q2) (.sort (mx q0 q1 q2)) :=
    appInfer (Γ := G) (x := Cout q2) (A := outP q2) (B := .sort (mx q0 q1 q2)) f2 rfl
      (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨atOut q0 q1 q2,atOut q0 q1 q2,ctorType,ctorAt q0 q1 q2,319,1,0,0,[q0,q1,q2],[A q0,B q1,Cout q2],[],[],
    s.universes.symm,by decide,s.parent,IotaWitness.spine 318 [q0,q1,q2] [A q0,B q1,Cout q2],rfl,instC0,
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,s.data,s.fields,s.ctor,?_,
    rfl,formerType,0,3,mx q0 q1 q2,s.former,
    .inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _))),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data (fieldOut q0 q1 q2) (atOut q0 q1 q2)
  · exact ⟨_,mx q0 q1 q2,f3,.inl rfl,rfl⟩
  · exact .proj_cursor_param [A q0,B q1] (Cout q2) (outP q2)
      (.pi (.pi (A q0) (.pi (B q1) (.bvar 2))) (.app (.app (.app (F q0 q1 q2) (A q0)) (B q1)) (.bvar 1))) _
      (.proj_cursor_param [A q0] (B q1) (.sort (S q1))
        (.pi (outP q2) (.pi (.pi (A q0) (.pi (.bvar 2) (.bvar 2)))
          (.app (.app (.app (F q0 q1 q2) (A q0)) (.bvar 2)) (.bvar 1)))) _
        (.proj_cursor_param [] (A q0) (.sort (S q0))
          (.pi (.sort (S q1)) (.pi (outP q2) (.pi (.pi (.bvar 2) (.pi (.bvar 2) (.bvar 2)))
            (.app (.app (.app (F q0 q1 q2) (.bvar 3)) (.bvar 2)) (.bvar 1))))) _
          .proj_cursor_nil (by decide) (plugCorrect [A q0] rfl _ 0 (by decide)))
        (by decide) (plugCorrect [B q1] rfl _ 0 (by decide)))
      (by decide) (plugCorrect [Cout q2] rfl _ 0 (by decide))


private theorem typeAtOut {G : Context} (decl : G.1.constType 318 3 formerType 0) :
    Core.Check G.1 G.2 (atOut q0 q1 q2) (.sort (mx q0 q1 q2)) := by
  have hF : Core.Check G.1 G.2 (F q0 q1 q2) (formerAt q0 q1 q2) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl decl instF0 ⟨rfl,rfl⟩)
  have f1 := appCheck (Γ := G) (A := .sort (S q0)) (B := .pi (.sort (S q1)) (.pi (outP q2) (.sort (mx q0 q1 q2))))
    hF (localA q0) rfl (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  have f2 := appCheck (Γ := G) (A := .sort (S q1)) (B := .pi (outP q2) (.sort (mx q0 q1 q2))) f1 (localB q1) rfl
    (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := outP q2) (B := .sort (mx q0 q1 q2)) f2 (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
    (by simp [Expr.lbr,A,F,outP,NatWitnessOutParam.outP]) ⟨rfl,rfl⟩

private theorem typeFieldOut {G : Context} (op : NatWitnessOutParam.Slots G) :
    Core.Check G.1 G.2 (fieldOut q0 q1 q2) (.sort (NL q0 q1 q2)) := by
  have cOut : Core.Check G.1 G.2 (Cout q2) (outP q2) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have inner := piAtR (Γ := G) (d := 3) (A := B q1) (B := Cout q2) (localB q1) cOut (.inr (NatWitnessOutParam.outRed op q2))
    (k := .max (S q1) (S q2)) (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,B,Cout,fieldOut])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut]) (by simp [Example.plug,Example.bind,A,B,Cout,fieldOut])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut])
  exact piAt (Γ := G) (d := 3) (A := A q0) (B := .pi (B q1) (Cout q2)) (localA q0) inner
    (k := NL q0 q1 q2) (by familyImaxFact) (by simp [Expr.fvb,Example.bind,A,B,Cout,fieldOut])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut]) (by simp [Example.plug,Example.bind,A,B,Cout,fieldOut])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut])

private theorem projFormed {G : Context} (op : NatWitnessOutParam.Slots G) (s : Slots G) :
    ∃ w, HasSort G projType w := by
  have p1 := piAt (Γ := G) (d := 3) (A := atOut q0 q1 q2) (B := fieldOut q0 q1 q2) (typeAtOut s.former)
    (typeFieldOut op) (by familyImaxFact)
    (by simp [Expr.fvb,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
    (by simp [Example.plug,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
  have p2 := piAt (Γ := G) (d := 2) (A := outP q2) (NatWitnessOutParam.outChecked op q2) p1
    (by familyImaxFact)
    (by simp [Expr.fvb,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
    (by simp [Example.plug,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
    (by simp [Expr.lbr,Example.bind,A,B,Cout,fieldOut,atOut,F,apps,outP,NatWitnessOutParam.outP])
  have p3 := piAt (Γ := G) (d := 1) (A := .sort (S q1)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p2
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort (S q0)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p3
    (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩


local macro "hmLamScope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,N,A,B,Cc,Cout,F,atOut,fieldOut,apps,outP,NatWitnessOutParam.outP,Expr.lbr,S])

private theorem projChecked {G : Context} (op : NatWitnessOutParam.Slots G) (s : Slots G) :
    Core.Check G.1 G.2 projValue projType := by
  open EqualityElimination in
  have l4 := lamCheck (Γ := G) (D := atOut q0 q1 q2) (d := 3) (b := .proj 318 0 (.bvar 0)) (T := fieldOut q0 q1 q2)
    (l := mx q0 q1 q2) (typeAtOut s.former) (typeProjection s op s.former) (by decide) ⟨rfl,rfl⟩ (by hmLamScope) (by decide)
  open EqualityElimination in
  have l3 := lamCheck (Γ := G) (D := outP q2)
    (b := .lam (.app (.app (.app (F q0 q1 q2) (A q0)) (B q1)) (.bvar 0)) (.proj 318 0 (.bvar 0)))
    (T := .pi (atOut q0 q1 q2) (fieldOut q0 q1 q2)) (d := 2) (l := S (S q2))
    (NatWitnessOutParam.outChecked op q2) l4 (by decide) ⟨rfl,rfl⟩ (by hmLamScope) (by decide)
  open EqualityElimination in
  have l2 := lamCheck (Γ := G) (D := .sort (S q1))
    (b := .lam (outP q2) (.lam (.app (.app (.app (F q0 q1 q2) (A q0)) (.bvar 1)) (.bvar 0)) (.proj 318 0 (.bvar 0))))
    (d := 1) (l := S (S q1)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) l3 (by decide) ⟨rfl,rfl⟩ (by hmLamScope) (by decide)
  exact EqualityElimination.lamCheck (Γ := G) (D := .sort (S q0))
    (b := .lam (.sort (S q1)) (.lam (outP q2) (.lam (.app (.app (.app (F q0 q1 q2) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.proj 318 0 (.bvar 0)))))
    (d := 0) (l := S (S q0)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) l2 (by decide) ⟨rfl,rfl⟩ (by hmLamScope) (by decide)

theorem projStep {G : Context} {auth : Point → Prop} (op : NatWitnessOutParam.Slots G) (s : Slots G)
    (fresh : Fresh G 321) (matched : auth projPoint) : PointStep auth G projPoint (publishPoint G projPoint) := by
  obtain ⟨w,formed⟩ := projFormed op s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,projType,projChecked op s,.inl rfl⟩



/-! The instance `instHPow` at slot 322, built from a `Pow` instance. -/

abbrev ua : Level := .param 0
abbrev ub : Level := .param 1
def instType : Expr :=
  .pi (.sort (S ua)) (.pi (.sort (S ub)) (.pi (.app (.app (.const 314 [ua,ub]) (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.const 318 [ua,ub,ua]) (.bvar 2)) (.bvar 1)) (.bvar 2))))
def instValue (pp : Nat) : Expr :=
  .lam (.sort (S ua)) (.lam (.sort (S ub)) (.lam (.app (.app (.const 314 [ua,ub]) (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.app (.const 319 [ua,ub,ua]) (.bvar 2)) (.bvar 1)) (.bvar 2))
      (.lam (.bvar 2) (.lam (.bvar 2)
        (.app (.app (.app (.app (.app (.const pp [ua,ub]) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))
def instName : ConLeche.Name := .str .anonymous "instHPow"
def instPoint (pp : Nat) : Point := ⟨322,instName,2,instType,.definition (instValue pp)⟩

/-- What `instHPow` reads besides the heterogeneous class: `outParam`, `Pow` and its projection at slot `pp`. -/
structure InstSlots (pp : Nat) (G : Context) : Prop where
  base : Slots G
  op : NatWitnessOutParam.Slots G
  powFormer : G.1.constType 314 2 NatWitnessPow.formerType 0
  powProj : G.1.constType pp 2 NatWitnessPow.projType 0

private def hpuu : Expr := .const 318 [ua,ub,ua]
private def mxu : Level := .max (S ua) (S ub)
private def formerUU : Expr := .pi (.sort (S ua)) (.pi (.sort (S ub)) (.pi (outP ua) (.sort mxu)))

private theorem instFUU : LInstS formerType [ua,ub,ua] formerUU := by
  unfold formerType formerAt formerUU mxu NatWitnessOutParam.outP; hmLevels

private theorem instCUU : LInstS ctorType [ua,ub,ua] (ctorAt ua ub ua) := by
  unfold ctorType ctorAt NatWitnessOutParam.outP; hmLevels

private theorem powFormerInst : LInstS NatWitnessPow.formerType [ua,ub]
    (.pi (.sort (S ua)) (.pi (.sort (S ub)) (.sort mxu))) := by
  unfold NatWitnessPow.formerType mxu; hmLevels

private theorem powProjInst : LInstS NatWitnessPow.projType [ua,ub] NatWitnessPow.projType := by
  unfold NatWitnessPow.projType; hmLevels

private def al : Expr := .fvar 0 (.sort (S ua))
private def bl : Expr := .fvar 1 (.sort (S ub))
private def powAt : Expr := .app (.app (.const 314 [ua,ub]) al) bl
private def inst0 : Expr := .fvar 2 powAt
private def xl : Expr := .fvar 3 al
private def yl : Expr := .fvar 4 bl
private def hpApp : Expr := .app (.app (.app hpuu al) bl) al

private theorem typePowAt {pp : Nat} {G : Context} (s : InstSlots pp G) : Core.Check G.1 G.2 powAt (.sort mxu) := by
  have f : Core.Check G.1 G.2 (.const 314 [ua,ub]) (.pi (.sort (S ua)) (.pi (.sort (S ub)) (.sort mxu))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.powFormer powFormerInst ⟨rfl,rfl⟩)
  have a : Core.Check G.1 G.2 al (.sort (S ua)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have b : Core.Check G.1 G.2 bl (.sort (S ub)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 := appCheck (Γ := G) (A := .sort (S ua)) f a rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := .sort (S ub)) f1 b rfl (by decide) ⟨rfl,rfl⟩

private theorem typeHpApp {pp : Nat} {G : Context} (s : InstSlots pp G) : Core.Check G.1 G.2 hpApp (.sort mxu) := by
  have hF : Core.Check G.1 G.2 hpuu formerUU := baseFull (.check_const _ _ 0 _ _ _ rfl s.base.former instFUU ⟨rfl,rfl⟩)
  have a : Core.Check G.1 G.2 al (.sort (S ua)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have b : Core.Check G.1 G.2 bl (.sort (S ub)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 := appCheck (Γ := G) (A := .sort (S ua)) hF a rfl (by decide) ⟨rfl,rfl⟩
  have f2 := appCheck (Γ := G) (A := .sort (S ub)) f1 b rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (A := outP ua) (A' := .sort (S ua)) f2 a
    (fun _ => NatWitnessOutParam.outConv s.op ua) rfl (by decide) ⟨rfl,rfl⟩

private theorem instFormed {pp : Nat} {G : Context} (s : InstSlots pp G) : ∃ w, HasSort G instType w := by
  have inner := piAt (Γ := G) (d := 2) (A := powAt) (B := hpApp) (typePowAt s) (typeHpApp s) (by familyImaxFact)
    (by simp [Expr.fvb,Example.bind,powAt,hpApp,al,bl,hpuu,S] <;> decide)
    (by simp [Expr.lbr,Example.bind,powAt,hpApp,al,bl,hpuu,S] <;> decide)
    (by simp [Example.plug,Example.bind,powAt,hpApp,al,bl,hpuu,S])
    (by simp [Expr.lbr,Example.bind,powAt,hpApp,al,bl,hpuu,S] <;> decide)
  have mid := piAt (Γ := G) (d := 1) (A := .sort (S ub)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) inner
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort (S ua)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) mid
    (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

local macro "hpInstScope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,al,bl,powAt,inst0,xl,yl,hpApp,hpuu,Expr.lbr,S])
local macro "hpFvb" : tactic => `(tactic|
  simp [Expr.fvb,Expr.lbr,Example.bind,al,bl,powAt,inst0,xl,yl,hpApp,hpuu,apps,S] <;> decide)

private theorem instChecked {pp : Nat} {G : Context} (s : InstSlots pp G) :
    Core.Check G.1 G.2 (instValue pp) instType := by
  have a : Core.Check G.1 G.2 al (.sort (S ua)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have b : Core.Check G.1 G.2 bl (.sort (S ub)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hc : Core.Check G.1 G.2 (.const 319 [ua,ub,ua]) (ctorAt ua ub ua) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.base.ctor instCUU ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := .sort (S ua)) hc a rfl (by decide) ⟨rfl,rfl⟩
  have h2 := appCheck (Γ := G) (A := .sort (S ub)) h1 b rfl (by decide) ⟨rfl,rfl⟩
  have h3 := appCheckC (Γ := G) (A := outP ua) (A' := .sort (S ua)) h2 a
    (fun _ => NatWitnessOutParam.outConv s.op ua) rfl (by decide) ⟨rfl,rfl⟩
  have head : Core.Check G.1 G.2 (.const pp [ua,ub]) NatWitnessPow.projType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.powProj powProjInst ⟨rfl,rfl⟩)
  have m1 := appCheck (Γ := G) (A := .sort (S ua)) head a rfl (by decide) ⟨rfl,rfl⟩
  have m2 := appCheck (Γ := G) (A := .sort (S ub)) m1 b rfl (by decide) ⟨rfl,rfl⟩
  have i0 : Core.Check G.1 G.2 inst0 powAt := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have m3 := appCheck (Γ := G) (A := powAt) m2 i0 rfl (by decide) ⟨rfl,rfl⟩
  have xc : Core.Check G.1 G.2 xl al := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have yc : Core.Check G.1 G.2 yl bl := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have m4 := appCheck (Γ := G) (A := al) m3 xc rfl (by decide) ⟨rfl,rfl⟩
  have m5 := appCheck (Γ := G) (A := bl) m4 yc rfl (by decide) ⟨rfl,rfl⟩
  open EqualityElimination in
  have yBody := lamCheck (Γ := G) (D := bl)
    (b := .app (.app (.app (.app (.app (.const pp [ua,ub]) al) bl) inst0) xl) (.bvar 0)) (T := al) (d := 4) (l := S ub)
    b m5 (by hpFvb) ⟨rfl,rfl⟩ (by hpInstScope) (by hpFvb)
  open EqualityElimination in
  have xBody := lamCheck (Γ := G) (D := al)
    (b := .lam bl (.app (.app (.app (.app (.app (.const pp [ua,ub]) al) bl) inst0) (.bvar 1)) (.bvar 0))) (T := .pi bl al)
    (d := 3) (l := S ua) a yBody (by hpFvb) ⟨rfl,rfl⟩ (by hpInstScope) (by hpFvb)
  have h4 := appCheck (Γ := G) (A := .pi al (.pi bl al)) h3 xBody rfl (by hpFvb) ⟨rfl,rfl⟩
  open EqualityElimination in
  have l2 := lamCheck (Γ := G) (D := powAt)
    (b := .app (.app (.app (.app (.const 319 [ua,ub,ua]) al) bl) al)
      (.lam al (.lam bl (.app (.app (.app (.app (.app (.const pp [ua,ub]) al) bl) (.bvar 2)) (.bvar 1)) (.bvar 0)))))
    (T := hpApp) (d := 2) (l := mxu) (typePowAt s) h4 (by hpFvb) ⟨rfl,rfl⟩ (by hpInstScope) (by hpFvb)
  open EqualityElimination in
  have l1 := lamCheck (Γ := G) (D := .sort (S ub))
    (b := .lam (.app (.app (.const 314 [ua,ub]) al) (.bvar 0))
      (.app (.app (.app (.app (.const 319 [ua,ub,ua]) al) (.bvar 1)) al)
        (.lam al (.lam (.bvar 2)
          (.app (.app (.app (.app (.app (.const pp [ua,ub]) al) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))
    (d := 1) (l := S (S ub)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) l2 (by hpFvb) ⟨rfl,rfl⟩ (by hpInstScope) (by hpFvb)
  exact EqualityElimination.lamCheck (Γ := G) (D := .sort (S ua)) (d := 0) (l := S (S ua))
    (b := .lam (.sort (S ub)) (.lam (.app (.app (.const 314 [ua,ub]) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.app (.const 319 [ua,ub,ua]) (.bvar 2)) (.bvar 1)) (.bvar 2))
        (.lam (.bvar 2) (.lam (.bvar 2)
          (.app (.app (.app (.app (.app (.const pp [ua,ub]) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) l1 (by hpFvb) ⟨rfl,rfl⟩ (by hpInstScope) (by hpFvb)

theorem instStep {pp : Nat} {G : Context} {auth : Point → Prop} (s : InstSlots pp G) (fresh : Fresh G 322)
    (matched : auth (instPoint pp)) : PointStep auth G (instPoint pp) (publishPoint G (instPoint pp)) := by
  obtain ⟨w,formed⟩ := instFormed s
  refine .admit fresh matched ⟨rfl,rfl,by simp [exprLpb,lpb,instPoint,instType,Expr.lbr,Expr.fvb,S,ua,ub]⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by simp [exprLpb,lpb,instPoint,instValue,apps,Expr.lbr,Expr.fvb,S,ua,ub]⟩,instType,instChecked s,.inl rfl⟩

/-- The exported names of the slots the class, its projection and its instance read, with `Pow.pow` at `pp`. -/
def names (pp : Nat) : Reserved.History := fun i =>
  if i = 81 then some (.str .anonymous "outParam")
  else if i = 314 then some (.str .anonymous "Pow") else if i = 315 then some ((ConLeche.Name.str .anonymous "Pow").str "mk")
  else if i = 318 then some key else if i = 319 then some (key.str "mk")
  else if i = pp then some ((ConLeche.Name.str .anonymous "Pow").str "pow") else none

theorem blockIdentity : Reserved.blockMatches (names 0) block = true := by decide
theorem projMatched : Reserved.pointMatches (names 0) projPoint = true := by decide

/-- The instance matches once `Pow.pow` is named at its slot; `400` stands for any such slot. -/
theorem instMatchedAt : Reserved.pointMatches (names 400) (instPoint 400) = true := by decide

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [fe,ce,re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

end VLean.TermAdmission.NatWitnessHPow
