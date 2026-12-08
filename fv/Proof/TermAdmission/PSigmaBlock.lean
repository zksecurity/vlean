/- The exported `PSigma` block at slots 230 (former), 231 (`PSigma.mk`) and 232 (`PSigma.rec`). The
family step is generic over the roles, the annotations and the context it extends, like the `PProd`
block it mirrors, with a dependent second parameter and a dependent second field. -/
import Proof.TermAdmission.NatAddWitnessPrefix

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.PSigmaBlock
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck appInfer bind agrees bindCorrect close closable closePis closeLams)
open NatAddWitness.PProdBlock (v0 v1 v2 S leqS1 leqS2 instLevels instLevelsL lget1 lget2 sortKept localKept piAt)

def name : ConLeche.Name := .str .anonymous "PSigma"

/-- The exported former type, before the block universes shift. -/
def psigmaFormer : Expr :=
  .pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.sort (.param 1)))
    (.sort (.max (.max (.succ .zero) (.param 0)) (.param 1))))
/-- The exported constructor type, before the block universes shift. -/
def psigmaCtor (f : Nat) : Expr :=
  .pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.sort (.param 1))) (.pi (.bvar 1) (.pi (.app (.bvar 1) (.bvar 0))
    (.app (.app (.const f [.param 0,.param 1]) (.bvar 3)) (.bvar 2)))))

def A : Expr := .fvar 0 (.sort v1)
def BT : Expr := .pi A (.sort v2)
def B : Expr := .fvar 1 BT
def F : Expr := .const 230 [v1,v2]
def C : Expr := .const 231 [v1,v2]
def atAB : Expr := .app (.app F A) B
def motTy : Expr := .pi atAB (.sort v0)
def mot : Expr := .fvar 2 motTy
def x : Expr := .fvar 4 A
def y : Expr := .fvar 5 (.app B x)
def value : Expr := apps C [A,B,x,y]
def minorTy : Expr := close true [y,x] (.app mot value)
def minor : Expr := .fvar 3 minorTy
def major : Expr := .fvar 4 atAB
def pre : List Expr := [A,B,mot,minor]
def recTy : Expr := close true [major,minor,mot,B,A] (.app mot major)
def rhs : Expr := close false [y,x,minor,mot,B,A] (apps minor [x,y])
def ctor : Constructor := ⟨⟨231,.str name "mk",psigmaCtor 230⟩,2,rhs⟩
def member : Member := ⟨⟨230,name,psigmaFormer⟩,0,[ctor],⟨232,.str name "rec",recTy⟩,false⟩
def block : Block := ⟨2,2,[member],false,true⟩

def shiftedFormer : Expr := .pi (.sort v1) (.pi (.pi (.bvar 0) (.sort v2)) (.sort S))
def shiftedCtor : Expr := .pi (.sort v1) (.pi (.pi (.bvar 0) (.sort v2)) (.pi (.bvar 1) (.pi (.app (.bvar 1) (.bvar 0))
  (.app (.app F (.bvar 3)) (.bvar 2)))))

variable (roles : Roles) (ann : Nat → Option Nat) (base : Context)
variable {Γ : Context}

theorem piKept (a b : Expr) : Strips ann (.pi a b) (.pi a b) :=
  .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h)

theorem formerOpen : Opens ann Γ false 0 shiftedFormer [A,B] [.sort v1,BT] (.sort S) := by
  refine .pi (A := .sort v1) (X := .sort v1) (B := .pi (.pi (.bvar 0) (.sort v2)) (.sort S)) (.inl rfl)
    (fun _ => sortKept ann _) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (plugCorrect [A] rfl _ 0 (by decide)) ?_
  exact .pi (A := BT) (X := BT) (B := .sort S) (.inl rfl) (fun _ => piKept ann _ _) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,⟨⟨trivial,rfl,by decide,trivial⟩,trivial⟩⟩ rfl (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem fvarAppKept (d : Nat) (t a : Expr) : Strips ann (.app (.fvar d t) a) (.app (.fvar d t) a) :=
  .keep (head := .fvar d t) (args := [a]) (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))
    (fun _ _ h => nomatch h)

theorem ctorOpen : Opens ann Γ true 2 shiftedCtor [A,B,x,y] [.sort v1,BT,A,.app B x] atAB := by
  refine .pi (A := .sort v1) (X := .sort v1)
    (B := .pi (.pi (.bvar 0) (.sort v2)) (.pi (.bvar 1) (.pi (.app (.bvar 1) (.bvar 0)) (.app (.app F (.bvar 3)) (.bvar 2)))))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [A] rfl _ 0 (by decide)) ?_
  refine .pi (A := BT) (X := BT) (B := .pi A (.pi (.app (.bvar 1) (.bvar 0)) (.app (.app F A) (.bvar 2))))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,⟨⟨trivial,rfl,by decide,trivial⟩,trivial⟩⟩ rfl (plugCorrect [B] rfl _ 0 (by decide)) ?_
  refine .pi (A := A) (X := A) (B := .pi (.app B (.bvar 0)) atAB) (.inl rfl) (fun _ => localKept ann _ _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,⟨trivial,rfl,by decide,trivial⟩⟩ rfl
    (plugCorrect [x] rfl _ 0 (by decide)) ?_
  exact .pi (A := .app B x) (X := .app B x) (B := atAB) (.inl rfl) (fun _ => fvarAppKept ann _ _ _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    (by simp [Core.TermScoped,A,B,BT,x,Expr.lbr,Expr.fvb]) rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

def fe : Entry := ⟨member.former,.former 0,2⟩
def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,2⟩
def re : Entry := ⟨member.recursor,.recursor 0,3⟩

local macro "levelsAt3" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_prev [_,_] _ _ _ (by decide) (.lget_last [_] _ _ rfl)
  | exact .lget_prev [_,_] _ _ _ (by decide) (.lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl))
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

theorem recLevels : LInstS recTy [v0,v1,v2] recTy := by levelsAt3
theorem rhsLevels : LInstS rhs [v0,v1,v2] rhs := by levelsAt3

theorem instFormer : LInstS psigmaFormer [v1,v2] shiftedFormer :=
  .linsts_pi _ _ _ _ _ rfl
    (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ lget1))
    (.linsts_pi _ _ _ _ _ rfl
      (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
        (.linsts_sort _ _ _ rfl (.linstls_param 1 _ _ lget2)))
      (.linsts_sort _ _ _ rfl instLevels))

theorem instFormerP : LInst psigmaFormer [v1,v2] shiftedFormer :=
  .linst_pi _ _ _ _ _ rfl (.linst_sort _ _ _ rfl (.linstl_param 0 _ _ lget1))
    (.linst_pi _ _ _ _ _ rfl
      (.linst_pi _ _ _ _ _ rfl (.linst_skip _ _ rfl rfl) (.linst_sort _ _ _ rfl (.linstl_param 1 _ _ lget2)))
      (.linst_sort _ _ _ rfl instLevelsL))

theorem instCtorP : LInst (psigmaCtor 230) [v1,v2] shiftedCtor :=
  .linst_pi _ _ _ _ _ rfl (.linst_sort _ _ _ rfl (.linstl_param 0 _ _ lget1))
    (.linst_pi _ _ _ _ _ rfl
      (.linst_pi _ _ _ _ _ rfl (.linst_skip _ _ rfl rfl) (.linst_sort _ _ _ rfl (.linstl_param 1 _ _ lget2)))
      (.linst_pi _ _ _ _ _ rfl (.linst_skip _ _ rfl rfl)
        (.linst_pi _ _ _ _ _ rfl (.linst_skip _ _ rfl rfl)
          (.linst_app _ _ _ _ _ rfl
            (.linst_app _ _ _ _ _ rfl
              (.linst_const _ _ _ _ rfl
                (.linsta_snoc [.param 0] [v1] _ _ _
                  (.linsta_snoc [] [] _ _ _ (.linsta_nil _) (.linstl_param 0 _ _ lget1))
                  (.linstl_param 1 _ _ lget2)))
              (.linst_skip _ _ rfl rfl))
            (.linst_skip _ _ rfl rfl)))))

theorem instCtorS : LInstS (psigmaCtor 230) [v1,v2] shiftedCtor := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linsts_sort _ _ _ rfl (.linstls_param 0 _ _ lget1)
  | exact .linsts_sort _ _ _ rfl (.linstls_param 1 _ _ lget2)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | exact .linstls_param 0 _ _ lget1
  | exact .linstls_param 1 _ _ lget2

theorem publishedType (Γ : Context) (es : List Entry) (e : Entry) (mem : e ∈ es) :
    (withTypes Γ block roles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

section Typing
variable {G : Context}

theorem checkA : Core.Check G.1 G.2 A (.sort v1) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem checkB : Core.Check G.1 G.2 B BT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem checkF (hF : G.1.constType 230 2 psigmaFormer 0) : Core.Check G.1 G.2 F shiftedFormer :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hF instFormer ⟨rfl,rfl⟩)

theorem checkAtAB (hF : G.1.constType 230 2 psigmaFormer 0) : Core.Check G.1 G.2 atAB (.sort S) := by
  have h1 := appCheck (Γ := G) (A := .sort v1) (B := .pi (.pi (.bvar 0) (.sort v2)) (.sort S)) (checkF hF) checkA rfl
    (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := BT) (B := .sort S) h1 checkB rfl (by decide) ⟨rfl,rfl⟩

theorem checkC (hC : G.1.constType 231 2 (psigmaCtor 230) 0) : Core.Check G.1 G.2 C shiftedCtor :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hC instCtorS ⟨rfl,rfl⟩)

theorem checkX : Core.Check G.1 G.2 x A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem checkY : Core.Check G.1 G.2 y (.app B x) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem checkBx : Core.Check G.1 G.2 (.app B x) (.sort v2) :=
  appCheck (Γ := G) (A := A) (B := .sort v2) checkB checkX rfl (by decide) ⟨rfl,rfl⟩

theorem checkValue (hC : G.1.constType 231 2 (psigmaCtor 230) 0) : Core.Check G.1 G.2 value atAB := by
  have p := appCheck (Γ := G) (A := .sort v1)
    (B := .pi (.pi (.bvar 0) (.sort v2)) (.pi (.bvar 1) (.pi (.app (.bvar 1) (.bvar 0)) (.app (.app F (.bvar 3)) (.bvar 2)))))
    (checkC hC) checkA rfl (by decide) ⟨rfl,rfl⟩
  have q := appCheck (Γ := G) (A := BT) (B := .pi A (.pi (.app (.bvar 1) (.bvar 0)) (.app (.app F A) (.bvar 2)))) p
    checkB rfl (by decide) ⟨rfl,rfl⟩
  have r := appCheck (Γ := G) (A := A) (B := .pi (.app B (.bvar 0)) atAB) q checkX rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := .app B x) (B := atAB) r checkY rfl (by decide) ⟨rfl,rfl⟩

end Typing

theorem recursorFormed (Γ : Context) :
    ∃ u, Core.Check (withTypes Γ block roles block.entries).1 (withTypes Γ block roles block.entries).2
      member.recursor.type (.sort u) := by
  let R := withTypes Γ block roles block.entries
  have declF : R.1.constType 230 2 psigmaFormer 0 := publishedType roles Γ block.entries fe (.head _)
  have declC : R.1.constType 231 2 (psigmaCtor 230) 0 :=
    publishedType roles Γ block.entries ce (.tail _ (.head _))
  have cAB := checkAtAB (G := R) declF
  have motCheck : Core.Check R.1 R.2 mot motTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mv : Core.Check R.1 R.2 (.app mot major) (.sort v0) :=
    appCheck (Γ := R) (A := atAB) (B := .sort v0) motCheck (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
      (by decide) ⟨by simp [Expr.lbr,mot,major,motTy,atAB,F,A,B,BT],rfl⟩
  have mval : Core.Check R.1 R.2 (.app mot value) (.sort v0) :=
    appCheck (Γ := R) (A := atAB) (B := .sort v0) motCheck (checkValue declC) rfl (by decide)
      ⟨by simp [Expr.lbr,mot,motTy,value,atAB,F,A,B,BT,C,x,y,apps],rfl⟩
  have motSort : Core.Check R.1 R.2 motTy (.sort _) :=
    piCheck (Γ := R) (A := atAB) (B := .sort v0) cAB (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  have majorPi := piAt (Γ := R) (d := 4) cAB mv (by familyImaxFact) (by decide) (by decide) rfl rfl
  have fieldY := piAt (Γ := R) (d := 5) (checkBx (G := R)) mval (by familyImaxFact) (by decide) (by decide) rfl rfl
  have minorSort := piAt (Γ := R) (d := 4) (checkA (G := R)) fieldY (by familyImaxFact) (by decide) (by decide) rfl rfl
  have minorPi := piAt (Γ := R) (d := 3) minorSort majorPi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have motPi := piAt (Γ := R) (d := 2) motSort minorPi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have btSort : Core.Check R.1 R.2 BT (.sort _) :=
    piCheck (Γ := R) (A := A) (B := .sort v2) (checkA (G := R)) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl
  have bPi := piAt (Γ := R) (d := 1) (A := BT) btSort motPi
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have top := piAt (Γ := R) (d := 0) (A := .sort v1) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) bPi
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,top⟩

theorem equation (Γ : Context) :
    let R := withTypes Γ block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 232 [v0,v1,v2]) pre) value) (.app mot value) ∧
    Core.Infer R.1 R.2 (apps minor [x,y]) (.app mot value) := by
  let R := withTypes Γ block roles block.entries
  have head : Core.Infer R.1 R.2 (.const 232 [v0,v1,v2]) recTy :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles Γ block.entries re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have f := appInfer (Γ := R) (x := A) head rfl (by decide) ⟨rfl,rfl⟩
  have f2 := appInfer (Γ := R) (x := B) f rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := R) (x := mot) f2 rfl (by decide) ⟨rfl,rfl⟩
  have h := appInfer (Γ := R) (x := minor) g rfl (by decide) ⟨rfl,rfl⟩
  have ih : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have ix := appInfer (Γ := R) (x := x) ih rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨appInfer (Γ := R) (x := value) h rfl (by decide) ⟨rfl,rfl⟩,
    appInfer (Γ := R) (x := y) ix rfl (by decide) ⟨rfl,rfl⟩⟩

theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [A,B,mot] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [A,B] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [A] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))))

theorem fieldOrder : LocalsAfter [x,y] (arrayFvb pre) :=
  .locals_after_snoc [x] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))

local macro "psigmaBinders" : tactic => `(tactic|
  simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,value,pre,minor,minorTy,mot,motTy,
    major,x,y,A,B,BT,atAB,F,C,Expr.fvb,Expr.lbr])

theorem minorClosed : ClosePi Abs (.app mot value) [x,y] minorTy :=
  closePis [y,x] _ (by psigmaBinders)

theorem recClosed : ClosePi Abs (.app mot major) (pre ++ [major]) recTy := by
  exact closePis [major,minor,mot,B,A] _ (by psigmaBinders)

theorem ruleClosed : CloseLam Abs (apps minor [x,y]) (pre ++ [x,y]) rhs := by
  exact closeLams [y,x,minor,mot,B,A] _ (by psigmaBinders)

/-! The raw (unshifted) former and constructor types are well-formed. -/

open NatAddWitness.PProdBlock (Sraw instRaw)

theorem instFormerRaw : LInstS psigmaFormer [v0,v1] psigmaFormer :=
  .linsts_pi _ _ _ _ _ rfl
    (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_prev [v0] _ _ 0 (by decide) (.lget_last [] _ _ rfl))))
    (.linsts_pi _ _ _ _ _ rfl
      (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
        (.linsts_sort _ _ _ rfl (.linstls_param 1 _ _ (.lget_last [v0] _ _ rfl))))
      (.linsts_sort _ _ _ rfl instRaw))

def a0 : Expr := .fvar 0 (.sort v0)
def b0 : Expr := .fvar 1 (.pi a0 (.sort v1))
def F0 : Expr := .const 230 [v0,v1]
def x0 : Expr := .fvar 2 a0
def y0 : Expr := .fvar 3 (.app b0 x0)

theorem formedFormer (Γ : Context) : ∃ u, HasSort Γ psigmaFormer u := by
  have a0c : Core.Check Γ.1 Γ.2 a0 (.sort v0) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have inner := piCheck (Γ := Γ) (A := a0) (B := .sort v1) a0c (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (by familyImaxFact) rfl
  have mid := piAt (Γ := Γ) (d := 1) (A := .pi a0 (.sort v1)) (B := .sort Sraw) inner
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := Γ) (d := 0) (A := .sort v0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) mid
    (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem constructorFormed {G : Context} (hF : G.1.constType 230 2 psigmaFormer 0) :
    ∃ u, HasSort G (psigmaCtor 230) u := by
  have fc : Core.Check G.1 G.2 F0 psigmaFormer :=
    baseFull (.check_const _ _ 0 _ _ _ rfl hF instFormerRaw ⟨rfl,rfl⟩)
  have a0c : Core.Check G.1 G.2 a0 (.sort v0) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have b0c : Core.Check G.1 G.2 b0 (.pi a0 (.sort v1)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have x0c : Core.Check G.1 G.2 x0 a0 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := .sort v0) (B := .pi (.pi (.bvar 0) (.sort v1)) (.sort Sraw)) fc a0c rfl
    (by decide) ⟨rfl,rfl⟩
  have c2 := appCheck (Γ := G) (A := .pi a0 (.sort v1)) (B := .sort Sraw) c1 b0c rfl (by decide) ⟨rfl,rfl⟩
  have bx := appCheck (Γ := G) (A := a0) (B := .sort v1) b0c x0c rfl (by decide) ⟨rfl,rfl⟩
  have p3 := piAt (Γ := G) (d := 3) (A := .app b0 x0) (B := .app (.app F0 a0) b0) bx c2
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have p2 := piAt (Γ := G) (d := 2) (A := a0) (B := .pi (.app b0 x0) (.app (.app F0 a0) b0)) a0c p3
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have bt := piCheck (Γ := G) (A := a0) (B := .sort v1) a0c (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (by familyImaxFact) rfl
  have p1 := piAt (Γ := G) (d := 1) (A := .pi a0 (.sort v1)) bt p2
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort v0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1
    (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem constructorAdmission (Γ : Context) :
    PlainConstructor ann (withTypes Γ block roles block.formers) (withTypes Γ block roles block.entries)
      block member ctor [A,B] pre mot minor S false := by
  have declF : (withTypes Γ block roles block.formers).1.constType 230 2 psigmaFormer 0 :=
    publishedType roles Γ block.formers fe (.head _)
  have fieldOk : HasSort (withTypes Γ block roles block.formers) A v1 :=
    ⟨.sort v1,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩
  have fieldOk2 : HasSort (withTypes Γ block roles block.formers) (.app B x) v2 :=
    ⟨.sort v2,checkBx,.inl rfl⟩
  refine ⟨constructorFormed declF,?_⟩
  refine ⟨shiftedCtor,[x,y],[.sort v1,BT],[A,.app B x],3,minorTy,[v1,v2],instCtorP,ctorOpen ann,rfl,rfl,
    fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.app (.bvar 2) (.bvar 1)) (.bvar 0),apps minor [x,y],.app mot value,.app mot value,
    rhsLevels,?_,?_,(equation roles Γ).1,(equation roles Γ).2,.inl rfl⟩
  · intro t ht
    change t ∈ [.sort v1,BT,A,.app B x] at ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact .occurs_leaf _ _ rfl
    · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)
    · exact .occurs_leaf _ _ rfl
    · exact .occurs_app _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)
  · intro i t l ht hl
    cases i with
    | zero =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨fieldOk,.inr leqS1⟩
    | succ i =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj ht
        obtain rfl := Option.some.inj hl
        exact ⟨fieldOk2,.inr leqS2⟩
      | succ i => cases ht
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) 0 (by decide)

theorem plainMember : PlainMember roles ann (withColumns base block roles) block member := by
  refine ⟨rfl,rfl,rfl,formedFormer _,?_,?_⟩
  · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
      (.occurs_pi _ _ _ false false
        (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)) (.occurs_leaf _ _ rfl))
  refine ⟨S,S,[A,B],[.sort v1,BT],[minor],2,4,shiftedFormer,.sort S,[false],rfl,?_,instFormerP,
    formerOpen ann,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · exact ordered
  · intro i c z flag hc hz hf
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hz
      obtain rfl := Option.some.inj hf
      exact constructorAdmission roles ann (withColumns base block roles)
    | succ i => cases hc
  · exact recClosed
  · exact recursorFormed roles (withColumns base block roles)

theorem familyStep : FamilyStep roles ann base block (published roles base block) :=
  FamilyStep.plain member (plainMember roles ann base) (by decide) (by decide) rfl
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

/-- The block's former and constructor agree with the reserved PSigma identity. The block mentions no
external constant, so any history gives the same answer. -/
theorem matched (h : Reserved.History) : Reserved.blockMatches h block = true := by
  have : ∀ h' : Reserved.History, Reserved.blockMatches h' block = Reserved.blockMatches (fun _ => none) block := by
    intro h'; rfl
  rw [this]; decide

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [fe,ce,re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

end VLean.TermAdmission.PSigmaBlock
