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

end VLean.TermAdmission.PSigmaBlock
