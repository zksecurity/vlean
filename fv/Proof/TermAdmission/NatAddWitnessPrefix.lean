import Proof.Families.Plain
import Proof.Families.ExampleTyping
import Proof.Families.ExampleBinders
import Proof.Families.ExampleLevels
import Proof.TermAdmission.StructuralFamilyShape
import Proof.TermAdmission.NaturalLiteralExample

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatAddWitness
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck appInfer bind agrees bindCorrect close closable closePis closeLams)
open StructuralShape (punitRecAt punitRhsAt)

/-! PUnit at indices 4, 5, 6 -/
namespace PUnitBlock

def name : ConLeche.Name := .str .anonymous "PUnit"
def u0 : Level := .param 0
def u1 : Level := .param 1
def F : Expr := .const 4 [u1]
def C : Expr := .const 5 [u1]
def motTy : Expr := .pi F (.sort u0)
def mot : Expr := .fvar 0 motTy
def minorTy : Expr := .app mot C
def minor : Expr := .fvar 1 minorTy
def major : Expr := .fvar 2 F
def pre : List Expr := [mot,minor]
def recTy : Expr := punitRecAt 4 5
def rhs : Expr := punitRhsAt 4 5
def ctor : Constructor := ⟨⟨5,.str name "unit",.const 4 [u0]⟩,0,rhs⟩
def member : Member := ⟨⟨4,name,.sort u0⟩,0,[ctor],⟨6,.str name "rec",recTy⟩,false⟩
def block : Block := ⟨1,0,[member],false,true⟩

theorem recTy_eq : recTy = close true [major,minor,mot] (.app mot major) := rfl
theorem rhs_eq : rhs = close false [minor,mot] minor := rfl


variable (roles : Roles) (ann : Nat → Option Nat) (base : Context)

theorem formedFormer (Γ : Context) : ∃ u, HasSort Γ member.former.type u :=
  ⟨.succ u0,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩

theorem ordered : LocalsAfter [mot,minor,major] 0 :=
  .locals_after_snoc [mot,minor] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [mot] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))

theorem recClosed : ClosePi Abs (.app mot major) [mot,minor,major] recTy := by
  rw [recTy_eq]
  exact closePis [major,minor,mot] _ (by
    simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,mot,minor,major,motTy,minorTy,F,C,Expr.fvb,Expr.lbr])

def fe : Entry := ⟨member.former,.former 0,1⟩
def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,1⟩
def re : Entry := ⟨member.recursor,.recursor 0,2⟩

theorem publishedType (Γ : Context) (es : List Entry) (e : Entry) (mem : e ∈ es) :
    (withTypes Γ block roles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

local macro "levelsAt" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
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

theorem recLevels : LInstS recTy [u0,u1] recTy := by levelsAt
theorem rhsLevels : LInstS rhs [u0,u1] rhs := by levelsAt

theorem equation (Γ : Context) :
    let R := withTypes Γ block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 6 [u0,u1]) pre) C) (.app mot C) ∧
    Core.Infer R.1 R.2 minor minorTy := by
  let R := withTypes Γ block roles block.entries
  have head : Core.Infer R.1 R.2 (.const 6 [u0,u1]) recTy :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles Γ block.entries re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have g := appInfer (Γ := R) (x := mot) head rfl (by decide) ⟨rfl,rfl⟩
  have h := appInfer (Γ := R) (x := minor) g rfl (by decide) ⟨rfl,rfl⟩
  have ih : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨appInfer (Γ := R) (x := C) h rfl (by decide) ⟨rfl,rfl⟩,ih⟩

theorem constructorAdmission (Γ : Context) :
    PlainConstructor ann (withTypes Γ block roles block.formers) (withTypes Γ block roles block.entries)
      block member ctor [] pre mot minor u1 true := by
  have declared : (withTypes Γ block roles block.formers).1.constType 4 1 (.sort u0) 0 :=
    publishedType roles Γ block.formers fe (.head _)
  refine ⟨⟨u0,.sort u0,baseFull (.check_const _ _ 0 _ _ _ rfl declared
    (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))) ⟨rfl,rfl⟩),.inl rfl⟩,?_⟩
  refine ⟨.const 4 [u1],[],[],[],1,minorTy,[],?_,?_,rfl,rfl,.locals_after_nil _,?_,rfl,?_,rfl,rfl,?_,?_,
    rhs,.bvar 0,minor,minorTy,.app mot C,rhsLevels,?_,?_,(equation roles Γ).1,(equation roles Γ).2,.inl rfl⟩
  · exact .linst_const _ _ _ _ rfl (.linsta_snoc [] [] _ _ _ (.linsta_nil _) (.linstl_param _ _ _ (.lget_last [] _ _ rfl)))
  · exact .nil _ rfl
  · intro a ha; simp at ha
  · intro i a l ha; simp at ha
  · exact .close_pi_nil _ rfl
  · have := closeLams [minor,mot] minor (by
      simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,mot,minor,motTy,minorTy,F,C,
        Expr.fvb,Expr.lbr])
    rw [← rhs_eq] at this
    exact this
  · repeat' first | exact .lam_tail_nil _ | apply LamTail.lam_tail_step
  · exact plugCorrect _ rfl (.bvar 0) 0 (by decide)

theorem piAt {Γ : Context} {d : Nat} {A B : Expr} {i j k : Level}
    (dom : Core.Check Γ.1 Γ.2 A (.sort i)) (cod : Core.Check Γ.1 Γ.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi A (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d A] 0 (bind d 0 B) = B)
    (cl : (Expr.pi A (bind d 0 B)).lbr = 0) :
    Core.Check Γ.1 Γ.2 (.pi A (bind d 0 B)) (.sort k) :=
  baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh
    (by have h := plugCorrect [.fvar d A] rfl (bind d 0 B) 0 bound; rwa [restore] at h)
    dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

local macro "levelImax" : tactic => `(tactic|
  apply LIMaxS.limax_plain <;> first | rfl | (intro h; simp_all [u0,u1]) | familyDistinctFact)

theorem recursorFormed (Γ : Context) :
    ∃ u, Core.Check (withTypes Γ block roles block.entries).1 (withTypes Γ block roles block.entries).2
      member.recursor.type (.sort u) := by
  let R := withTypes Γ block roles block.entries
  have declF : R.1.constType 4 1 (.sort u0) 0 := publishedType roles Γ block.entries fe (.head _)
  have declC : R.1.constType 5 1 (.const 4 [u0]) 0 :=
    publishedType roles Γ block.entries ce (.tail _ (.head _))
  have checkF : Core.Check R.1 R.2 F (.sort u1) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl declF
      (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))) ⟨rfl,rfl⟩)
  have checkC : Core.Check R.1 R.2 C F :=
    baseFull (.check_const _ _ 0 _ _ _ rfl declC (by levelsAt) ⟨rfl,rfl⟩)
  have motCheck : Core.Check R.1 R.2 mot motTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mv : Core.Check R.1 R.2 (.app mot major) (.sort u0) :=
    appCheck (Γ := R) (A := F) (B := .sort u0) motCheck (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
      (by decide) ⟨by simp [Expr.lbr,mot,major,motTy,F],rfl⟩
  have mc : Core.Check R.1 R.2 minorTy (.sort u0) :=
    appCheck (Γ := R) (A := F) (B := .sort u0) motCheck checkC rfl (by decide)
      ⟨by simp [Expr.lbr,mot,motTy,F,C],rfl⟩
  have majorPi := piAt (Γ := R) (d := 2) checkF mv (k := .imax u1 u0) (by levelImax) (by decide) (by decide) rfl rfl
  have minorPi := piAt (Γ := R) (d := 1) mc majorPi (k := .imax u0 (.imax u1 u0)) (by levelImax)
    (by decide) (by decide) rfl rfl
  have motSort : Core.Check R.1 R.2 motTy (.sort (.max u1 (.succ u0))) :=
    piCheck (Γ := R) (A := F) (B := .sort u0) checkF (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl
  have top := piAt (Γ := R) (d := 0) motSort minorPi
    (k := .imax (.max u1 (.succ u0)) (.imax u0 (.imax u1 u0))) (by levelImax) (by decide) (by decide) rfl rfl
  exact ⟨_,by
    have eq : member.recursor.type = close true [major,minor,mot] (.app mot major) := recTy_eq
    rw [eq]
    exact top⟩

theorem plainMember : PlainMember roles ann (withColumns base block roles) block member := by
  refine ⟨rfl,rfl,rfl,formedFormer _,.occurs_leaf _ _ rfl,?_⟩
  refine ⟨u1,u1,[],[],[minor],0,2,.sort u1,.sort u1,[true],rfl,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,?_,?_,?_⟩
  · exact ordered
  · exact .linst_sort _ _ _ rfl (.linstl_param _ _ _ (.lget_last [] _ _ rfl))
  · exact .nil _ rfl
  · exact .inl rfl
  · exact .inl rfl
  · rfl
  · rfl
  · intro i c x flag hc hx hf
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hx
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

end PUnitBlock

/-! The witness prefix: Nat at 0–3, PUnit at 4–6 -/

/-- The history after the reserved Nat block. -/
abbrev natPrior : List Declaration := [.family Example.Natural.block]
/-- The context after the reserved Nat block. -/
abbrev natContext : Context := NaturalLiteral.before

theorem reachesNat : Admits natPrior natContext := NaturalLiteral.reachesFamily

theorem punitFresh : ∀ e ∈ PUnitBlock.block.entries, Fresh natContext e.constant.index := by
  intro e he n t q hit
  change e ∈ [PUnitBlock.fe,PUnitBlock.ce,PUnitBlock.re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  obtain ⟨_,mem,hi,_,_⟩ := hit.resolve_left (fun h => h)
  change _ ∈ [_,_,_,_] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases he with rfl | rfl | rfl <;> rcases mem with rfl | rfl | rfl | rfl <;> exact absurd hi (by decide)


theorem punitNew : NewNames natPrior (.family PUnitBlock.block) := by
  intro c hc prev hprev old hold
  have hc' : c ∈ [(4,PUnitBlock.name),(5,PUnitBlock.name.str "unit"),(6,PUnitBlock.name.str "rec")] := hc
  have hprev' := List.mem_singleton.mp hprev
  subst hprev'
  have hold' : old ∈ [(0,ConLeche.natName),(1,ConLeche.natZeroName),(2,ConLeche.natSuccName),
    (3,ConLeche.natName.str "rec")] := hold
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc' hold'
  rcases hc' with rfl | rfl | rfl <;> rcases hold' with rfl | rfl | rfl | rfl <;> decide

theorem punitUnprotected : ∀ e ∈ PUnitBlock.block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [PUnitBlock.fe,PUnitBlock.ce,PUnitBlock.re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

/-- The history `[PUnit, Nat]` reaches the context after PUnit. -/
theorem reachesPUnit : Admits (.family PUnitBlock.block :: natPrior)
    (published (Reserved.roles (canonical natPrior)) natContext PUnitBlock.block) :=
  .family reachesNat punitFresh punitNew (fun e he pin => (punitUnprotected e he pin).elim)
    (PUnitBlock.familyStep _ _ _)

end VLean.TermAdmission.NatAddWitness
