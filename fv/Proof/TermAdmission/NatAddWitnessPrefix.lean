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


/-! PProd at indices 7, 8, 9 -/
namespace PProdBlock
open StructuralShape (pprodFormer pprodCtor pprodRecAt pprodRhsAt)

def name : ConLeche.Name := .str .anonymous "PProd"
def v0 : Level := .param 0
def v1 : Level := .param 1
def v2 : Level := .param 2
/-- The family's level at the shifted universes. -/
def S : Level := .max (.max (.succ .zero) v1) v2
def A : Expr := .fvar 0 (.sort v1)
def B : Expr := .fvar 1 (.sort v2)
def F : Expr := .const 7 [v1,v2]
def C : Expr := .const 8 [v1,v2]
def atAB : Expr := .app (.app F A) B
def motTy : Expr := .pi atAB (.sort v0)
def mot : Expr := .fvar 2 motTy
def x : Expr := .fvar 4 A
def y : Expr := .fvar 5 B
def value : Expr := apps C [A,B,x,y]
def minorTy : Expr := close true [y,x] (.app mot value)
def minor : Expr := .fvar 3 minorTy
def major : Expr := .fvar 4 atAB
def pre : List Expr := [A,B,mot,minor]
def recTy : Expr := pprodRecAt 7 8
def rhs : Expr := pprodRhsAt 7 8
def ctor : Constructor := ⟨⟨8,.str name "mk",pprodCtor 7⟩,2,rhs⟩
def member : Member := ⟨⟨7,name,pprodFormer⟩,0,[ctor],⟨9,.str name "rec",recTy⟩,false⟩
def block : Block := ⟨2,2,[member],false,true⟩

theorem recTy_eq : recTy = close true [major,minor,mot,B,A] (.app mot major) := rfl
theorem rhs_eq : rhs = close false [y,x,minor,mot,B,A] (apps minor [x,y]) := rfl


/-! Level facts: S normalizes to `max 1 (max v1 v2)`. -/

theorem nonMaxOne : nonMax (.succ .zero) := fun _ _ h => nomatch h
theorem nonMaxParam (i : Nat) : nonMax (.param i) := fun _ _ h => nomatch h
theorem baseZero : ∀ u : Level, Level.zero ≠ .succ u := fun _ h => nomatch h
theorem baseParam (i : Nat) : ∀ u : Level, Level.param i ≠ .succ u := fun _ h => nomatch h
theorem offOne : LOffset (.succ .zero) .zero 1 := .loffset_succ _ _ _ (.loffset_base _ baseZero)
theorem offParam (i : Nat) : LOffset (.param i) (.param i) 0 := .loffset_base _ (baseParam i)
theorem normOne : LNorm (.succ .zero) (.succ .zero) := .lnorm_atom _ _ _ offOne (.inl rfl)
theorem normParam (i : Nat) : LNorm (.param i) (.param i) := .lnorm_atom _ _ _ (offParam i) (.inr ⟨i,rfl⟩)

/-- The normal form of `max 1 v1`. -/
theorem normT : LNorm (.max (.succ .zero) v1) (.max (.succ .zero) v1) := by
  refine .lnorm_max _ (.succ .zero) v1 _ (.succ .zero) 0 1 [v1,.succ .zero] (.loffset_base _ (fun _ h => nomatch h)) ?_ ?_
  · refine .lnlist_snoc _ (.succ .zero) .zero v1 v1 v1 (.succ .zero) (.max (.succ .zero) v1) 0 1 0 0 1 [v1] ?_ offOne (by simp) ?_ (offParam 1) ?_ offOne ?_ rfl (fun _ => by decide)
    · exact .lnorm_arg _ _ (.succ .zero) (.succ .zero) (.succ .zero) (.lflat_l _ _ _ (.lflat_leaf _ nonMaxOne)) normOne
        (.lflat_leaf _ nonMaxOne)
    · exact .lnlist_one _ v1 v1 v1 0 0 (.lnorm_arg _ _ v1 v1 v1 (.lflat_r _ _ _ (.lflat_leaf _ (nonMaxParam 1))) (normParam 1)
        (.lflat_leaf _ (nonMaxParam 1))) (offParam 1) (offParam 1)
    · exact .llt_zero _ _ 0 0 v1 (.loffset_base _ baseZero) (offParam 1) (fun h => nomatch h)
    · exact .lmax_plain _ _ _ _ 1 0 (fun h => nomatch h) (fun h => nomatch h) offOne (offParam 1)
        (by left; exact .llt_zero _ _ 0 0 v1 (.loffset_base _ baseZero) (offParam 1) (fun h => nomatch h))
        (by simp [distinctChildren,v1]) (by simp [distinctChildren,v1])
  · refine .ldom_max _ _ _ (.ldom_leaf _ _ _ nonMaxOne normOne ?_) (.ldom_leaf _ _ _ (nonMaxParam 1) (normParam 1) ?_)
    · exact .ldomn_leaf _ (.succ .zero) .zero .zero _ 1 1 1 nonMaxOne (.lget_last [v1] _ _ rfl) offOne offOne
        (Nat.le_refl _) (.inl rfl)
    · exact .ldomn_leaf _ v1 v1 v1 _ 0 0 0 (nonMaxParam 1) (.lget_prev [v1] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
        (offParam 1) (offParam 1) (Nat.le_refl _) (.inr rfl)


theorem lt_one_param (i : Nat) : LLt (.succ .zero) (.param i) :=
  .llt_zero _ _ 1 0 (.param i) offOne (offParam i) (fun h => nomatch h)

theorem lt_zero_param (i : Nat) : LLt .zero (.param i) :=
  .llt_zero _ _ 0 0 (.param i) (.loffset_base _ baseZero) (offParam i) (fun h => nomatch h)

theorem lt_param_param : LLt v1 v2 :=
  .llt_param _ _ 0 0 1 2 (offParam 1) (offParam 2) (by decide)

/-- The normal form of `S`. -/
theorem normS : LNorm S (.max (.succ .zero) (.max v1 v2)) := by
  refine .lnorm_max _ (.max (.succ .zero) v1) v2 _ (.succ .zero) 0 1 [v2,v1,.succ .zero]
    (.loffset_base _ (fun _ h => nomatch h)) ?_ ?_
  · refine .lnlist_snoc _ (.succ .zero) .zero (.max v1 v2) v1 v1 (.succ .zero)
      (.max (.succ .zero) (.max v1 v2)) 0 1 0 0 1 [v2,v1] ?_ offOne (by simp) ?_ (offParam 1) (lt_zero_param 1) ?_ ?_ rfl
      (fun _ => by decide)
    · exact .lnorm_arg _ _ (.succ .zero) (.succ .zero) (.succ .zero)
        (.lflat_l _ _ _ (.lflat_l _ _ _ (.lflat_leaf _ nonMaxOne))) normOne (.lflat_leaf _ nonMaxOne)
    · refine .lnlist_snoc _ v1 v1 v2 v2 v2 v1 (.max v1 v2) 0 0 0 0 0 [v2] ?_ (offParam 1) (by simp) ?_
        (offParam 2) lt_param_param ?_ ?_ rfl (fun h => nomatch h)
      · exact .lnorm_arg _ _ v1 v1 v1 (.lflat_l _ _ _ (.lflat_r _ _ _ (.lflat_leaf _ (nonMaxParam 1))))
          (normParam 1) (.lflat_leaf _ (nonMaxParam 1))
      · exact .lnlist_one _ v2 v2 v2 0 0 (.lnorm_arg _ _ v2 v2 v2 (.lflat_r _ _ _ (.lflat_leaf _ (nonMaxParam 2)))
          (normParam 2) (.lflat_leaf _ (nonMaxParam 2))) (offParam 2) (offParam 2)
      · exact offParam 1
      · exact .lmax_plain _ _ _ _ 0 0 (fun h => nomatch h) (fun h => nomatch h) (offParam 1) (offParam 2)
          (.inl lt_param_param) (by simp [distinctChildren,v2]) (by simp [distinctChildren,v1])
    · exact offOne
    · exact .lmax_plain _ _ _ _ 1 0 (fun h => nomatch h) (fun h => nomatch h) offOne
        (.loffset_base _ (fun _ h => nomatch h))
        (.inl (.llt_zero _ _ 0 0 (.max v1 v2) (.loffset_base _ baseZero) (.loffset_base _ (fun _ h => nomatch h))
          (fun h => nomatch h)))
        (by simp [distinctChildren]; exact ⟨.inl (lt_one_param 1),.inl (lt_one_param 2)⟩)
        (by simp [distinctChildren])
  · refine .ldom_max _ _ _ (.ldom_max _ _ _ (.ldom_leaf _ _ _ nonMaxOne normOne ?_)
      (.ldom_leaf _ _ _ (nonMaxParam 1) (normParam 1) ?_)) (.ldom_leaf _ _ _ (nonMaxParam 2) (normParam 2) ?_)
    · exact .ldomn_leaf _ (.succ .zero) .zero .zero _ 2 1 1 nonMaxOne (.lget_last [v2,v1] _ _ rfl) offOne offOne
        (Nat.le_refl _) (.inl rfl)
    · exact .ldomn_leaf _ v1 v1 v1 _ 1 0 0 (nonMaxParam 1)
        (.lget_prev [v2,v1] _ _ 1 (by decide) (.lget_last [v2] _ _ rfl)) (offParam 1) (offParam 1)
        (Nat.le_refl _) (.inr rfl)
    · exact .ldomn_leaf _ v2 v2 v2 _ 0 0 0 (nonMaxParam 2)
        (.lget_prev [v2,v1] _ _ 0 (by decide) (.lget_prev [v2] _ _ 0 (by decide) (.lget_last [] _ _ rfl)))
        (offParam 2) (offParam 2) (Nat.le_refl _) (.inr rfl)


/-- The normal form of `max v1 v2`. -/
theorem normM : LNorm (.max v1 v2) (.max v1 v2) := by
  refine .lnorm_max _ v1 v2 _ v1 0 0 [v2,v1] (.loffset_base _ (fun _ h => nomatch h)) ?_ ?_
  · refine .lnlist_snoc _ v1 v1 v2 v2 v2 v1 (.max v1 v2) 0 0 0 0 0 [v2] ?_ (offParam 1) (by simp) ?_
      (offParam 2) lt_param_param ?_ ?_ rfl (fun h => nomatch h)
    · exact .lnorm_arg _ _ v1 v1 v1 (.lflat_l _ _ _ (.lflat_leaf _ (nonMaxParam 1))) (normParam 1)
        (.lflat_leaf _ (nonMaxParam 1))
    · exact .lnlist_one _ v2 v2 v2 0 0 (.lnorm_arg _ _ v2 v2 v2 (.lflat_r _ _ _ (.lflat_leaf _ (nonMaxParam 2)))
        (normParam 2) (.lflat_leaf _ (nonMaxParam 2))) (offParam 2) (offParam 2)
    · exact offParam 1
    · exact .lmax_plain _ _ _ _ 0 0 (fun h => nomatch h) (fun h => nomatch h) (offParam 1) (offParam 2)
        (.inl lt_param_param) (by simp [distinctChildren,v2]) (by simp [distinctChildren,v1])
  · exact .ldom_max _ _ _ (.ldom_leaf _ _ _ (nonMaxParam 1) (normParam 1)
      (.ldomn_leaf _ v1 v1 v1 _ 1 0 0 (nonMaxParam 1) (.lget_last [v2] _ _ rfl) (offParam 1) (offParam 1)
        (Nat.le_refl _) (.inr rfl)))
      (.ldom_leaf _ _ _ (nonMaxParam 2) (normParam 2)
      (.ldomn_leaf _ v2 v2 v2 _ 0 0 0 (nonMaxParam 2) (.lget_prev [v2] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
        (offParam 2) (offParam 2) (Nat.le_refl _) (.inr rfl)))

theorem leqSelf (i : Nat) : Leq (.param i) (.param i) := .geq_eq _ _ _ (normParam i) (normParam i)

theorem leqInMax1 : Leq v1 (.max v1 v2) :=
  .geq_max_l _ _ v1 v1 v2 v1 normM (normParam 1) (nonMaxParam 1) (.inl rfl) (leqSelf 1)

theorem leqInMax2 : Leq v2 (.max v1 v2) :=
  .geq_max_l _ _ v2 v1 v2 v2 normM (normParam 2) (nonMaxParam 2) (.inr rfl) (leqSelf 2)

theorem leqS1 : Leq v1 S :=
  .geq_max_l _ _ v1 (.succ .zero) (.max v1 v2) (.max v1 v2) normS (normParam 1) (nonMaxParam 1) (.inr rfl) leqInMax1

theorem leqS2 : Leq v2 S :=
  .geq_max_l _ _ v2 (.succ .zero) (.max v1 v2) (.max v1 v2) normS (normParam 2) (nonMaxParam 2) (.inr rfl) leqInMax2


variable (roles : Roles) (ann : Nat → Option Nat) (base : Context)

/-! Openings -/

theorem sortKept (w : Level) : Strips ann (.sort w) (.sort w) :=
  .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h)

theorem localKept (d : Nat) (t : Expr) : Strips ann (.fvar d t) (.fvar d t) :=
  .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h)

def shiftedFormer : Expr := .pi (.sort v1) (.pi (.sort v2) (.sort S))
def shiftedCtor : Expr := .pi (.sort v1) (.pi (.sort v2) (.pi (.bvar 1) (.pi (.bvar 1)
  (.app (.app F (.bvar 3)) (.bvar 2)))))

variable {Γ : Context}

theorem formerOpen : Opens ann Γ false 0 shiftedFormer [A,B] [.sort v1,.sort v2] (.sort S) := by
  refine .pi (A := .sort v1) (X := .sort v1) (B := .pi (.sort v2) (.sort S)) (.inl rfl) (fun _ => sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) ?_
  exact .pi (A := .sort v2) (X := .sort v2) (B := .sort S) (.inl rfl) (fun _ => sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ctorOpen : Opens ann Γ true 2 shiftedCtor [A,B,x,y] [.sort v1,.sort v2,A,B] atAB := by
  refine .pi (A := .sort v1) (X := .sort v1)
    (B := .pi (.sort v2) (.pi (.bvar 1) (.pi (.bvar 1) (.app (.app F (.bvar 3)) (.bvar 2)))))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [A] rfl _ 0 (by decide)) ?_
  refine .pi (A := .sort v2) (X := .sort v2) (B := .pi A (.pi (.bvar 1) (.app (.app F A) (.bvar 2))))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [B] rfl _ 0 (by decide)) ?_
  refine .pi (A := A) (X := A) (B := .pi B atAB) (.inl rfl) (fun _ => localKept ann _ _) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,⟨trivial,rfl,by decide,trivial⟩⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) ?_
  exact .pi (A := B) (X := B) (B := atAB) (.inl rfl) (fun _ => localKept ann _ _) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,⟨trivial,rfl,by decide,trivial⟩⟩ rfl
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

theorem lmaxOneV1 : LMaxS (.succ .zero) v1 (.max (.succ .zero) v1) := by familyMaxFact
theorem lmaxT2 : LMaxS (.max (.succ .zero) v1) v2 S := by familyMaxFact

theorem instLevels : LInstLS (.max (.max (.succ .zero) (.param 0)) (.param 1)) [v1,v2] S :=
  .linstls_max _ _ (.max (.succ .zero) v1) v2 _ _ (by decide)
    (.linstls_max _ _ (.succ .zero) v1 _ _ (by decide) (.linstls_skip _ _ rfl)
      (.linstls_param 0 _ _ (.lget_prev [v1] _ _ 0 (by decide) (.lget_last [] _ _ rfl))) lmaxOneV1)
    (.linstls_param 1 _ _ (.lget_last [v1] _ _ rfl)) lmaxT2

theorem instFormer : LInstS pprodFormer [v1,v2] shiftedFormer :=
  .linsts_pi _ _ _ _ _ rfl
    (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_prev [v1] _ _ 0 (by decide) (.lget_last [] _ _ rfl))))
    (.linsts_pi _ _ _ _ _ rfl
      (.linsts_sort _ _ _ rfl (.linstls_param 1 _ _ (.lget_last [v1] _ _ rfl)))
      (.linsts_sort _ _ _ rfl instLevels))


theorem lget1 : LGet [v1,v2] 0 v1 := .lget_prev [v1] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
theorem lget2 : LGet [v1,v2] 1 v2 := .lget_last [v1] _ _ rfl

theorem instLevelsL : LInstL (.max (.max (.succ .zero) (.param 0)) (.param 1)) [v1,v2] S :=
  .linstl_max _ _ (.max (.succ .zero) v1) v2 _
    (.linstl_max _ _ (.succ .zero) v1 _ (.linstl_skip _ _ rfl) (.linstl_param 0 _ _ lget1))
    (.linstl_param 1 _ _ lget2)

theorem instFormerP : LInst pprodFormer [v1,v2] shiftedFormer :=
  .linst_pi _ _ _ _ _ rfl (.linst_sort _ _ _ rfl (.linstl_param 0 _ _ lget1))
    (.linst_pi _ _ _ _ _ rfl (.linst_sort _ _ _ rfl (.linstl_param 1 _ _ lget2))
      (.linst_sort _ _ _ rfl instLevelsL))

theorem instCtorP : LInst (pprodCtor 7) [v1,v2] shiftedCtor :=
  .linst_pi _ _ _ _ _ rfl (.linst_sort _ _ _ rfl (.linstl_param 0 _ _ lget1))
    (.linst_pi _ _ _ _ _ rfl (.linst_sort _ _ _ rfl (.linstl_param 1 _ _ lget2))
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

theorem instCtorS : LInstS (pprodCtor 7) [v1,v2] shiftedCtor := by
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


/-! Typing -/

theorem publishedType (Γ : Context) (es : List Entry) (e : Entry) (mem : e ∈ es) :
    (withTypes Γ block roles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

section Typing
variable {G : Context}

theorem checkA : Core.Check G.1 G.2 A (.sort v1) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem checkB : Core.Check G.1 G.2 B (.sort v2) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem checkF (hF : G.1.constType 7 2 pprodFormer 0) : Core.Check G.1 G.2 F shiftedFormer :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hF instFormer ⟨rfl,rfl⟩)

theorem checkAtAB (hF : G.1.constType 7 2 pprodFormer 0) : Core.Check G.1 G.2 atAB (.sort S) := by
  have h1 := appCheck (Γ := G) (A := .sort v1) (B := .pi (.sort v2) (.sort S)) (checkF hF) checkA rfl
    (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := .sort v2) (B := .sort S) h1 checkB rfl (by decide) ⟨rfl,rfl⟩

theorem checkC (hC : G.1.constType 8 2 (pprodCtor 7) 0) : Core.Check G.1 G.2 C shiftedCtor :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hC instCtorS ⟨rfl,rfl⟩)

theorem checkValue (hC : G.1.constType 8 2 (pprodCtor 7) 0) : Core.Check G.1 G.2 value atAB := by
  have p := appCheck (Γ := G) (A := .sort v1)
    (B := .pi (.sort v2) (.pi (.bvar 1) (.pi (.bvar 1) (.app (.app F (.bvar 3)) (.bvar 2)))))
    (checkC hC) checkA rfl (by decide) ⟨rfl,rfl⟩
  have q := appCheck (Γ := G) (A := .sort v2) (B := .pi A (.pi (.bvar 1) (.app (.app F A) (.bvar 2)))) p
    checkB rfl (by decide) ⟨rfl,rfl⟩
  have r := appCheck (Γ := G) (A := A) (B := .pi B atAB) q (x := x) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := B) (B := atAB) r (x := y) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    rfl (by decide) ⟨rfl,rfl⟩

end Typing


/-! The raw (unshifted) former and constructor types are well-formed. -/

def Sraw : Level := .max (.max (.succ .zero) v0) v1

theorem lmaxRaw1 : LMaxS (.succ .zero) v0 (.max (.succ .zero) v0) := by familyMaxFact
theorem lmaxRaw2 : LMaxS (.max (.succ .zero) v0) v1 Sraw := by familyMaxFact

theorem instRaw : LInstLS (.max (.max (.succ .zero) (.param 0)) (.param 1)) [v0,v1] Sraw :=
  .linstls_max _ _ (.max (.succ .zero) v0) v1 _ _ (by decide)
    (.linstls_max _ _ (.succ .zero) v0 _ _ (by decide) (.linstls_skip _ _ rfl)
      (.linstls_param 0 _ _ (.lget_prev [v0] _ _ 0 (by decide) (.lget_last [] _ _ rfl))) lmaxRaw1)
    (.linstls_param 1 _ _ (.lget_last [v0] _ _ rfl)) lmaxRaw2

theorem instFormerRaw : LInstS pprodFormer [v0,v1] pprodFormer :=
  .linsts_pi _ _ _ _ _ rfl
    (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_prev [v0] _ _ 0 (by decide) (.lget_last [] _ _ rfl))))
    (.linsts_pi _ _ _ _ _ rfl
      (.linsts_sort _ _ _ rfl (.linstls_param 1 _ _ (.lget_last [v0] _ _ rfl)))
      (.linsts_sort _ _ _ rfl instRaw))

theorem formedFormer (Γ : Context) : ∃ u, HasSort Γ pprodFormer u :=
  ⟨_,_,piCheck (Γ := Γ) (A := .sort v0) (B := .pi (.sort v1) (.sort Sraw))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (piCheck (Γ := Γ) (A := .sort v1) (B := .sort Sraw) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl)
    (by familyImaxFact) rfl,.inl rfl⟩

def a0 : Expr := .fvar 0 (.sort v0)
def b0 : Expr := .fvar 1 (.sort v1)
def F0 : Expr := .const 7 [v0,v1]

theorem constructorFormed {G : Context} (hF : G.1.constType 7 2 pprodFormer 0) :
    ∃ u, HasSort G (pprodCtor 7) u := by
  have fc : Core.Check G.1 G.2 F0 pprodFormer :=
    baseFull (.check_const _ _ 0 _ _ _ rfl hF instFormerRaw ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := .sort v0) (B := .pi (.sort v1) (.sort Sraw)) fc
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check G.1 G.2 a0 (.sort v0)) rfl (by decide) ⟨rfl,rfl⟩
  have c2 := appCheck (Γ := G) (A := .sort v1) (B := .sort Sraw) c1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check G.1 G.2 b0 (.sort v1)) rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨_,_,piCheck (Γ := G) (A := .sort v0) (B := _)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (piCheck (Γ := G) (A := .sort v1) (B := _) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (piCheck (Γ := G) (A := a0) (B := _) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
        (piCheck (Γ := G) (A := b0) (B := _) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) c2
          (by familyImaxFact) rfl)
        (by familyImaxFact) rfl)
      (by familyImaxFact) rfl)
    (by familyImaxFact) rfl,.inl rfl⟩


theorem piAt {Γ : Context} {d : Nat} {A B : Expr} {i j k : Level}
    (dom : Core.Check Γ.1 Γ.2 A (.sort i)) (cod : Core.Check Γ.1 Γ.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi A (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d A] 0 (bind d 0 B) = B)
    (cl : (Expr.pi A (bind d 0 B)).lbr = 0) :
    Core.Check Γ.1 Γ.2 (.pi A (bind d 0 B)) (.sort k) :=
  baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh
    (by have h := plugCorrect [.fvar d A] rfl (bind d 0 B) 0 bound; rwa [restore] at h)
    dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

theorem recursorFormed (Γ : Context) :
    ∃ u, Core.Check (withTypes Γ block roles block.entries).1 (withTypes Γ block roles block.entries).2
      member.recursor.type (.sort u) := by
  let R := withTypes Γ block roles block.entries
  have declF : R.1.constType 7 2 pprodFormer 0 := publishedType roles Γ block.entries fe (.head _)
  have declC : R.1.constType 8 2 (pprodCtor 7) 0 :=
    publishedType roles Γ block.entries ce (.tail _ (.head _))
  have cAB := checkAtAB (G := R) declF
  have motCheck : Core.Check R.1 R.2 mot motTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mv : Core.Check R.1 R.2 (.app mot major) (.sort v0) :=
    appCheck (Γ := R) (A := atAB) (B := .sort v0) motCheck (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
      (by decide) ⟨by simp [Expr.lbr,mot,major,motTy,atAB,F,A,B],rfl⟩
  have mval : Core.Check R.1 R.2 (.app mot value) (.sort v0) :=
    appCheck (Γ := R) (A := atAB) (B := .sort v0) motCheck (checkValue declC) rfl (by decide)
      ⟨by simp [Expr.lbr,mot,motTy,value,atAB,F,A,B,C,x,y,apps],rfl⟩
  have motSort : Core.Check R.1 R.2 motTy (.sort _) :=
    piCheck (Γ := R) (A := atAB) (B := .sort v0) cAB (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  have majorPi := piAt (Γ := R) (d := 4) cAB mv (by familyImaxFact) (by decide) (by decide) rfl rfl
  have fieldY := piAt (Γ := R) (d := 5) (checkB (G := R)) mval (by familyImaxFact) (by decide) (by decide) rfl rfl
  have minorSort := piAt (Γ := R) (d := 4) (checkA (G := R)) fieldY (by familyImaxFact) (by decide) (by decide) rfl rfl
  have minorPi := piAt (Γ := R) (d := 3) minorSort majorPi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have motPi := piAt (Γ := R) (d := 2) motSort minorPi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have bPi := piAt (Γ := R) (d := 1) (A := .sort v2) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) motPi
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have top := piAt (Γ := R) (d := 0) (A := .sort v1) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) bPi
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,by
    have eq : member.recursor.type = close true [major,minor,mot,B,A] (.app mot major) := recTy_eq
    rw [eq]
    exact top⟩


theorem recLevels : LInstS recTy [v0,v1,v2] recTy := by levelsAt3
theorem rhsLevels : LInstS rhs [v0,v1,v2] rhs := by levelsAt3

theorem equation (Γ : Context) :
    let R := withTypes Γ block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 9 [v0,v1,v2]) pre) value) (.app mot value) ∧
    Core.Infer R.1 R.2 (apps minor [x,y]) (.app mot value) := by
  let R := withTypes Γ block roles block.entries
  have head : Core.Infer R.1 R.2 (.const 9 [v0,v1,v2]) recTy :=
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

local macro "pprodBinders" : tactic => `(tactic|
  simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,value,pre,minor,minorTy,mot,motTy,
    major,x,y,A,B,atAB,F,C,Expr.fvb,Expr.lbr])

theorem minorClosed : ClosePi Abs (.app mot value) [x,y] minorTy :=
  closePis [y,x] _ (by pprodBinders)

theorem recClosed : ClosePi Abs (.app mot major) (pre ++ [major]) recTy := by
  rw [recTy_eq]
  exact closePis [major,minor,mot,B,A] _ (by pprodBinders)

theorem ruleClosed : CloseLam Abs (apps minor [x,y]) (pre ++ [x,y]) rhs := by
  rw [rhs_eq]
  exact closeLams [y,x,minor,mot,B,A] _ (by pprodBinders)


theorem constructorAdmission (Γ : Context) :
    PlainConstructor ann (withTypes Γ block roles block.formers) (withTypes Γ block roles block.entries)
      block member ctor [A,B] pre mot minor S false := by
  have declF : (withTypes Γ block roles block.formers).1.constType 7 2 pprodFormer 0 :=
    publishedType roles Γ block.formers fe (.head _)
  have fieldOk : HasSort (withTypes Γ block roles block.formers) A v1 :=
    ⟨.sort v1,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩
  have fieldOk2 : HasSort (withTypes Γ block roles block.formers) B v2 :=
    ⟨.sort v2,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩
  refine ⟨constructorFormed declF,?_⟩
  refine ⟨shiftedCtor,[x,y],[.sort v1,.sort v2],[A,B],3,minorTy,[v1,v2],instCtorP,ctorOpen ann,rfl,rfl,
    fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.app (.bvar 2) (.bvar 1)) (.bvar 0),apps minor [x,y],.app mot value,.app mot value,
    rhsLevels,?_,?_,(equation roles Γ).1,(equation roles Γ).2,.inl rfl⟩
  · intro t ht
    change t ∈ [.sort v1,.sort v2,A,B] at ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact .occurs_leaf _ _ rfl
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
      (.occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl))
  refine ⟨S,S,[A,B],[.sort v1,.sort v2],[minor],2,4,shiftedFormer,.sort S,[false],rfl,?_,instFormerP,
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

end PProdBlock

/-! The witness prefix: Nat at 0–3, PUnit at 4–6, PProd at 7–9 -/

/-- The history after PUnit. -/
abbrev punitPrior : List Declaration := .family PUnitBlock.block :: natPrior
/-- The context after PUnit. -/
abbrev punitContext : Context := published (Reserved.roles (canonical natPrior)) natContext PUnitBlock.block

theorem pprodFresh : ∀ e ∈ PProdBlock.block.entries, Fresh punitContext e.constant.index := by
  intro e he n t q hit
  change e ∈ [PProdBlock.fe,PProdBlock.ce,PProdBlock.re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases hit with hit | ⟨e1,mem1,hi1,_,_⟩
  · rcases hit with hit | ⟨e2,mem2,hi2,_,_⟩
    · exact hit
    · change e2 ∈ [_,_,_,_] at mem2
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem2
      rcases he with rfl | rfl | rfl <;> rcases mem2 with rfl | rfl | rfl | rfl <;> exact absurd hi2 (by decide)
  · change e1 ∈ [PUnitBlock.fe,PUnitBlock.ce,PUnitBlock.re] at mem1
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem1
    rcases he with rfl | rfl | rfl <;> rcases mem1 with rfl | rfl | rfl <;> exact absurd hi1 (by decide)


theorem pprodNew : NewNames punitPrior (.family PProdBlock.block) := by
  intro c hc prev hprev old hold
  have hc' : c ∈ [(7,PProdBlock.name),(8,PProdBlock.name.str "mk"),(9,PProdBlock.name.str "rec")] := hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc' hprev
  rcases hprev with rfl | rfl
  · have hold' : old ∈ [(4,PUnitBlock.name),(5,PUnitBlock.name.str "unit"),(6,PUnitBlock.name.str "rec")] := hold
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hold'
    rcases hc' with rfl | rfl | rfl <;> rcases hold' with rfl | rfl | rfl <;> decide
  · have hold' : old ∈ [(0,ConLeche.natName),(1,ConLeche.natZeroName),(2,ConLeche.natSuccName),
      (3,ConLeche.natName.str "rec")] := hold
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hold'
    rcases hc' with rfl | rfl | rfl <;> rcases hold' with rfl | rfl | rfl | rfl <;> decide

theorem pprodUnprotected : ∀ e ∈ PProdBlock.block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [PProdBlock.fe,PProdBlock.ce,PProdBlock.re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

/-- The history `[PProd, PUnit, Nat]` reaches the context after PProd. -/
theorem reachesPProd : Admits (.family PProdBlock.block :: punitPrior)
    (published (Reserved.roles (canonical punitPrior)) punitContext PProdBlock.block) :=
  .family reachesPUnit pprodFresh pprodNew (fun e he pin => (pprodUnprotected e he pin).elim)
    (PProdBlock.familyStep _ _ _)

end VLean.TermAdmission.NatAddWitness
