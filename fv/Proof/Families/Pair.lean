import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Proof.Families.Plain

set_option autoImplicit false
namespace VLean.Core.Families.Example.Pair
open CoreSoundness
open CoreSoundness.Recursive (baseFull)

def one := Level.succ .zero
def blockSort := Level.imax .zero one
def type₀ := Expr.sort one
def u := Level.param 0
def former := Expr.const 4 []
def mk := Expr.const 5 []
def formerTy := Expr.pi type₀ type₀
def a := Expr.fvar 0 type₀
def atA := Expr.app former a
def motTy := Expr.pi atA (.sort u)
def mot := Expr.fvar 1 motTy
def x := Expr.fvar 3 a
def y := Expr.fvar 4 a
def value := apps mk [a,x,y]
def minorTy := close true [y,x] (.app mot value)
def minor := Expr.fvar 2 minorTy
def major := Expr.fvar 3 atA
def pre := [a,mot,minor]
def ctorTy := Expr.pi type₀ (.pi (.bvar 0) (.pi (.bvar 1) (.app former (.bvar 2))))
def recTy := close true [major,minor,mot,a] (.app mot major)
def rhs := close false [y,x,minor,mot,a] (apps minor [x,y])
def name := ConLeche.Name.str .anonymous "Pair"
def ctor : Constructor := ⟨⟨5,.str name "mk",ctorTy⟩,2,rhs⟩
def member : Member := ⟨⟨4,name,formerTy⟩,0,[ctor],⟨6,.str name "rec",recTy⟩,false⟩
def block : Block := ⟨0,1,[member],false,true⟩
def roles : Roles := fun _ _ => none

variable {Γ : Context} {annotations : Nat → Option Nat}

private theorem sortKept (v : Level) : Strips annotations (.sort v) (.sort v) :=
  .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h)

private theorem paramKept : Strips annotations a a :=
  .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h)

theorem formerOpen :
    Opens annotations Γ false 0 formerTy [a] [type₀] type₀ :=
  .pi (.inl rfl) (fun _ => sortKept _) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ctorOpen :
    Opens annotations Γ true 1 ctorTy [a,x,y] [type₀,a,a] atA := by
  refine .pi (A := type₀) (X := type₀) (B := .pi (.bvar 0) (.pi (.bvar 1) (.app former (.bvar 2))))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [a] rfl _ 0 (by decide)) ?_
  refine .pi (A := a) (X := a) (B := .pi a atA)
    (.inl rfl) (fun _ => paramKept) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,⟨trivial,rfl,by decide,trivial⟩⟩ rfl (.inst_skip _ _ _ rfl (by decide)) ?_
  exact .pi (A := a) (X := a) (B := atA)
    (.inl rfl) (fun _ => paramKept) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,⟨trivial,rfl,by decide,trivial⟩⟩ rfl (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

private theorem formerFormed : HasSort Γ formerTy (.succ one) :=
  ⟨_, piCheck (Γ := Γ) (A := type₀) (B := type₀) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (.limax_same _) rfl, .inl rfl⟩

private theorem oneOffset : LOffset one .zero 1 :=
  .loffset_succ _ _ _ (.loffset_base _ (fun _ h => nomatch h))

private theorem oneNorm : LNorm one one := .lnorm_atom _ _ _ oneOffset (.inl rfl)

private theorem blockSortNorm : LNorm blockSort one :=
  .lnorm_imax _ _ _ _ _ _ _ _ _ _ (.loffset_base _ (fun _ h => nomatch h))
    (.lnorm_atom _ _ 0 (.loffset_base _ (fun _ h => nomatch h)) (.inl rfl))
    oneNorm (.limax_zero_l _) oneOffset oneOffset

private theorem fieldFormed : HasSort Γ a one ∧ Leq one blockSort :=
  ⟨⟨_,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩,.geq_eq _ _ _ blockSortNorm oneNorm⟩

private theorem constructorFormed (g : Checked.Check Γ.1 Γ.2 former formerTy) :
    HasSort Γ ctorTy (.succ one) := by
  have var : Checked.Check Γ.1 Γ.2 a type₀ := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have app : Checked.Check Γ.1 Γ.2 atA type₀ :=
    appCheck (Γ := Γ) (A := type₀) (B := type₀) g var rfl (by decide) ⟨rfl,rfl⟩
  have tail := piCheck (Γ := Γ) (A := a) (B := atA) var app (.limax_same _) rfl
  have fields := piCheck (Γ := Γ) (A := a) (B := .pi a atA) var tail (.limax_same _) rfl
  refine ⟨_,piCheck (Γ := Γ) (A := type₀)
    (B := .pi (.bvar 0) (.pi (.bvar 1) (.app former (.bvar 2))))
    (baseFull (.check_sort one ⟨rfl,rfl⟩)) fields (by
      have off : LOffset one .zero 1 := .loffset_succ _ _ _ (.loffset_base _ (fun _ h => nomatch h))
      exact .limax_pos _ _ _ rfl (.lmax_explicit _ _ 2 1 (.loffset_succ _ _ _ off) off)) rfl,.inl rfl⟩

private theorem monoConst {i : Nat} {t : Expr} (hit : Γ.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (cl : t.lbr = 0) :
    Checked.Check Γ.1 Γ.2 (.const i []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,cl⟩)

private theorem paramCheck : Checked.Check Γ.1 Γ.2 a type₀ :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem paired (build : Checked.Check Γ.1 Γ.2 mk ctorTy) :
    Checked.Check Γ.1 Γ.2 value atA := by
  have p := appCheck (Γ := Γ) (B := .pi (.bvar 0) (.pi (.bvar 1) (.app former (.bvar 2))))
    build paramCheck rfl (by decide) ⟨rfl,rfl⟩
  have q := appCheck (Γ := Γ) (A := a) (B := .pi a atA) p
    (x := x) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := a) (B := atA) q
    (x := y) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩

private theorem motiveAt {t : Expr} (check : Checked.Check Γ.1 Γ.2 t atA) (cl : t.lbr = 0) :
    Checked.Check Γ.1 Γ.2 (.app mot t) (.sort u) :=
  appCheck (Γ := Γ) (A := atA) (B := .sort u) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) check
    cl (by decide) ⟨by simp [Expr.lbr,mot,cl],rfl⟩

-- Use the same variable depths as the displayed minor and recursor.
private theorem piAt {d : Nat} {A B : Expr} {i j k : Level}
    (dom : Checked.Check Γ.1 Γ.2 A (.sort i)) (cod : Checked.Check Γ.1 Γ.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi A (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d A] 0 (bind d 0 B) = B)
    (cl : (Expr.pi A (bind d 0 B)).lbr = 0) :
    Checked.Check Γ.1 Γ.2 (.pi A (bind d 0 B)) (.sort k) :=
  baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh (by have h := plugCorrect [.fvar d A] rfl (bind d 0 B) 0 bound; rwa [restore] at h)
    dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

private theorem recursorFormed
    (form : Checked.Check Γ.1 Γ.2 former formerTy) (build : Checked.Check Γ.1 Γ.2 mk ctorTy) :
    ∃ l, Checked.Check Γ.1 Γ.2 recTy (.sort l) := by
  have applied : Checked.Check Γ.1 Γ.2 atA type₀ :=
    appCheck (Γ := Γ) (A := type₀) (B := type₀) form paramCheck rfl (by decide) ⟨rfl,rfl⟩
  have mv := motiveAt (paired build) rfl
  have field₂ := piAt (Γ := Γ) (d := 4) paramCheck mv (.limax_one_l u rfl) (by decide) (by decide) rfl rfl
  have minorSort : Checked.Check Γ.1 Γ.2 minorTy (.sort u) :=
    piAt (Γ := Γ) (d := 3) paramCheck field₂ (.limax_one_l u rfl) (by decide) (by decide) rfl rfl
  have majorUse := motiveAt (Γ := Γ) (t := major) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
  have majorPi := piAt (Γ := Γ) (d := 3) applied majorUse (.limax_one_l u rfl) (by decide) (by decide) rfl rfl
  have minorPi := piAt (Γ := Γ) (d := 2) minorSort majorPi (.limax_same u) (by decide) (by decide) rfl rfl
  have motiveSort : Checked.Check Γ.1 Γ.2 motTy (.sort (.max one (.succ u))) :=
    piCheck (Γ := Γ) (A := atA) (B := .sort u) applied (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl
  let v := Level.imax (.max one (.succ u)) u
  have motivePi := piAt (Γ := Γ) (d := 1) motiveSort minorPi (k := v) (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  exact ⟨_, piAt (Γ := Γ) (d := 0) (A := type₀) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) motivePi
    (k := .imax (.succ one) v) (by
      exact .limax_plain _ _ rfl (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
        (Or.inl (.llt_zero _ _ 2 0 _ (.loffset_succ _ _ _ (.loffset_succ _ _ _
          (.loffset_base _ (fun _ h => nomatch h)))) (.loffset_base _ (fun _ h => nomatch h)) (fun h => nomatch h)))) (by decide) (by decide) rfl rfl⟩

private def fe : Entry := ⟨member.former,.former 0,0⟩
private def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
private def re : Entry := ⟨member.recursor,.recursor 0,1⟩

private theorem publishedType (Γ : Context) {es : List Entry} (e : Entry) (mem : e ∈ es) :
    (withTypes Γ block roles es).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e,mem,rfl,rfl,rfl⟩

private theorem recLevels : LInstS recTy [u] recTy := by
  repeat' first | exact .linsts_skip _ _ rfl rfl
                | exact .linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))
                | apply LInstS.linsts_pi <;> try rfl

private theorem ruleLevels : LInstS rhs [u] rhs := by
  repeat' first | exact .linsts_skip _ _ rfl rfl
                | exact .linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))
                | apply LInstS.linsts_pi <;> try rfl
                | apply LInstS.linsts_lam <;> try rfl

private theorem equation (Γ : Context) :
    let R := withTypes Γ block roles block.entries
    Checked.Infer R.1 R.2 (.app (apps (.const 6 [u]) pre) value) (.app mot value) ∧
    Checked.Infer R.1 R.2 (apps minor [x,y]) (.app mot value) := by
  let R := withTypes Γ block roles block.entries
  have head : Checked.Infer R.1 R.2 (.const 6 [u]) recTy :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType Γ re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have f := appInfer (Γ := R) (x := a) head rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := R) (x := mot) f rfl (by decide) ⟨rfl,rfl⟩
  have h := appInfer (Γ := R) (x := minor) g rfl (by decide) ⟨rfl,rfl⟩
  have ih : Checked.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have ix := appInfer (Γ := R) (x := x) ih rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨appInfer (Γ := R) (x := value) h rfl (by decide) ⟨rfl,rfl⟩,
    appInfer (Γ := R) (x := y) ix rfl (by decide) ⟨rfl,rfl⟩⟩

private theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [a,mot] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [a] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))

private theorem fieldOrder : LocalsAfter [x,y] (arrayFvb pre) :=
  .locals_after_snoc [x] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))

local macro "pairBinders" : tactic => `(tactic|
  simp [closable,agrees,close,bind,apps,value,pre,minor,minorTy,mot,motTy,major,x,y,a,
    mk,atA,former,type₀,Expr.fvb,Expr.lbr])

private theorem minorClosed : ClosePi Abs (.app mot value) [x,y] minorTy :=
  closePis [y,x] _ (by pairBinders)

private theorem recClosed : ClosePi Abs (.app mot major) (pre ++ [major]) recTy :=
  closePis [major,minor,mot,a] _ (by pairBinders)

private theorem ruleClosed : CloseLam Abs (apps minor [x,y]) (pre ++ [x,y]) rhs :=
  closeLams [y,x,minor,mot,a] _ (by pairBinders)

private theorem constructorAdmission (annotations : Nat → Option Nat) (Γ : Context) :
    PlainConstructor annotations (withTypes Γ block roles block.formers)
      (withTypes Γ block roles block.entries) block member ctor [a] pre mot minor blockSort false := by
  constructor
  · exact ⟨_,constructorFormed (monoConst (publishedType Γ fe (.head _)) rfl rfl rfl)⟩
  · let body := Expr.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)
    refine ⟨ctorTy,[x,y],[type₀],[a,a],2,minorTy,[one,one],.linst_skip _ _ rfl rfl,
      ctorOpen,rfl,rfl,fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
      rhs,body,apps minor [x,y],.app mot value,.app mot value,ruleLevels,?_,?_,
      (equation Γ).1,(equation Γ).2,.inl rfl⟩
    · intro t ht
      change t ∈ [type₀,a,a] at ht
      simp only [List.mem_cons,List.mem_nil_iff,or_false,or_self] at ht
      rcases ht with rfl | rfl <;> exact .occurs_leaf _ _ rfl
    · intro i t l ht hl
      cases i with
      | zero => obtain rfl := Option.some.inj ht; obtain rfl := Option.some.inj hl
                exact ⟨fieldFormed.1,.inr (fieldFormed (Γ := Γ)).2⟩
      | succ i =>
        cases i with
        | zero => obtain rfl := Option.some.inj ht; obtain rfl := Option.some.inj hl
                  exact ⟨fieldFormed.1,.inr (fieldFormed (Γ := Γ)).2⟩
        | succ i => cases ht
    · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
    · exact plugCorrect _ rfl body 0 (by decide)

theorem admission (annotations : Nat → Option Nat) (base : Context) :
    FamilyStep roles annotations base block (published roles base block) := by
  let Γ := withColumns base block roles
  apply FamilyStep.plain member
  · refine ⟨rfl,rfl,rfl,⟨_,formerFormed⟩,
      .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl),?_⟩
    refine ⟨one,blockSort,[a],[type₀],[minor],1,3,formerTy,type₀,[false],rfl,ordered,
      .linst_skip _ _ rfl rfl,formerOpen,.inl rfl,.inr ⟨one,oneNorm,blockSortNorm⟩,rfl,rfl,rfl,rfl,?_,recClosed,?_⟩
    · intro i c z flag hc hz hf
      cases i with
      | zero =>
        obtain rfl := Option.some.inj hc
        obtain rfl := Option.some.inj hz
        obtain rfl := Option.some.inj hf
        exact constructorAdmission _ _
      | succ i => cases hc
    · exact recursorFormed (monoConst (publishedType Γ fe (.head _)) rfl rfl rfl)
        (monoConst (publishedType Γ ce (.tail _ (.head _))) rfl rfl rfl)
  · decide
  · decide
  · rfl
  · intro e he
    change e ∈ [fe,ce,re] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩
  · intro c hc
    change c ∈ [ctor] at hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨rfl,rfl,by decide⟩

-- Select the second data field. The checked projection cursor consumes the
-- type parameter and the first projection before reaching the result type.
theorem secondProjection (Γ : Context) :
    let G := published roles Γ block
    Checked.Check G.1 G.2 (.proj 4 1 value) a ∧ Checked.Red G.1 G.2 (.proj 4 1 value) y := by
  intro G
  let facts := CoreSoundness.Recursive.Full G.1 G.2
  have declareF : G.1.constType 4 0 formerTy 0 := publishedType Γ fe (.head _)
  have declareC : G.1.constType 5 0 ctorTy 0 := publishedType Γ ce (.tail _ (.head _))
  have parent : G.2.ctorOf 5 4 0 := Or.inr ⟨member,.head _,ctor,rfl,rfl,rfl⟩
  have ctorData : G.2.ctorData 5 1 2 0 := Or.inr ⟨member,.head _,ctor,.head _,rfl,rfl,rfl⟩
  have indData : G.2.indData 4 1 0 1 0 := Or.inr ⟨member,.head _,rfl,rfl,rfl,rfl,rfl⟩
  have arity : G.2.universeCount 4 = 0 := rfl
  have spineF : Spine atA former [a] :=
    .spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))
  have spineC : Spine value mk [a,x,y] :=
    .spine_app _ _ _ [a,x] (.spine_app _ _ _ [a] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))))
  constructor
  · apply Core.Recursive.Derivation.step facts (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩)) (fun _ h => h)
    refine ⟨atA,atA,ctorTy,ctorTy,5,2,0,0,[],[a],[],[.proj 4 0 value],arity.symm,by decide,
      parent,spineF,rfl,.linsts_skip _ _ rfl rfl,paired (monoConst declareC rfl rfl rfl),.inl rfl,
      indData,ctorData,declareC,?_,rfl,formerTy,0,1,one,declareF,.inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_nil _),rfl⟩⟩
    apply ProjectionRows.Result.proj_result_data a atA
    · refine ⟨type₀,one,?_,.inl rfl,rfl⟩
      exact appInfer (Γ := G) (A := type₀) (B := type₀) (baseFull (.infer_const _ _ 0 _ _ _ rfl declareF
        (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
    · apply ProjectionRows.Cursor.proj_cursor_field [a] a (.pi a atA) _ _ (by decide) (by intro h; contradiction)
        (.inst_skip _ _ _ rfl (by decide))
      exact .proj_cursor_param [] a type₀ _ _ .proj_cursor_nil (by decide) (plugCorrect [a] rfl _ 0 (by decide))
  · apply Core.Recursive.Derivation.step facts (.core (.reduce (kind := .field) ?_)) (fun _ h => h)
    apply ProjectionRows.ReductionWith.red_proj _ _ _ _ _ (.inl rfl) _ ⟨rfl,rfl⟩
    exact ⟨5,1,2,0,0,[],[a,x,y],ctorData,by decide,parent,spineC,atIndex rfl,rfl,⟨0,indData⟩,rfl,arity.symm⟩

end VLean.Core.Families.Example.Pair
