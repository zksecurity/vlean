/- The exported `Fin` family at slots 289 (former), 290 (`Fin.mk`) and 291 (`Fin.rec`) and the projection `Fin.val` at
292. `Fin n` is data in `Type` with a data field and a dependent proof field `val < n`. The family step reads
the Nat slot and `LT.lt` with its `Nat` instance at slots 79 and 80. -/
import Proof.TermAdmission.StringCharWitnessFamilies
import Proof.TermAdmission.NatDecWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessFin
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked)
open CoreSoundness.IotaWitness (spine)
open NatDec (ltApp)

def name : ConLeche.Name := .str .anonymous "Fin"
private abbrev one : Level := .succ .zero
private abbrev u : Level := .param 0
private abbrev pr : Expr := .sort .zero
def F : Expr := .const 289 []
def C : Expr := .const 290 []

def n0 : Expr := .fvar 0 N
def atN : Expr := .app F n0
def formerType : Expr := .pi N (.sort one)
def ctorType : Expr := .pi N (.pi N (.pi (ltApp (.bvar 0) (.bvar 1)) (.app F (.bvar 2))))

def a : Expr := .fvar 3 N
def h : Expr := .fvar 4 (ltApp a n0)
def val : Expr := apps C [n0,a,h]
def motiveTy : Expr := .pi atN (.sort u)
def motive : Expr := .fvar 1 motiveTy
def minorTy : Expr := close true [h,a] (.app motive val)
def minor : Expr := .fvar 2 minorTy
def major : Expr := .fvar 3 atN
def pre : List Expr := [n0,motive,minor]

def recType : Expr := close true [major,minor,motive,n0] (.app motive major)
def rhs : Expr := close false [h,a,minor,motive,n0] (apps minor [a,h])
def ctor : Constructor := ⟨⟨290,name.str "mk",ctorType⟩,2,rhs⟩
def member : Member := ⟨⟨289,name,formerType⟩,0,[ctor],⟨291,name.str "rec",recType⟩,false⟩
def block : Block := ⟨0,1,[member],false,true⟩

def fe : Entry := ⟨member.former,.former 0,0⟩
def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
def re : Entry := ⟨member.recursor,.recursor 0,1⟩

/-- What the family reads: Nat and the order on it. -/
structure Needs (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort one) 0
  ltFormer : G.1.constType 79 1 NatWitnessLT.projType 0
  ltInst : G.1.constType 80 0 NatWitnessLT.instType 0

private def projAtZeroT : Expr :=
  .pi (.sort Natural.L) (.pi (.app (.const 76 [.zero]) (.bvar 0)) (.pi (.bvar 1) (.pi (.bvar 2) pr)))

private theorem projLevelsT : LInstS NatWitnessLT.projType [.zero] projAtZeroT := by
  unfold NatWitnessLT.projType projAtZeroT pr
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param

variable {G : Context}

theorem typeNat (s : Needs G) : Core.Check G.1 G.2 N (.sort one) := constAt s.nat rfl rfl rfl

theorem typeLt (s : Needs G) {x y : Expr} (cx : Core.Check G.1 G.2 x N) (cy : Core.Check G.1 G.2 y N)
    (lx : x.lbr = 0) (ly : y.lbr = 0) : Core.Check G.1 G.2 (ltApp x y) pr := by
  have hc : Core.Check G.1 G.2 (.const 79 [.zero]) projAtZeroT :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.ltFormer projLevelsT ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := .sort Natural.L)
    (B := .pi (.app (.const 76 [.zero]) (.bvar 0)) (.pi (.bvar 1) (.pi (.bvar 2) pr))) hc (typeNat s) rfl
    (by decide) ⟨rfl,rfl⟩
  have h2 := appCheck (Γ := G) (A := .app (.const 76 [.zero]) N) (B := .pi N (.pi N pr)) h1
    (constAt s.ltInst rfl rfl rfl) rfl (by decide) ⟨rfl,rfl⟩
  have h3 := appCheck (Γ := G) (A := N) (B := .pi N pr) h2 cx lx (by decide)
    ⟨by simp [Expr.lbr,lx,N],rfl⟩
  exact appCheck (Γ := G) (A := N) (B := pr) h3 cy ly (by decide)
    ⟨by simp [Expr.lbr,lx,ly,N],rfl⟩

theorem typeN0 : Core.Check G.1 G.2 n0 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem typeA : Core.Check G.1 G.2 a N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem typePred (s : Needs G) : Core.Check G.1 G.2 (ltApp a n0) pr := typeLt s typeA typeN0 rfl rfl

theorem formedFormer (s : Needs G) : HasSort G formerType (.succ one) :=
  ⟨_,piCheck (Γ := G) (A := N) (B := .sort one) (typeNat s) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (w := .succ one)
      (.limax_pos _ _ _ rfl (.lmax_explicit _ _ 1 2
        (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h)))
        (.loffset_succ _ _ _ (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h)))))) rfl,.inl rfl⟩

theorem formedCtor (s : Needs G) (t : G.1.constType 289 0 formerType 0) : ∃ k, HasSort G ctorType k := by
  have fN : Core.Check G.1 G.2 atN (.sort one) :=
    appCheck (Γ := G) (A := N) (B := .sort one) (constAt t rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩
  have ty := typeLt s (typeA (G := G)) (typeN0 (G := G)) rfl rfl
  have th := piAt (Γ := G) (d := 4) (A := ltApp a n0) (B := atN) ty fN (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have ta := piAt (Γ := G) (d := 3) (A := N) (typeNat s) th (.limax_same _) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := N) (typeNat s) ta (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩


theorem typedValue (ct : G.1.constType 290 0 ctorType 0) : Core.Check G.1 G.2 val atN := by
  have f1 := appCheck (Γ := G) (A := N) (B := .pi N (.pi (ltApp (.bvar 0) (.bvar 1)) (.app F (.bvar 2))))
    (constAt ct rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩
  have f2 := appCheck (Γ := G) (A := N) (B := .pi (ltApp (.bvar 0) n0) atN) f1 typeA rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := ltApp a n0) (B := atN) f2 (fvarChecked 4 (ltApp a n0) rfl) rfl (by decide) ⟨rfl,rfl⟩

variable (roles : Roles) (ann : Nat → Option Nat)

theorem formerOpen (h0 : ann 0 = none) : Opens ann G false 0 formerType [n0] [N] (.sort one) :=
  .pi (A := N) (X := N) (B := .sort one) (.inl rfl)
    (fun _ => .keep (spine _ [] []) (fun c us eq => by cases eq; simp [h0]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)


theorem recFormed (s : Needs G) :
    let R := withTypes G block roles block.entries
    ∃ k, Core.Check R.1 R.2 recType (.sort k) := by
  let R := withTypes G block roles block.entries
  have ff : R.1.constType 289 0 formerType 0 := publishedType roles G _ fe (.head _)
  have fc : R.1.constType 290 0 ctorType 0 := publishedType roles G _ ce (.tail _ (.head _))
  have nR : Needs R := ⟨.inl s.nat,.inl s.ltFormer,.inl s.ltInst⟩
  have fN : Core.Check R.1 R.2 atN (.sort one) :=
    appCheck (Γ := R) (A := N) (B := .sort one) (constAt ff rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩
  have mo : Core.Check R.1 R.2 motive motiveTy := fvarChecked 1 motiveTy rfl
  have tyM := piCheck (Γ := R) (A := atN) (B := .sort u) fN (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (w := .max one (.succ u)) (by familyImaxFact) rfl
  have moVal := appCheck (Γ := R) (B := .sort u) mo (typedValue fc) rfl (by decide) ⟨rfl,rfl⟩
  have moMaj := appCheck (Γ := R) (B := .sort u) mo (fvarChecked 3 atN rfl) rfl (by decide) ⟨rfl,rfl⟩
  have l := piAt (Γ := R) (d := 4) (typePred nR) moVal (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have m := piAt (Γ := R) (d := 3) (typeNat nR) l (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have tail := piAt (Γ := R) (d := 3) fN moMaj (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have mi := piAt (Γ := R) (d := 2) m tail (.limax_same _) (by decide) (by decide) rfl rfl
  have mt := piAt (Γ := R) (d := 1) tyM mi (k := .imax (.max one (.succ u)) u) (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := R) (d := 0) (typeNat nR) mt (by familyImaxFact) (by decide) (by decide) rfl rfl⟩

local macro "familyLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param)

theorem recLevels : LInstS recType [u] recType := by familyLevels
theorem bodyLevels : LInstS rhs [u] rhs := by familyLevels

theorem equation (G : Context) :
    let R := withTypes G block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 291 [u]) pre) val) (.app motive val) ∧
    Core.Infer R.1 R.2 (apps minor [a,h]) (.app motive val) := by
  let R := withTypes G block roles block.entries
  have r : Core.Infer R.1 R.2 (.const 291 [u]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G _ re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have p := appInfer (Γ := R) (x := n0) r rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := motive) p rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have left := appInfer (Γ := R) (x := val) i rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a₁ := appInfer (Γ := R) (x := a) im rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨left,appInfer (Γ := R) (x := h) a₁ rfl (by decide) ⟨rfl,rfl⟩⟩


theorem ctorOpen (h0 : ann 0 = none) (h79 : ann 79 = none) :
    Opens ann G true 1 ctorType [n0,a,h] [N,N,ltApp a n0] atN := by
  refine .pi (A := N) (X := N) (B := .pi N (.pi (ltApp (.bvar 0) (.bvar 1)) (.app F (.bvar 2))))
    (.inl rfl) (fun _ => .keep (spine _ [] []) (fun c us eq => by cases eq; simp [h0]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (plugCorrect [n0] rfl _ 0 (by decide)) ?_
  refine .pi (A := N) (X := N) (B := .pi (ltApp (.bvar 0) n0) atN)
    (.inl rfl) (fun _ => .keep (spine _ [] []) (fun c us eq => by cases eq; simp [h0]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (plugCorrect [a] rfl _ 0 (by decide)) ?_
  exact .pi (A := ltApp a n0) (X := ltApp a n0) (B := atN) (.inl rfl)
    (fun _ => .keep (spine _ [.zero] [N,.const 80 [],a,n0]) (fun c us eq => by cases eq; simp [h79]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    (by simp [Core.TermScoped,ltApp,apps,a,n0,N,Expr.lbr,Expr.fvb]) rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [n0,motive] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [n0] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))

theorem fieldOrder : LocalsAfter [a,h] (arrayFvb pre) :=
  .locals_after_snoc [a] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))

local macro "closeFields" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,val,pre,minor,minorTy,motive,motiveTy,major,a,h,n0,atN,F,C,ltApp,N,
    Expr.fvb,Expr.lbr])

theorem minorClosed : ClosePi Abs (.app motive val) [a,h] minorTy :=
  closePis [h,a] _ (by closeFields)
theorem recClosed : ClosePi Abs (.app motive major) (pre ++ [major]) recType :=
  closePis [major,minor,motive,n0] _ (by closeFields)
theorem ruleClosed : CloseLam Abs (apps minor [a,h]) (pre ++ [a,h]) rhs :=
  closeLams [h,a,minor,motive,n0] _ (by closeFields)

theorem leqOne : Leq one one :=
  .geq_eq _ _ _ NatAddWitness.PProdBlock.normOne NatAddWitness.PProdBlock.normOne
theorem leqZero : Leq .zero one :=
  .geq_zero _ _ (.lnorm_atom _ _ 0 (.loffset_base _ NatAddWitness.PProdBlock.baseZero) (.inl rfl))


local macro "finOccurs" : tactic => `(tactic|
  repeat' first
  | exact .occurs_leaf _ _ rfl
  | exact .occurs_const _ [] _ false (.ind_member_snoc _ _ [] [] false (.ind_member_nil _))
  | exact .occurs_const _ [.zero] _ false (.ind_member_snoc _ _ [] [] false (.ind_member_nil _))
  | apply Occurs.occurs_app _ _ _ false false
  | apply Occurs.occurs_pi _ _ _ false false)

theorem constructorAdmission (s : Needs G) (h0 : ann 0 = none) (h79 : ann 79 = none) :
    PlainConstructor ann (withTypes G block roles block.formers)
      (withTypes G block roles block.entries) block member ctor
      [n0] pre motive minor one false := by
  let R := withTypes G block roles block.formers
  have nR : Needs R := ⟨.inl s.nat,.inl s.ltFormer,.inl s.ltInst⟩
  have decl : R.1.constType 289 0 formerType 0 := publishedType roles G _ fe (.head _)
  refine ⟨formedCtor nR decl,?_⟩
  refine ⟨ctorType,[a,h],[N],[N,ltApp a n0],2,minorTy,[one,.zero],.linst_skip _ _ rfl rfl,
    ctorOpen ann h0 h79,rfl,rfl,fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.app (.bvar 2) (.bvar 1)) (.bvar 0),apps minor [a,h],.app motive val,
    .app motive val,bodyLevels,?_,?_,(equation roles G).1,(equation roles G).2,.inl rfl⟩
  · intro t hT
    change t ∈ [N,N,ltApp a n0] at hT
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hT
    rcases hT with rfl | rfl | rfl
    · finOccurs
    · finOccurs
    · simp only [ltApp,apps,List.foldl]
      finOccurs
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typeNat nR,.inl rfl⟩,.inr leqOne⟩
    | 1, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typePred nR,.inl rfl⟩,.inr leqZero⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) 0 (by decide)

theorem plainMember (s : Needs G) (h0 : ann 0 = none) (h79 : ann 79 = none) :
    PlainMember roles ann (withColumns G block roles) block member := by
  have nC : Needs (withColumns G block roles) := ⟨s.nat,s.ltFormer,s.ltInst⟩
  refine ⟨rfl,rfl,rfl,⟨_,formedFormer nC⟩,?_,?_⟩
  · finOccurs
  refine ⟨one,one,[n0],[N],[minor],1,3,formerType,.sort one,[false],rfl,
    ordered,.linst_skip _ _ rfl rfl,formerOpen ann h0,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,
    recClosed,recFormed roles nC⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann nC h0 h79
  | succ i => cases hc

theorem familyStep (s : Needs G) (h0 : ann 0 = none) (h79 : ann 79 = none) :
    FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann s h0 h79) (by decide) (by decide) rfl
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


/-- The exported names of the three slots the block reads. -/
def names : Reserved.History := fun i =>
  if i = 0 then some (.str .anonymous "Nat")
  else if i = 79 then some ((ConLeche.Name.str .anonymous "LT").str "lt")
  else if i = 80 then some (.str .anonymous "instLTNat") else none

theorem blockIdentity : Reserved.blockMatches names block = true := by decide


/-! The projection `Fin.val` at slot 292. -/

structure Slots (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort one) 0
  data : G.2.indData 289 1 0 1 0
  parent : G.2.ctorOf 290 289 0
  fields : G.2.ctorData 290 1 2 0
  universes : G.2.universeCount 289 = 0
  former : G.1.constType 289 0 formerType 0
  ctor : G.1.constType 290 0 ctorType 0

theorem publishedSlots (G : Context) (hn : G.1.constType 0 0 (.sort one) 0) : Slots (published roles G block) :=
  ⟨.inl hn,.inr ⟨member,.head _,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨member,.head _,ctor,rfl,rfl,rfl⟩,.inr ⟨member,.head _,ctor,.head _,rfl,rfl,rfl⟩,rfl,
    publishedType roles G block.entries fe (.head _),publishedType roles G block.entries ce (.tail _ (.head _))⟩

theorem Slots.point (s : Slots G) {p : Point} (off : p.index ≠ 289) : Slots (publishPoint G p) := by
  refine ⟨.inl s.nat,s.data,s.parent,s.fields,?_,.inl s.former,.inl s.ctor⟩
  change (if 289 = p.index then p.universes else G.2.universeCount 289) = 0
  rw [ite_eq_right (Ne.symm off),s.universes]

def projType : Expr := .pi N (.pi (.app F (.bvar 0)) N)
def projValue : Expr := .lam N (.lam (.app F (.bvar 0)) (.proj 289 0 (.bvar 0)))
def projName : ConLeche.Name := name.str "val"
def projPoint : Point := ⟨292,projName,0,projType,.definition projValue⟩

theorem typeAtN (s : Slots G) : Core.Check G.1 G.2 atN (.sort one) :=
  appCheck (Γ := G) (A := N) (B := .sort one) (constAt s.former rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩

theorem typeProjection (s : Slots G) : Core.Check G.1 G.2 (.proj 289 0 (.fvar 1 atN)) N := by
  have f : Core.Infer G.1 G.2 F formerType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.former (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := n0) (A := N) (B := .sort one) f rfl (by decide) ⟨rfl,rfl⟩
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨atN,atN,ctorType,ctorType,290,2,0,0,[],[n0],[],[],s.universes.symm,by decide,
    s.parent,IotaWitness.spine 289 [] [n0],rfl,.linsts_skip _ _ rfl rfl,
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,s.data,s.fields,s.ctor,?_,
    rfl,formerType,0,1,one,s.former,.inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_nil _),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data N (.pi (ltApp (.bvar 0) n0) atN)
  · exact ⟨_,one,a,.inl rfl,rfl⟩
  · exact .proj_cursor_param [] n0 N (.pi N (.pi (ltApp (.bvar 0) (.bvar 1)) (.app F (.bvar 2))))
      (.pi N (.pi (ltApp (.bvar 0) n0) atN)) .proj_cursor_nil (show ([] : List Expr).length < 1 from Nat.one_pos)
      (plugCorrect [n0] rfl (.pi N (.pi (ltApp (.bvar 0) (.bvar 1)) (.app F (.bvar 2)))) 0 (by decide))

local macro "finLamScope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,N,n0,F,atN,apps,Expr.lbr])

theorem projFormed (s : Slots G) : ∃ w, HasSort G projType w := by
  have self := piAt (Γ := G) (d := 1) (A := atN) (B := N) (k := one) (typeAtN s) (constAt s.nat rfl rfl rfl)
    (.limax_same _) (by simp [Expr.fvb,Example.bind,n0,N,atN,F]) (by simp [Expr.lbr,Example.bind,n0,N,atN,F])
    (by simp [Example.plug,Example.bind,n0,N,atN,F]) (by simp [Expr.lbr,Example.bind,n0,N,atN,F])
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := N) (k := one) (constAt s.nat rfl rfl rfl)
    self (.limax_same _) (by simp [Expr.fvb,Example.bind,n0,N,atN,F]) (by simp [Expr.lbr,Example.bind,n0,N,atN,F])
    (by simp [Example.plug,Example.bind,n0,N,atN,F]) (by simp [Expr.lbr,Example.bind,n0,N,atN,F]),.inl rfl⟩


theorem projChecked (s : Slots G) : Core.Check G.1 G.2 projValue projType := by
  open EqualityElimination in
  have body := lamCheck (Γ := G) (D := atN) (d := 1) (b := .proj 289 0 (.bvar 0)) (T := N)
    (typeAtN s) (typeProjection s) (by decide) ⟨rfl,rfl⟩ (by finLamScope) (by decide)
  exact EqualityElimination.lamCheck (Γ := G) (D := N) (d := 0)
    (b := .lam (.app F (.bvar 0)) (.proj 289 0 (.bvar 0)))
    (T := .pi atN N)
    (constAt s.nat rfl rfl rfl) body
    (by decide) ⟨rfl,rfl⟩ (by finLamScope) (by decide)

theorem projStep {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 292)
    (matched : auth projPoint) : PointStep auth G projPoint (publishPoint G projPoint) := by
  obtain ⟨w,formed⟩ := projFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,projType,projChecked s,.inl rfl⟩

/-- The reserved identity of the block and of the projection, with the Nat slot named. -/
def reference : Reserved.History := fun i =>
  if i = 0 then some (.str .anonymous "Nat") else if i = 289 then some name
  else if i = 290 then some (name.str "mk") else none

theorem projMatched : Reserved.pointMatches reference projPoint = true := by decide

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [fe,ce,re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

end VLean.TermAdmission.NatWitnessFin
