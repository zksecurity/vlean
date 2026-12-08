/- The exported Decidable family at slots 162 to 164 and its projection Decidable.decide at 165.
The family has one Prop parameter and two fields, a Bool and a proof of `Bool.Reflects b p`,
so the certificate reads the Bool constants at 15 to 18 and the type of `Bool.Reflects` at 159
from the history. -/
import Proof.TermAdmission.NatLeFamily

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.DecidableClass
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plugCorrect appCheck appInfer piCheck bind close closable closePis closeLams)
open Core.Families.Example.Natural (N L)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked sortChecked)

def key : ConLeche.Name := .str .anonymous "Decidable"

private abbrev u : Level := .param 0
private abbrev one : Level := .succ .zero
private def Pr : Expr := .sort .zero
private def Bl : Expr := .const 15 []
private def D : Expr := .const 162 []
private def Cm : Expr := .const 163 []
private def Refl (b p : Expr) : Expr := .app (.app (.const 159 []) b) p
private def reflType : Expr := .pi Bl (.pi Pr Pr)
private def p0 : Expr := .fvar 0 Pr
private def atP : Expr := .app D p0
private def bb : Expr := .fvar 3 Bl
private def hh : Expr := .fvar 4 (Refl bb p0)
private def value : Expr := apps Cm [p0,bb,hh]
private def motTy : Expr := .pi atP (.sort u)
private def mot : Expr := .fvar 1 motTy
private def minorTy := close true [hh,bb] (.app mot value)
private def minor : Expr := .fvar 2 minorTy
private def major : Expr := .fvar 3 atP
private def pre : List Expr := [p0,mot,minor]

def formerType : Expr := .pi Pr (.sort one)
def ctorType : Expr := .pi Pr (.pi Bl (.pi (Refl (.bvar 0) (.bvar 1)) (.app D (.bvar 2))))
def recType : Expr := close true [major,minor,mot,p0] (.app mot major)
def rhs : Expr := close false [hh,bb,minor,mot,p0] (apps minor [bb,hh])
def ctor : Constructor := ⟨⟨163,key.str "intro",ctorType⟩,2,rhs⟩
def member : Member := ⟨⟨162,key,formerType⟩,0,[ctor],⟨164,key.str "rec",recType⟩,false⟩
def block : Block := ⟨0,1,[member],false,true⟩

private def fe : Entry := ⟨member.former,.former 0,0⟩
private def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
private def re : Entry := ⟨member.recursor,.recursor 0,1⟩

/-- What the family reads from the history: the Bool former and `Bool.Reflects`. -/
structure Needs (G : Context) : Prop where
  bool : G.1.constType 15 0 (.sort one) 0
  refl : G.1.constType 159 0 reflType 0

variable {G : Context}

private theorem typeBl (n : Needs G) : Core.Check G.1 G.2 Bl (.sort one) := constAt n.bool rfl rfl rfl
private theorem typePr : Core.Check G.1 G.2 Pr (.sort one) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem localP : Core.Check G.1 G.2 p0 Pr := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem typeRefl (n : Needs G) {b p : Expr} (cb : Core.Check G.1 G.2 b Bl) (cp : Core.Check G.1 G.2 p Pr)
    (lb : b.lbr = 0) (lp : p.lbr = 0) : Core.Check G.1 G.2 (Refl b p) Pr := by
  have h1 := appCheck (Γ := G) (A := Bl) (B := .pi Pr Pr) (constAt n.refl rfl rfl rfl) cb lb (by decide)
    ⟨by simp [Expr.lbr,lb],rfl⟩
  exact appCheck (Γ := G) (A := Pr) (B := Pr) h1 cp lp (by decide) ⟨by simp [Expr.lbr,lb,lp],rfl⟩


private theorem typeD (hit : G.1.constType 162 0 formerType 0) : Core.Check G.1 G.2 D formerType :=
  constAt hit rfl rfl rfl

private theorem typeAtP (hit : G.1.constType 162 0 formerType 0) : Core.Check G.1 G.2 atP (.sort one) :=
  appCheck (Γ := G) (A := Pr) (B := .sort one) (typeD hit) localP rfl (by decide) ⟨rfl,rfl⟩

private theorem formedFormer : ∃ w, HasSort G formerType w :=
  ⟨_,_,piCheck (Γ := G) (A := Pr) (B := .sort one) typePr (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (by familyImaxFact) rfl,.inl rfl⟩

private theorem typeValue (n : Needs G) (hc : G.1.constType 163 0 ctorType 0) :
    Core.Check G.1 G.2 value atP := by
  have h0 := constAt (G := G) hc rfl rfl rfl
  have h1 := appCheck (Γ := G) (A := Pr) (B := .pi Bl (.pi (Refl (.bvar 0) (.bvar 1)) (.app D (.bvar 2)))) h0 localP rfl
    (by simp [Expr.lbr,Bl,Refl,D]) ⟨rfl,rfl⟩
  have h2 := appCheck (Γ := G) (A := Bl) (B := .pi (Refl (.bvar 0) p0) (.app D p0)) h1
    (fvarChecked 3 Bl rfl) rfl (by simp [Expr.lbr,Bl,Refl,D,p0]) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := Refl bb p0) (B := atP) h2 (fvarChecked 4 (Refl bb p0) rfl) rfl
    (by simp [Expr.lbr,Bl,Refl,D,p0,atP,bb]) ⟨rfl,rfl⟩

private theorem formedCtor (n : Needs G) (hit : G.1.constType 162 0 formerType 0) :
    ∃ w, HasSort G ctorType w := by
  have cb : Core.Check G.1 G.2 (Expr.fvar 1 Bl) Bl := fvarChecked 1 Bl rfl
  have cp : Core.Check G.1 G.2 (Expr.fvar 0 Pr) Pr := fvarChecked 0 Pr rfl
  have r := typeRefl n cb cp rfl rfl
  have c3 := piAt (Γ := G) (d := 2) (A := Refl (.fvar 1 Bl) (.fvar 0 Pr)) (B := .app D (.fvar 0 Pr)) r
    (appCheck (Γ := G) (A := Pr) (B := .sort one) (typeD hit) cp rfl (by decide) ⟨rfl,rfl⟩)
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have c2 := piAt (Γ := G) (d := 1) (A := Bl) (typeBl n) c3 (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := Pr) typePr c2 (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩


private theorem recTy_eq : recType = close true [major,minor,mot,p0] (.app mot major) := rfl
private theorem rhs_eq : rhs = close false [hh,bb,minor,mot,p0] (apps minor [bb,hh]) := rfl

variable (roles : Roles) (ann : Nat → Option Nat)

private theorem recursorFormed (n : Needs G) :
    let R := withTypes G block roles block.entries
    ∃ w, Core.Check R.1 R.2 recType (.sort w) := by
  let R := withTypes G block roles block.entries
  have nR : Needs R := ⟨.inl n.bool,.inl n.refl⟩
  have f : R.1.constType 162 0 formerType 0 := publishedType roles G block.entries fe (.head _)
  have c : R.1.constType 163 0 ctorType 0 := publishedType roles G block.entries ce (.tail _ (.head _))
  have an := typeAtP f
  have mc : Core.Check R.1 R.2 mot motTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mj : Core.Check R.1 R.2 (.app mot major) (.sort u) :=
    appCheck (Γ := R) (A := atP) (B := .sort u) mc (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have mv : Core.Check R.1 R.2 (.app mot value) (.sort u) :=
    appCheck (Γ := R) (A := atP) (B := .sort u) mc (typeValue nR c) rfl (by decide) ⟨rfl,rfl⟩
  have mt : Core.Check R.1 R.2 motTy (.sort _) :=
    piCheck (Γ := R) (A := atP) (B := .sort u) an (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  have tail := piAt (Γ := R) (d := 3) an mj (by familyImaxFact) (by decide) (by decide) rfl rfl
  have fh := piAt (Γ := R) (d := 4) (typeRefl nR (fvarChecked 3 Bl rfl) localP rfl rfl) mv (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  have fb := piAt (Γ := R) (d := 3) (typeBl nR) fh (by familyImaxFact) (by decide) (by decide) rfl rfl
  have mi := piAt (Γ := R) (d := 2) fb tail (by familyImaxFact) (by decide) (by decide) rfl rfl
  have m := piAt (Γ := R) (d := 1) mt mi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have top := piAt (Γ := R) (d := 0) (A := Pr) typePr m (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,top⟩

local macro "decLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

private theorem recLevels : LInstS recType [u] recType := by
  unfold recType close; decLevels
private theorem rhsLevels : LInstS rhs [u] rhs := by
  unfold rhs close; decLevels

private theorem equation (G : Context) :
    let R := withTypes G block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 164 [u]) pre) value) (.app mot value) ∧
    Core.Infer R.1 R.2 (apps minor [bb,hh]) (.app mot value) := by
  let R := withTypes G block roles block.entries
  have head : Core.Infer R.1 R.2 (.const 164 [u]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G block.entries re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have a := appInfer (Γ := R) (x := p0) head rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := mot) a rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have j1 := appInfer (Γ := R) (x := bb) im rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨appInfer (Γ := R) (x := value) i rfl (by decide) ⟨rfl,rfl⟩,
    appInfer (Γ := R) (x := hh) j1 rfl (by decide) ⟨rfl,rfl⟩⟩


private theorem instFP : LInst formerType [] formerType := .linst_skip _ _ rfl rfl
private theorem instCP : LInst ctorType [] ctorType := .linst_skip _ _ rfl rfl

private theorem formerOpen :
    Opens ann G false 0 formerType [p0] [Pr] (.sort one) :=
  .pi (A := Pr) (X := Pr) (B := .sort one) (.inl rfl)
    (fun _ => NatAddWitness.PProdBlock.sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

private theorem reflScoped : Core.TermScoped (fun _ => True) (.fvar 4 (Refl bb p0)) := by
  simp [Core.TermScoped,Refl,bb,p0,Bl,Pr,Expr.lbr,Expr.fvb]

private theorem ctorOpen (h15 : ann 15 = none) (h159 : ann 159 = none) :
    Opens ann G true 1 ctorType [p0,bb,hh] [Pr,Bl,Refl bb p0] atP := by
  refine .pi (A := Pr) (X := Pr) (B := .pi Bl (.pi (Refl (.bvar 0) (.bvar 1)) (.app D (.bvar 2))))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [p0] rfl _ 0 (by decide)) ?_
  refine .pi (A := Bl) (X := Bl) (B := .pi (Refl (.bvar 0) p0) (.app D p0)) (.inl rfl)
    (fun _ => .keep (.spine_head _ (fun _ _ eq => nomatch eq)) (fun c us eq => by cases eq; simp [h15]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (plugCorrect [bb] rfl _ 0 (by decide)) ?_
  exact .pi (A := Refl bb p0) (X := Refl bb p0) (B := atP) (.inl rfl)
    (fun _ => .keep (IotaWitness.spine 159 [] [bb,p0]) (fun c us eq => by cases eq; simp [h159]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ reflScoped rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

private theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [p0,mot] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [p0] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))

private theorem fieldOrder : LocalsAfter [bb,hh] (arrayFvb pre) :=
  .locals_after_snoc [bb] _ _ _ (by decide) (by decide)
    (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))

local macro "decBinders" : tactic => `(tactic|
  simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,value,pre,minor,minorTy,mot,motTy,
    major,bb,hh,p0,atP,Refl,Bl,D,Cm,Pr,Expr.fvb,Expr.lbr])

private theorem minorClosed : ClosePi Abs (.app mot value) [bb,hh] minorTy :=
  closePis [hh,bb] _ (by decBinders)

private theorem recClosed : ClosePi Abs (.app mot major) (pre ++ [major]) recType := by
  rw [recTy_eq]
  exact closePis [major,minor,mot,p0] _ (by decBinders)

private theorem ruleClosed : CloseLam Abs (apps minor [bb,hh]) (pre ++ [bb,hh]) rhs := by
  rw [rhs_eq]
  exact closeLams [hh,bb,minor,mot,p0] _ (by decBinders)


private theorem leqOne : Leq one one := by
  exact .geq_eq _ _ _ NatAddWitness.PProdBlock.normOne NatAddWitness.PProdBlock.normOne

private theorem leqZero : Leq .zero one :=
  .geq_zero _ _ (.lnorm_atom _ _ 0 (.loffset_base _ NatAddWitness.PProdBlock.baseZero) (.inl rfl))

private theorem constructorAdmission (n : Needs G) (h15 : ann 15 = none) (h159 : ann 159 = none) :
    PlainConstructor ann (withTypes G block roles block.formers) (withTypes G block roles block.entries)
      block member ctor [p0] pre mot minor one false := by
  let T := withTypes G block roles block.formers
  have nT : Needs T := ⟨.inl n.bool,.inl n.refl⟩
  have declared : T.1.constType 162 0 formerType 0 := publishedType roles G block.formers fe (.head _)
  refine ⟨formedCtor nT declared,?_⟩
  refine ⟨ctorType,[bb,hh],[Pr],[Bl,Refl bb p0],2,minorTy,[one,.zero],instCP,ctorOpen ann h15 h159,rfl,rfl,
    fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.app (.bvar 2) (.bvar 1)) (.bvar 0),apps minor [bb,hh],.app mot value,.app mot value,
    rhsLevels,?_,?_,(equation roles G).1,(equation roles G).2,.inl rfl⟩
  · intro t h
    change t ∈ [Pr,Bl,Refl bb p0] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact .occurs_leaf _ _ rfl
    · exact .occurs_const 15 [] _ false (.ind_member_snoc 15 162 [] [] false (.ind_member_nil _))
    · exact .occurs_app _ _ _ false false
        (.occurs_app _ _ _ false false
          (.occurs_const 159 [] _ false (.ind_member_snoc 159 162 [] [] false (.ind_member_nil _)))
          (.occurs_leaf _ _ rfl))
        (.occurs_leaf _ _ rfl)
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typeBl nT,.inl rfl⟩,.inr leqOne⟩
    | 1, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typeRefl nT (fvarChecked 3 Bl rfl) localP rfl rfl,.inl rfl⟩,.inr leqZero⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) 0 (by decide)

private theorem plainMember (n : Needs G) (h15 : ann 15 = none) (h159 : ann 159 = none) :
    PlainMember roles ann (withColumns G block roles) block member := by
  have nC : Needs (withColumns G block roles) := ⟨n.bool,n.refl⟩
  refine ⟨rfl,rfl,rfl,formedFormer,?_,?_⟩
  · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)
  refine ⟨one,one,[p0],[Pr],[minor],1,3,formerType,.sort one,[false],rfl,
    ordered,instFP,formerOpen ann,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,recClosed,recursorFormed roles nC⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann nC h15 h159
  | succ i => cases hc

theorem familyStep (n : Needs G) (h15 : ann 15 = none) (h159 : ann 159 = none) :
    FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann n h15 h159) (by decide) (by decide) rfl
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


/-! The projection `Decidable.decide` at slot 165. -/

structure Slots (G : Context) : Prop where
  data : G.2.indData 162 1 0 1 0
  parent : G.2.ctorOf 163 162 0
  fields : G.2.ctorData 163 1 2 0
  universes : G.2.universeCount 162 = 0
  former : G.1.constType 162 0 formerType 0
  ctor : G.1.constType 163 0 ctorType 0

theorem publishedSlots (G : Context) : Slots (published roles G block) :=
  ⟨.inr ⟨member,.head _,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨member,.head _,ctor,rfl,rfl,rfl⟩,.inr ⟨member,.head _,ctor,.head _,rfl,rfl,rfl⟩,rfl,
    publishedType roles G block.entries fe (.head _),publishedType roles G block.entries ce (.tail _ (.head _))⟩

theorem Slots.point {G : Context} (s : Slots G) {p : Point} (off : p.index ≠ 162) :
    Slots (publishPoint G p) := by
  refine ⟨s.data,s.parent,s.fields,?_,.inl s.former,.inl s.ctor⟩
  change (if 162 = p.index then p.universes else G.2.universeCount 162) = 0
  rw [ite_eq_right (Ne.symm off),s.universes]

def projType : Expr := .pi Pr (.pi (.app D (.bvar 0)) Bl)
def projValue : Expr := .lam Pr (.lam (.app D (.bvar 0)) (.proj 162 0 (.bvar 0)))
def projName : ConLeche.Name := key.str "decide"
def projPoint : Point := ⟨165,projName,0,projType,.definition projValue⟩

private theorem typeProjection (s : Slots G) :
    Core.Check G.1 G.2 (.proj 162 0 (.fvar 1 atP)) Bl := by
  have f : Core.Infer G.1 G.2 D formerType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.former (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := p0) (A := Pr) (B := .sort one) f rfl (by decide) ⟨rfl,rfl⟩
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨atP,atP,ctorType,ctorType,163,2,0,0,[],[p0],[],[],s.universes.symm,by decide,
    s.parent,IotaWitness.spine 162 [] [p0],rfl,.linsts_skip _ _ rfl rfl,
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,s.data,s.fields,s.ctor,?_,
    rfl,formerType,0,1,one,s.former,.inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_nil _),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data Bl (.pi (Refl (.bvar 0) p0) atP)
  · exact ⟨_,one,a,.inl rfl,rfl⟩
  · exact .proj_cursor_param [] p0 Pr _ _ .proj_cursor_nil (by decide)
      (plugCorrect [p0] rfl _ 0 (by decide))

local macro "decLamScope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,N,p0,atP,D,Pr,Bl,apps,Expr.lbr])

private theorem projFormed (n : Needs G) (s : Slots G) : ∃ w, HasSort G projType w := by
  have self := piAt (Γ := G) (d := 1) (A := atP) (B := Bl) (typeAtP s.former) (typeBl n)
    (by familyImaxFact) (by simp [Expr.fvb,Example.bind,p0,Pr,atP,D,Bl]) (by simp [Expr.lbr,Example.bind,p0,Pr,atP,D,Bl])
    (by simp [Example.plug,Example.bind,p0,Pr,atP,D,Bl]) (by simp [Expr.lbr,Example.bind,p0,Pr,atP,D,Bl])
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := Pr) typePr self (by familyImaxFact)
    (by simp [Expr.fvb,Example.bind,p0,Pr,atP,D,Bl]) (by simp [Expr.lbr,Example.bind,p0,Pr,atP,D,Bl])
    (by simp [Example.plug,Example.bind,p0,Pr,atP,D,Bl]) (by simp [Expr.lbr,Example.bind,p0,Pr,atP,D,Bl]),.inl rfl⟩

private theorem projChecked (n : Needs G) (s : Slots G) : Core.Check G.1 G.2 projValue projType := by
  open EqualityElimination in
  have body := lamCheck (Γ := G) (D := atP) (d := 1) (b := .proj 162 0 (.bvar 0)) (T := Bl)
    (typeAtP s.former) (typeProjection s) (by decide) ⟨rfl,rfl⟩ (by decLamScope) (by decide)
  exact EqualityElimination.lamCheck (Γ := G) (D := Pr) (d := 0)
    (b := .lam (.app D (.bvar 0)) (.proj 162 0 (.bvar 0))) (T := .pi atP Bl)
    typePr body (by decide) ⟨rfl,rfl⟩ (by decLamScope) (by decide)

theorem projStep {G : Context} {auth : Point → Prop} (n : Needs G) (s : Slots G) (fresh : Fresh G 165)
    (matched : auth projPoint) : PointStep auth G projPoint (publishPoint G projPoint) := by
  obtain ⟨w,formed⟩ := projFormed n s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,projType,projChecked n s,.inl rfl⟩


/-! Admission steps over any admitted prefix. -/

theorem entries : block.entries = [⟨member.former,.former 0,0⟩,⟨ctor.toConstant,.ctor 0 0,0⟩,⟨member.recursor,.recursor 0,1⟩] := rfl

theorem Needs.published {G : Context} (n : Needs G) (roles : Roles) : Needs (published roles G block) :=
  ⟨.inl n.bool,.inl n.refl⟩

theorem Needs.point {G : Context} (n : Needs G) {p : Point} (off15 : p.index ≠ 15) :
    Needs (publishPoint G p) := ⟨.inl n.bool,.inl n.refl⟩

/-- The family is admitted after any prefix whose history carries the Bool and `Bool.Reflects`
slots and in which the block's names and indices are new and authenticated. -/
theorem reached {prior : List Declaration} {G : Context} (prev : Admits prior G) (n : Needs G)
    (h15 : Reserved.annotations (canonical prior) 15 = none) (h159 : Reserved.annotations (canonical prior) 159 = none)
    (fresh : ∀ e ∈ block.entries, Fresh G e.constant.index) (new : NewNames prior (.family block))
    (auth : Reserved.blockMatches (canonical prior) block = true) :
    Admits (.family block :: prior) (published (Reserved.roles (canonical prior)) G block) :=
  .family prev fresh new (fun _ _ _ => auth) (familyStep _ _ n h15 h159)

end VLean.TermAdmission.DecidableClass
