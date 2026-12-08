/- The exported `BitVec` family at slots 280 (former), 293 (`BitVec.ofFin`) and 294 (`BitVec.rec`). `BitVec w` is data
in `Type` with one data field `Fin (2 ^ w)`. The field type is a call of `HPow.hPow` on `Nat`; its four constants
sit at slots `hPowSlot` to `instNatPowSlot`, and the typing of the call is a premise of the family step
(`Needs.pow`). Changing the four slot numbers retargets the whole file. -/
import Proof.TermAdmission.NatWitnessFin
import Proof.TermAdmission.NatWitnessOutParam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessBitVec
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt publishedType)
open NatLeFamily (constAt fvarChecked)
open CoreSoundness.IotaWitness (spine)

def name : ConLeche.Name := .str .anonymous "BitVec"
private abbrev one : Level := .succ .zero
private abbrev u : Level := .param 0

/-- The slots of `HPow.hPow`, `instHPow`, `instPowNat` and `instNatPowNat` read by the field type. -/
def hPowSlot : Nat := 281
def instHPowSlot : Nat := 282
def instPowSlot : Nat := 283
def instNatPowSlot : Nat := 284

/-- `2 ^ x` on `Nat`, exactly as exported. -/
def powTwo (x : Expr) : Expr :=
  apps (.const hPowSlot [.zero,.zero,.zero])
    [N,N,N,apps (.const instHPowSlot [.zero,.zero]) [N,N,apps (.const instPowSlot [.zero]) [N,.const instNatPowSlot []]],
     apps (.const 31 [.zero]) [N,.natLit 2,.app (.const 32 []) (.natLit 2)],x]

def Fn : Expr := .const 289 []
def F : Expr := .const 280 []
def C : Expr := .const 293 []

def n0 : Expr := .fvar 0 N
def atN : Expr := .app F n0
def finPow (x : Expr) : Expr := .app Fn (powTwo x)
def formerType : Expr := .pi N (.sort one)
def ctorType : Expr := .pi N (.pi (finPow (.bvar 0)) (.app F (.bvar 1)))

def x : Expr := .fvar 3 (finPow n0)
def val : Expr := apps C [n0,x]
def motiveTy : Expr := .pi atN (.sort u)
def motive : Expr := .fvar 1 motiveTy
def minorTy : Expr := close true [x] (.app motive val)
def minor : Expr := .fvar 2 minorTy
def major : Expr := .fvar 3 atN
def pre : List Expr := [n0,motive,minor]

def recType : Expr := close true [major,minor,motive,n0] (.app motive major)
def rhs : Expr := close false [x,minor,motive,n0] (apps minor [x])
def ctor : Constructor := ⟨⟨293,name.str "ofFin",ctorType⟩,1,rhs⟩
def member : Member := ⟨⟨280,name,formerType⟩,0,[ctor],⟨294,name.str "rec",recType⟩,false⟩
def block : Block := ⟨0,1,[member],false,true⟩

def fe : Entry := ⟨member.former,.former 0,0⟩
def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,0⟩
def re : Entry := ⟨member.recursor,.recursor 0,1⟩

/-- The slots of the classes `HPow`, `Pow` and `NatPow` that the four constants' types mention. -/
def hPowClass : Nat := 285
def powClass : Nat := 286
def natPowClass : Nat := 287

private abbrev p0 : Level := .param 0
private abbrev p1 : Level := .param 1
private abbrev p2 : Level := .param 2

def natPowNatType : Expr := .app (.const natPowClass [.zero]) N
def instPowType : Expr :=
  .pi (.sort (.succ p0)) (.pi (.app (.const natPowClass [p0]) (.bvar 0))
    (.app (.app (.const powClass [p0,.zero]) (.bvar 1)) N))
def instHPowType : Expr :=
  .pi (.sort (.succ p0)) (.pi (.sort (.succ p1)) (.pi (.app (.app (.const powClass [p0,p1]) (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.const hPowClass [p0,p1,p0]) (.bvar 2)) (.bvar 1)) (.bvar 2))))
def hPowType : Expr :=
  .pi (.sort (.succ p0)) (.pi (.sort (.succ p1)) (.pi (NatWitnessOutParam.outP p2)
    (.pi (.app (.app (.app (.const hPowClass [p0,p1,p2]) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.pi (.bvar 3) (.pi (.bvar 3) (.bvar 3))))))

/-- The typed slots from which the call `2 ^ n0` is checked in one context. -/
structure PowSlots (H : Context) : Prop where
  nat : H.1.constType 0 0 (.sort one) 0
  op : NatWitnessOutParam.Slots H
  two : Core.Check H.1 H.2 (apps (.const 31 [.zero]) [N,.natLit 2,.app (.const 32 []) (.natLit 2)]) N
  hPow : H.1.constType hPowSlot 3 hPowType 0
  instHPow : H.1.constType instHPowSlot 2 instHPowType 0
  instPow : H.1.constType instPowSlot 1 instPowType 0
  instNatPow : H.1.constType instNatPowSlot 0 natPowNatType 0

local macro "powLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | apply LInstLS.linstls_succ
  | exact .linstls_skip _ _ rfl
  | apply LInstLS.linstls_param)


theorem typeNatAt {H : Context} (t : H.1.constType 0 0 (.sort one) 0) : Core.Check H.1 H.2 N (.sort one) :=
  constAt t rfl rfl rfl

theorem typeN0 {H : Context} : Core.Check H.1 H.2 n0 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

/-- The typing of `2 ^ n0` at one stage of the block. -/
def PowTyped (H : Context) : Prop := Core.Check H.1 H.2 (powTwo n0) N

private def instPowAt : Expr :=
  .pi (.sort one) (.pi (.app (.const natPowClass [.zero]) (.bvar 0))
    (.app (.app (.const powClass [.zero,.zero]) (.bvar 1)) N))
private def instHPowAt : Expr :=
  .pi (.sort one) (.pi (.sort one) (.pi (.app (.app (.const powClass [.zero,.zero]) (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.const hPowClass [.zero,.zero,.zero]) (.bvar 2)) (.bvar 1)) (.bvar 2))))
private def hPowAt : Expr :=
  .pi (.sort one) (.pi (.sort one) (.pi (NatWitnessOutParam.outP .zero)
    (.pi (.app (.app (.app (.const hPowClass [.zero,.zero,.zero]) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.pi (.bvar 3) (.pi (.bvar 3) (.bvar 3))))))

private theorem instPowLevels : LInstS instPowType [.zero] instPowAt := by
  unfold instPowType instPowAt N; powLevels
private theorem instHPowLevels : LInstS instHPowType [.zero,.zero] instHPowAt := by
  unfold instHPowType instHPowAt; powLevels
private theorem hPowLevels : LInstS hPowType [.zero,.zero,.zero] hPowAt := by
  unfold hPowType hPowAt NatWitnessOutParam.outP; powLevels

theorem powTyped {H : Context} (s : PowSlots H) : PowTyped H := by
  have natC := typeNatAt s.nat
  have cNP : Core.Check H.1 H.2 (.const instNatPowSlot []) natPowNatType := constAt s.instNatPow rfl rfl rfl
  have cIP : Core.Check H.1 H.2 (.const instPowSlot [.zero]) instPowAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.instPow instPowLevels ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := H) (A := .sort one) cIP natC rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := H) (A := .app (.const natPowClass [.zero]) N) a1 cNP rfl (by decide) ⟨rfl,rfl⟩
  have cIH : Core.Check H.1 H.2 (.const instHPowSlot [.zero,.zero]) instHPowAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.instHPow instHPowLevels ⟨rfl,rfl⟩)
  have b1 := appCheck (Γ := H) (A := .sort one) cIH natC rfl (by decide) ⟨rfl,rfl⟩
  have b2 := appCheck (Γ := H) (A := .sort one) b1 natC rfl (by decide) ⟨rfl,rfl⟩
  have b3 := appCheck (Γ := H) (A := .app (.app (.const powClass [.zero,.zero]) N) N) b2 a2 rfl (by decide) ⟨rfl,rfl⟩
  have cHP : Core.Check H.1 H.2 (.const hPowSlot [.zero,.zero,.zero]) hPowAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.hPow hPowLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := H) (A := .sort one) cHP natC rfl (by decide) ⟨rfl,rfl⟩
  have c2 := appCheck (Γ := H) (A := .sort one) c1 natC rfl (by decide) ⟨rfl,rfl⟩
  have c3 := NatAddWitnessCases.MatchOne.appCheckC (Γ := H) (A := NatWitnessOutParam.outP .zero) (A' := .sort one) c2 natC
    (fun _ => NatWitnessOutParam.outConv s.op .zero) rfl (by decide) ⟨rfl,rfl⟩
  have c4 := appCheck (Γ := H) (A := .app (.app (.app (.const hPowClass [.zero,.zero,.zero]) N) N) N) c3 b3 rfl
    (by decide) ⟨rfl,rfl⟩
  have c5 := appCheck (Γ := H) (A := N) c4 s.two (by simp [Expr.lbr,apps,N]) (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := H) (A := N) c5 typeN0 rfl (by decide) ⟨rfl,rfl⟩

variable (roles : Roles) (ann : Nat → Option Nat)

/-- What the family reads: Nat, `Fin`, and the typing of `2 ^ n` once the block's own types are published over the
family's formation base. -/
structure Needs (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort one) 0
  fin : G.1.constType 289 0 NatWitnessFin.formerType 0
  pow : ∀ es, PowTyped (withTypes (withColumns G block roles) block roles es)

variable {G : Context}

theorem typeX {H : Context} (fin : H.1.constType 289 0 NatWitnessFin.formerType 0) (p : PowTyped H) :
    Core.Check H.1 H.2 (finPow n0) (.sort one) :=
  appCheck (Γ := H) (A := N) (B := .sort one) (constAt fin rfl rfl rfl) p
    (by simp [Expr.lbr,powTwo,apps,N,n0]) (by simp [Expr.lbr,Fn]) ⟨by simp [Expr.lbr,Fn,powTwo,apps,N,n0],rfl⟩

theorem formedFormer {H : Context} (nat : H.1.constType 0 0 (.sort one) 0) : HasSort H formerType (.succ one) :=
  ⟨_,piCheck (Γ := H) (A := N) (B := .sort one) (typeNatAt nat) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (w := .succ one)
      (.limax_pos _ _ _ rfl (.lmax_explicit _ _ 1 2
        (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h)))
        (.loffset_succ _ _ _ (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h)))))) rfl,.inl rfl⟩

theorem typeAtN {H : Context} (t : H.1.constType 280 0 formerType 0) : Core.Check H.1 H.2 atN (.sort one) :=
  appCheck (Γ := H) (A := N) (B := .sort one) (constAt t rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩

theorem formedCtor {H : Context} (nat : H.1.constType 0 0 (.sort one) 0)
    (fin : H.1.constType 289 0 NatWitnessFin.formerType 0) (p : PowTyped H)
    (t : H.1.constType 280 0 formerType 0) : ∃ k, HasSort H ctorType k := by
  have th := piAt (Γ := H) (d := 3) (A := finPow n0) (B := atN) (typeX fin p) (typeAtN t) (.limax_same _)
    (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := H) (d := 0) (A := N) (typeNatAt nat) th (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem typedValue {H : Context} (ct : H.1.constType 293 0 ctorType 0) : Core.Check H.1 H.2 val atN := by
  have f1 := appCheck (Γ := H) (A := N) (B := .pi (finPow (.bvar 0)) (.app F (.bvar 1)))
    (constAt ct rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := H) (A := finPow n0) (B := atN) f1 (fvarChecked 3 (finPow n0) rfl) rfl (by decide) ⟨rfl,rfl⟩

theorem formerOpen (h0 : ann 0 = none) : Opens ann G false 0 formerType [n0] [N] (.sort one) :=
  .pi (A := N) (X := N) (B := .sort one) (.inl rfl)
    (fun _ => .keep (spine _ [] []) (fun c us eq => by cases eq; simp [h0]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem recFormed {B : Context} (nat : B.1.constType 0 0 (.sort one) 0)
    (fin : B.1.constType 289 0 NatWitnessFin.formerType 0)
    (pw : ∀ es, PowTyped (withTypes B block roles es)) :
    let R := withTypes B block roles block.entries
    ∃ k, Core.Check R.1 R.2 recType (.sort k) := by
  let R := withTypes B block roles block.entries
  have ff : R.1.constType 280 0 formerType 0 := publishedType roles B _ fe (.head _)
  have fc : R.1.constType 293 0 ctorType 0 := publishedType roles B _ ce (.tail _ (.head _))
  have natR : R.1.constType 0 0 (.sort one) 0 := .inl nat
  have fN : Core.Check R.1 R.2 atN (.sort one) := typeAtN ff
  have mo : Core.Check R.1 R.2 motive motiveTy := fvarChecked 1 motiveTy rfl
  have tyM := piCheck (Γ := R) (A := atN) (B := .sort u) fN (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (w := .max one (.succ u)) (by familyImaxFact) rfl
  have moVal := appCheck (Γ := R) (B := .sort u) mo (typedValue fc) rfl (by decide) ⟨rfl,rfl⟩
  have moMaj := appCheck (Γ := R) (B := .sort u) mo (fvarChecked 3 atN rfl) rfl (by decide) ⟨rfl,rfl⟩
  have m := piAt (Γ := R) (d := 3) (typeX (.inl fin) (pw block.entries)) moVal (.limax_one_l _ rfl)
    (by decide) (by decide) rfl rfl
  have tail := piAt (Γ := R) (d := 3) fN moMaj (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have mi := piAt (Γ := R) (d := 2) m tail (.limax_same _) (by decide) (by decide) rfl rfl
  have mt := piAt (Γ := R) (d := 1) tyM mi (k := .imax (.max one (.succ u)) u) (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := R) (d := 0) (typeNatAt natR) mt (by familyImaxFact) (by decide) (by decide) rfl rfl⟩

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
    Core.Infer R.1 R.2 (.app (apps (.const 294 [u]) pre) val) (.app motive val) ∧
    Core.Infer R.1 R.2 (apps minor [x]) (.app motive val) := by
  let R := withTypes G block roles block.entries
  have r : Core.Infer R.1 R.2 (.const 294 [u]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G _ re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have p := appInfer (Γ := R) (x := n0) r rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := motive) p rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have left := appInfer (Γ := R) (x := val) i rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨left,appInfer (Γ := R) (x := x) im rfl (by decide) ⟨rfl,rfl⟩⟩

theorem ctorOpen (h0 : ann 0 = none) (h289 : ann 289 = none) :
    Opens ann G true 1 ctorType [n0,x] [N,finPow n0] atN := by
  refine .pi (A := N) (X := N) (B := .pi (finPow (.bvar 0)) (.app F (.bvar 1)))
    (.inl rfl) (fun _ => .keep (spine _ [] []) (fun c us eq => by cases eq; simp [h0]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (plugCorrect [n0] rfl _ 0 (by decide)) ?_
  exact .pi (A := finPow n0) (X := finPow n0) (B := atN) (.inl rfl)
    (fun _ => .keep (spine _ [] [powTwo n0]) (fun c us eq => by cases eq; simp [h289]))
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    (by simp [Core.TermScoped,finPow,powTwo,apps,Fn,n0,N,Expr.lbr,Expr.fvb]) rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [n0,motive] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [n0] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _))))

theorem fieldOrder : LocalsAfter [x] (arrayFvb pre) :=
  .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)

local macro "closeFields" : tactic => `(tactic|
  simp [closable,agrees,close,Example.bind,apps,val,pre,minor,minorTy,motive,motiveTy,major,x,n0,atN,F,C,Fn,finPow,
    powTwo,N,Expr.fvb,Expr.lbr])

theorem minorClosed : ClosePi Abs (.app motive val) [x] minorTy :=
  closePis [x] _ (by closeFields)
theorem recClosed : ClosePi Abs (.app motive major) (pre ++ [major]) recType :=
  closePis [major,minor,motive,n0] _ (by closeFields)
theorem ruleClosed : CloseLam Abs (apps minor [x]) (pre ++ [x]) rhs :=
  closeLams [x,minor,motive,n0] _ (by closeFields)

theorem leqOne : Leq one one :=
  .geq_eq _ _ _ NatAddWitness.PProdBlock.normOne NatAddWitness.PProdBlock.normOne

local macro "bvOccurs" : tactic => `(tactic|
  repeat' first
  | exact .occurs_leaf _ _ rfl
  | exact .occurs_const _ _ _ false (.ind_member_snoc _ _ [] [] false (.ind_member_nil _))
  | apply Occurs.occurs_app _ _ _ false false
  | apply Occurs.occurs_pi _ _ _ false false)

theorem constructorAdmission {B : Context} (nat : B.1.constType 0 0 (.sort one) 0)
    (fin : B.1.constType 289 0 NatWitnessFin.formerType 0)
    (pw : ∀ es, PowTyped (withTypes B block roles es)) (h0 : ann 0 = none) (h289 : ann 289 = none) :
    PlainConstructor ann (withTypes B block roles block.formers)
      (withTypes B block roles block.entries) block member ctor
      [n0] pre motive minor one false := by
  let R := withTypes B block roles block.formers
  have decl : R.1.constType 280 0 formerType 0 := publishedType roles B _ fe (.head _)
  refine ⟨formedCtor (.inl nat) (.inl fin) (pw _) decl,?_⟩
  refine ⟨ctorType,[x],[N],[finPow n0],2,minorTy,[one],.linst_skip _ _ rfl rfl,
    ctorOpen ann h0 h289,rfl,rfl,fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.bvar 1) (.bvar 0),apps minor [x],.app motive val,
    .app motive val,bodyLevels,?_,?_,(equation roles B).1,(equation roles B).2,.inl rfl⟩
  · intro t hT
    change t ∈ [N,finPow n0] at hT
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hT
    rcases hT with rfl | rfl
    · bvOccurs
    · simp only [finPow,powTwo,apps,List.foldl,Fn,N,n0]
      bvOccurs
  · intro i t l ht hl
    match i, ht, hl with
    | 0, ht, hl =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨⟨_,typeX (.inl fin) (pw _),.inl rfl⟩,.inr leqOne⟩
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.bvar 1) (.bvar 0)) 0 (by decide)

theorem plainMember (s : Needs roles G) (h0 : ann 0 = none) (h289 : ann 289 = none) :
    PlainMember roles ann (withColumns G block roles) block member := by
  refine ⟨rfl,rfl,rfl,⟨_,formedFormer (H := withColumns G block roles) s.nat⟩,?_,?_⟩
  · bvOccurs
  refine ⟨one,one,[n0],[N],[minor],1,3,formerType,.sort one,[false],rfl,
    ordered,.linst_skip _ _ rfl rfl,formerOpen ann h0,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,
    recClosed,recFormed roles (B := withColumns G block roles) s.nat s.fin s.pow⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann (B := withColumns G block roles) s.nat s.fin s.pow h0 h289
  | succ i => cases hc

theorem familyStep (s : Needs roles G) (h0 : ann 0 = none) (h289 : ann 289 = none) :
    FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann s h0 h289) (by decide) (by decide) rfl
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

/-- The exported names of the slots the block reads. -/
def names : Reserved.History := fun i =>
  if i = 0 then some (.str .anonymous "Nat")
  else if i = 31 then some ((ConLeche.Name.str .anonymous "OfNat").str "ofNat")
  else if i = 32 then some (.str .anonymous "instOfNatNat")
  else if i = 289 then some (.str .anonymous "Fin")
  else if i = hPowSlot then some ((ConLeche.Name.str .anonymous "HPow").str "hPow")
  else if i = instHPowSlot then some (.str .anonymous "instHPow")
  else if i = instPowSlot then some (.str .anonymous "instPowNat")
  else if i = instNatPowSlot then some (.str .anonymous "instNatPowNat") else none

theorem blockIdentity : Reserved.blockMatches names block = true := by decide

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [fe,ce,re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

end VLean.TermAdmission.NatWitnessBitVec
