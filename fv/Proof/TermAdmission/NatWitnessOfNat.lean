/- The exported OfNat family at slots 28–30. Its Nat parameter uses
the already admitted canonical basis at slots 0–3. -/
import Proof.TermAdmission.NatAddWitnessHistory

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessOfNat
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plugCorrect appCheck appInfer piCheck bind close closable closePis closeLams)
open Core.Families.Example.Natural (N L)
open StructuralShape (ofNatFormer ofNatCtor ofNatRecAt ofNatRhsAt)
open NatAddWitnessCases (NatSlots checkN)
open NatAddWitness.PProdBlock (piAt publishedType)

def key : ConLeche.Name := .str .anonymous "OfNat"
def formerType := ofNatFormer 0
def ctorType := ofNatCtor 0 28
def recType := ofNatRecAt 0 28 29
def rhs := ofNatRhsAt 0 28 29
def ctor : Constructor := ⟨⟨29,key.str "mk",ctorType⟩,1,rhs⟩
def member : Member := ⟨⟨28,key,formerType⟩,0,[ctor],⟨30,key.str "rec",recType⟩,false⟩
def block : Block := ⟨1,2,[member],false,true⟩

private def fe : Entry := ⟨member.former,.former 0,1⟩
private def ce : Entry := ⟨ctor.toConstant,.ctor 0 0,1⟩
private def re : Entry := ⟨member.recursor,.recursor 0,2⟩

private abbrev u : Level := .param 0
private abbrev v : Level := .param 1
private abbrev S (w : Level) : Level := .succ w
private def F (w : Level) : Expr := .const 28 [w]
private def C (w : Level) : Expr := .const 29 [w]
private def A (w : Level) : Expr := .fvar 0 (.sort (S w))
private def num : Expr := .fvar 1 N
private def x (w : Level) : Expr := .fvar 4 (A w)
private def atAN (w : Level) : Expr := apps (F w) [A w,num]
private def value (w : Level) : Expr := apps (C w) [A w,num,x w]
private def motTy : Expr := .pi (atAN v) (.sort u)
private def mot : Expr := .fvar 2 motTy
private def minorTy := close true [x v] (.app mot (value v))
private def minor : Expr := .fvar 3 minorTy
private def major : Expr := .fvar 4 (atAN v)
private def pre : List Expr := [A v,num,mot,minor]

private def formerAt (w : Level) : Expr := .pi (.sort (S w)) (.pi N (.sort (S w)))
private def ctorAt (w : Level) : Expr := .pi (.sort (S w)) (.pi N (.pi (.bvar 1)
  (apps (F w) [.bvar 2,.bvar 1])))

local macro "ofNatLevels" : tactic => `(tactic|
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

private theorem instF (w : Level) : LInstS formerType [w] (formerAt w) := by
  ofNatLevels
private theorem instC (w : Level) : LInstS ctorType [w] (ctorAt w) := by
  ofNatLevels
private theorem instFP : LInst formerType [v] (formerAt v) := by
  apply LInst.linst_pi <;> try rfl
  · exact .linst_sort _ _ _ rfl (.linstl_succ _ _ _ (.linstl_param 0 _ _ (.lget_last [] _ _ rfl)))
  · apply LInst.linst_pi <;> try rfl
    · exact .linst_skip _ _ rfl rfl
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

private theorem typeF {G : Context} (decl : G.1.constType 28 1 formerType 0) (w : Level) :
    Core.Check G.1 G.2 (F w) (formerAt w) :=
  baseFull (.check_const _ _ 0 _ _ _ rfl decl (instF w) ⟨rfl,rfl⟩)

private theorem localA {G : Context} (w : Level) : Core.Check G.1 G.2 (A w) (.sort (S w)) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem localNum {G : Context} : Core.Check G.1 G.2 num N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem typeAtAN {G : Context} (decl : G.1.constType 28 1 formerType 0) (w : Level) :
    Core.Check G.1 G.2 (atAN w) (.sort (S w)) := by
  have ha := appCheck (Γ := G) (A := .sort (S w)) (B := .pi N (.sort (S w)))
    (typeF decl w) (localA w) rfl (by simp [Expr.lbr,N,A,F,apps,atAN,num]) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := N) (B := .sort (S w)) ha localNum rfl (by simp [Expr.lbr,N,A,F,apps,atAN,num]) ⟨rfl,rfl⟩

private theorem typeValue {G : Context} (decl : G.1.constType 29 1 ctorType 0) (w : Level) :
    Core.Check G.1 G.2 (value w) (atAN w) := by
  have hc : Core.Check G.1 G.2 (C w) (ctorAt w) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl decl (instC w) ⟨rfl,rfl⟩)
  have ha := appCheck (Γ := G) (A := .sort (S w))
    (B := .pi N (.pi (.bvar 1) (apps (F w) [.bvar 2,.bvar 1]))) hc
    (localA w) rfl (by simp [Expr.lbr,N,A,F,apps,atAN,num]) ⟨rfl,rfl⟩
  have hn := appCheck (Γ := G) (A := N) (B := .pi (A w) (apps (F w) [A w,.bvar 1]))
    ha localNum rfl (by simp [Expr.lbr,N,A,F,apps,atAN,num]) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := A w) (B := atAN w) hn
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by simp [Expr.lbr,N,A,F,apps,atAN,num]) ⟨rfl,rfl⟩

private theorem formedFormer {G : Context} (nat : NatSlots G) : ∃ w, HasSort G formerType w := by
  have c := piCheck (Γ := G) (A := N) (B := .sort (S u)) (checkN nat)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  exact ⟨_,_,piCheck (Γ := G) (A := .sort (S u)) (B := .pi N (.sort (S u)))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) c (by familyImaxFact) rfl,.inl rfl⟩

private theorem formedCtor {G : Context} (nat : NatSlots G) (hit : G.1.constType 28 1 formerType 0) :
    ∃ w, HasSort G ctorType w := by
  have field := piAt (Γ := G) (d := 4) (localA u) (typeAtAN hit u)
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have param := piAt (Γ := G) (d := 1) (checkN nat) field (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort (S u)) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    param (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem recTy_eq : recType = close true [major,minor,mot,num,A v] (.app mot major) := rfl
private theorem rhs_eq : rhs = close false [x v,minor,mot,num,A v] (apps minor [x v]) := rfl

variable (roles : Roles) (ann : Nat → Option Nat)

private theorem recursorFormed {G : Context} (nat : NatSlots G) :
    let R := withTypes G block roles block.entries
    ∃ w, Core.Check R.1 R.2 recType (.sort w) := by
  let R := withTypes G block roles block.entries
  have natR : NatSlots R := ⟨.inl nat.former,.inl nat.zero,.inl nat.succ,.inl nat.recursor⟩
  have f : R.1.constType 28 1 formerType 0 := publishedType roles G block.entries fe (.head _)
  have c : R.1.constType 29 1 ctorType 0 := publishedType roles G block.entries ce (.tail _ (.head _))
  have an := typeAtAN f v
  have mc : Core.Check R.1 R.2 mot motTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mj : Core.Check R.1 R.2 (.app mot major) (.sort u) :=
    appCheck (Γ := R) (A := atAN v) (B := .sort u) mc (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
      (by decide) ⟨rfl,rfl⟩
  have mv : Core.Check R.1 R.2 (.app mot (value v)) (.sort u) :=
    appCheck (Γ := R) (A := atAN v) (B := .sort u) mc (typeValue c v) rfl (by decide) ⟨rfl,rfl⟩
  have mt : Core.Check R.1 R.2 motTy (.sort _) :=
    piCheck (Γ := R) (A := atAN v) (B := .sort u) an (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl
  have tail := piAt (Γ := R) (d := 4) an mj (by familyImaxFact) (by decide) (by decide) rfl rfl
  have field := piAt (Γ := R) (d := 4) (localA v) mv (by familyImaxFact) (by decide) (by decide) rfl rfl
  have mi := piAt (Γ := R) (d := 3) field tail (by familyImaxFact) (by decide) (by decide) rfl rfl
  have m := piAt (Γ := R) (d := 2) mt mi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have nm := piAt (Γ := R) (d := 1) (checkN natR) m (by familyImaxFact) (by decide) (by decide) rfl rfl
  have top := piAt (Γ := R) (d := 0) (A := .sort (S v)) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    nm (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,top⟩

private theorem recLevels : LInstS recType [u,v] recType := by ofNatLevels
private theorem rhsLevels : LInstS rhs [u,v] rhs := by ofNatLevels
private theorem equation (G : Context) :
    let R := withTypes G block roles block.entries
    Core.Infer R.1 R.2 (.app (apps (.const 30 [u,v]) pre) (value v)) (.app mot (value v)) ∧
    Core.Infer R.1 R.2 (apps minor [x v]) (.app mot (value v)) := by
  let R := withTypes G block roles block.entries
  have head : Core.Infer R.1 R.2 (.const 30 [u,v]) recType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl (publishedType roles G block.entries re (.tail _ (.tail _ (.head _))))
      recLevels ⟨rfl,rfl⟩)
  have a := appInfer (Γ := R) (x := A v) head rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := R) (x := num) a rfl (by decide) ⟨rfl,rfl⟩
  have m := appInfer (Γ := R) (x := mot) b rfl (by decide) ⟨rfl,rfl⟩
  have i := appInfer (Γ := R) (x := minor) m rfl (by decide) ⟨rfl,rfl⟩
  have im : Core.Infer R.1 R.2 minor minorTy := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact ⟨appInfer (Γ := R) (x := value v) i rfl (by decide) ⟨rfl,rfl⟩,
    appInfer (Γ := R) (x := x v) im rfl (by decide) ⟨rfl,rfl⟩⟩


private theorem stripN (off : ann 0 ≠ some 0) : Strips ann N N := by
  exact .keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => by cases h; exact off)

private theorem formerOpen {G : Context} (off : ann 0 ≠ some 0) :
    Opens ann G false 0 (formerAt v) [A v,num] [.sort (S v),N] (.sort (S v)) := by
  refine .pi (A := .sort (S v)) (X := .sort (S v)) (B := .pi N (.sort (S v))) (.inl rfl)
    (fun _ => NatAddWitness.PProdBlock.sortKept ann _)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) ?_
  exact .pi (A := N) (X := N) (B := .sort (S v)) (.inl rfl) (fun _ => stripN ann off)
    (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,trivial⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

private theorem ctorOpen {G : Context} :
    Opens ann G true 2 (ctorAt v) [A v,num,x v] [.sort (S v),N,A v] (atAN v) := by
  refine .pi (A := .sort (S v)) (X := .sort (S v))
    (B := .pi N (.pi (.bvar 1) (apps (F v) [.bvar 2,.bvar 1])))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [A v] rfl _ 0 (by decide)) ?_
  refine .pi (A := N) (X := N) (B := .pi (A v) (apps (F v) [A v,.bvar 1]))
    (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
    ⟨trivial,rfl,by decide,trivial⟩ rfl (plugCorrect [num] rfl _ 0 (by decide)) ?_
  exact .pi (A := A v) (X := A v) (B := atAN v) (.inl rfl)
    (fun _ => NatAddWitness.PProdBlock.localKept ann _ _) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ ⟨trivial,rfl,by decide,⟨trivial,rfl,by decide,trivial⟩⟩ rfl
    (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)

private theorem ordered : LocalsAfter (pre ++ [major]) 0 :=
  .locals_after_snoc pre _ _ _ (by decide) (by decide)
    (.locals_after_snoc [A v,num,mot] _ _ _ (by decide) (by decide)
      (.locals_after_snoc [A v,num] _ _ _ (by decide) (by decide)
        (.locals_after_snoc [A v] _ _ _ (by decide) (by decide)
          (.locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)))))

private theorem natIndependent : Occurs N [.const 28 []] false :=
  .occurs_const 0 [] _ false (.ind_member_snoc 0 28 [] [] false (.ind_member_nil _))

private theorem fieldOrder : LocalsAfter [x v] (arrayFvb pre) :=
  .locals_after_snoc [] _ _ _ (by decide) (by decide) (.locals_after_nil _)

local macro "ofNatBinders" : tactic => `(tactic|
  simp [Example.closable,Example.agrees,Example.close,Example.bind,apps,value,pre,minor,minorTy,mot,motTy,
    major,x,num,A,atAN,F,C,N,Expr.fvb,Expr.lbr])

private theorem minorClosed : ClosePi Abs (.app mot (value v)) [x v] minorTy :=
  closePis [x v] _ (by ofNatBinders)

private theorem recClosed : ClosePi Abs (.app mot major) (pre ++ [major]) recType := by
  rw [recTy_eq]
  exact closePis [major,minor,mot,num,A v] _ (by ofNatBinders)

private theorem ruleClosed : CloseLam Abs (apps minor [x v]) (pre ++ [x v]) rhs := by
  rw [rhs_eq]
  exact closeLams [x v,minor,mot,num,A v] _ (by ofNatBinders)

private theorem leqField : Leq (S v) (S v) := by
  have atom : LNorm (S v) (S v) := .lnorm_atom _ _ _ (.loffset_succ _ _ _ (NatAddWitness.PProdBlock.offParam 1))
    (.inr ⟨1,rfl⟩)
  exact .geq_eq _ _ _ atom atom

private theorem constructorAdmission {G : Context} (nat : NatSlots G) :
    PlainConstructor ann (withTypes G block roles block.formers) (withTypes G block roles block.entries)
      block member ctor [A v,num] pre mot minor (S v) false := by
  let T := withTypes G block roles block.formers
  have natT : NatSlots T := ⟨.inl nat.former,.inl nat.zero,.inl nat.succ,.inl nat.recursor⟩
  have declared : T.1.constType 28 1 formerType 0 := publishedType roles G block.formers fe (.head _)
  have field : HasSort T (A v) (S v) := ⟨_,localA v,.inl rfl⟩
  refine ⟨formedCtor natT declared,?_⟩
  refine ⟨ctorAt v,[x v],[.sort (S v),N],[A v],3,minorTy,[S v],instCP,ctorOpen ann,rfl,rfl,
    fieldOrder,?_,rfl,?_,rfl,rfl,minorClosed,ruleClosed,
    rhs,.app (.bvar 1) (.bvar 0),apps minor [x v],.app mot (value v),.app mot (value v),
    rhsLevels,?_,?_,(equation roles G).1,(equation roles G).2,.inl rfl⟩
  · intro t h
    change t ∈ [.sort (S v),N,A v] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact .occurs_leaf _ _ rfl
    · exact natIndependent
    · exact .occurs_leaf _ _ rfl
  · intro i t l ht hl
    cases i with
    | zero =>
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hl
      exact ⟨field,.inr leqField⟩
    | succ i => cases ht
  · repeat' first | apply LamTail.lam_tail_step | exact .lam_tail_nil _
  · exact plugCorrect _ rfl (.app (.bvar 1) (.bvar 0)) 0 (by decide)

private theorem plainMember {G : Context} (nat : NatSlots G) (off : ann 0 ≠ some 0) :
    PlainMember roles ann (withColumns G block roles) block member := by
  let T := withColumns G block roles
  have natT : NatSlots T := ⟨nat.former,nat.zero,nat.succ,nat.recursor⟩
  refine ⟨rfl,rfl,rfl,formedFormer natT,?_,?_⟩
  · exact .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl)
      (.occurs_pi _ _ _ false false natIndependent (.occurs_leaf _ _ rfl))
  refine ⟨S v,S v,[A v,num],[.sort (S v),N],[minor],2,4,formerAt v,.sort (S v),[false],rfl,
    ordered,instFP,formerOpen ann off,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,?_,recClosed,recursorFormed roles natT⟩
  intro i c z flag hc hz hf
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hc
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hf
    exact constructorAdmission roles ann natT
  | succ i => cases hc

theorem familyStep {G : Context} (nat : NatSlots G) (off : ann 0 ≠ some 0) :
    FamilyStep roles ann G block (published roles G block) :=
  FamilyStep.plain member (plainMember roles ann nat off) (by decide) (by decide) rfl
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

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e he
  change e ∈ [fe,ce,re] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

theorem reached {prior : List Declaration} {G : Context} (prev : Admits prior G)
    (nat : NatSlots G) (off : Reserved.annotations (canonical prior) 0 ≠ some 0)
    (fresh : ∀ e ∈ block.entries, Fresh G e.constant.index)
    (new : NewNames prior (.family block)) :
    Admits (.family block :: prior) (published (Reserved.roles (canonical prior)) G block) :=
  .family prev fresh new (fun e mem prot => (unprotected e mem prot).elim)
    (familyStep _ _ nat off)

abbrev prior : List Declaration := .family block :: NatAddWitness.natPrior
abbrev context := published (Reserved.roles (canonical NatAddWitness.natPrior)) NatAddWitness.natContext block

theorem reachesOfNat : Admits prior context := by
  apply reached NatAddWitness.reachesNat NatAddWitnessCases.natSlotsBefore (by decide)
  · intro e mem
    change e ∈ [fe,ce,re] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;>
      exact NatAddWitness.freshIndex NatAddWitness.reachesNat (by decide)
  · intro x hx d hd y hy
    obtain rfl := List.mem_singleton.mp hd
    change x ∈ [(28,key),(29,key.str "mk"),(30,key.str "rec")] at hx
    change y ∈ [(0,ConLeche.natName),(1,ConLeche.natZeroName),(2,ConLeche.natSuccName),
      (3,ConLeche.natName.str "rec")] at hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide

theorem ofNatMatched : Reserved.blockMatches (canonical NatAddWitness.natPrior) block = true := by decide
theorem ofNatCanonical : canonical prior 28 = some key := by decide

/-! The two literal instance helpers at slots 31 and 32. -/

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  data : G.2.indData 28 2 0 1 0
  parent : G.2.ctorOf 29 28 0
  fields : G.2.ctorData 29 2 1 0
  universes : G.2.universeCount 28 = 1
  former : G.1.constType 28 1 formerType 0
  ctor : G.1.constType 29 1 ctorType 0

theorem publishedSlots {G : Context} (nat : NatSlots G) : Slots (published roles G block) :=
  ⟨nat.published roles block,.inr ⟨member,.head _,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨member,.head _,ctor,rfl,rfl,rfl⟩,.inr ⟨member,.head _,ctor,.head _,rfl,rfl,rfl⟩,rfl,
    publishedType roles G block.entries fe (.head _),publishedType roles G block.entries ce (.tail _ (.head _))⟩

private def fieldTy (w : Level) : Expr := .pi (apps (F w) [.bvar 1,.bvar 0]) (.bvar 2)

def projType : Expr := .pi (.sort (S u)) (.pi N (fieldTy u))
def projValue : Expr := .lam (.sort (S u)) (.lam N (.lam (apps (F u) [.bvar 1,.bvar 0]) (.proj 28 0 (.bvar 0))))
def projName : ConLeche.Name := key.str "ofNat"
def projPoint : Point := ⟨31,projName,1,projType,.definition projValue⟩

private def instType : Expr := .pi N (apps (F .zero) [N,.bvar 0])
private def instValue : Expr := .lam N (apps (C .zero) [N,.bvar 0,.bvar 0])
private def instName : ConLeche.Name := .str .anonymous "instOfNatNat"
def instPoint : Point := ⟨32,instName,0,instType,.definition instValue⟩

private theorem typeProjection {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (.proj 28 0 (.fvar 2 (atAN u))) (A u) := by
  let major := Expr.fvar 2 (atAN u)
  have f : Core.Infer G.1 G.2 (F u) (formerAt u) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.former (instF u) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := A u) (A := .sort (S u)) (B := .pi N (.sort (S u))) f
    rfl (by decide) ⟨rfl,rfl⟩
  have n : Core.Infer G.1 G.2 (atAN u) (.sort (S u)) :=
    appInfer (Γ := G) (x := num) (A := N) (B := .sort (S u)) a rfl (by decide) ⟨rfl,rfl⟩
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨atAN u,atAN u,ctorType,ctorAt u,29,1,0,0,[u],[A u,num],[],[],s.universes.symm,by decide,
    s.parent,IotaWitness.spine 28 [u] [A u,num],rfl,instC u,
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,s.data,s.fields,s.ctor,?_,
    rfl,formerType,0,2,S u,s.former,.inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _)),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data (A u) (atAN u)
  · exact ⟨_,S u,n,.inl rfl,rfl⟩
  · refine .proj_cursor_param [A u] num N _ _ ?_ (by decide)
      (plugCorrect [num] rfl (.pi (A u) (apps (F u) [A u,.bvar 1])) 0 (by decide))
    exact .proj_cursor_param [] (A u) (.sort (S u)) _ _ .proj_cursor_nil (by decide)
      (plugCorrect [A u] rfl _ 0 (by decide))

local macro "ofNatLamScope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,N,A,F,atAN,num,apps,Expr.lbr])

private theorem projFormed {G : Context} (s : Slots G) : ∃ w, HasSort G projType w := by
  have field := piAt (Γ := G) (d := 2) (typeAtAN s.former u) (localA u)
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  have numeric := piAt (Γ := G) (d := 1) (checkN s.nat) field (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort (S u)) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    numeric (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem projChecked {G : Context} (s : Slots G) : Core.Check G.1 G.2 projValue projType := by
  open EqualityElimination in
  have body := lamCheck (Γ := G) (D := atAN u) (d := 2) (b := .proj 28 0 (.bvar 0)) (T := A u)
    (typeAtAN s.former u) (typeProjection s) (by decide) ⟨rfl,rfl⟩ (by ofNatLamScope) (by decide)
  open EqualityElimination in
  have numeric := lamCheck (Γ := G) (D := N) (d := 1)
    (b := .lam (apps (F u) [A u,.bvar 0]) (.proj 28 0 (.bvar 0))) (T := .pi (atAN u) (A u))
    (checkN s.nat) body (by decide) ⟨rfl,rfl⟩ (by ofNatLamScope) (by decide)
  exact EqualityElimination.lamCheck (Γ := G) (D := .sort (S u)) (d := 0)
    (b := .lam N (.lam (apps (F u) [.bvar 1,.bvar 0]) (.proj 28 0 (.bvar 0))))
    (T := .pi N (.pi (apps (F u) [A u,.bvar 0]) (A u)))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) numeric
    (by decide) ⟨rfl,rfl⟩ (by ofNatLamScope) (by decide)

private def atNat (t : Expr) : Expr := apps (F .zero) [N,t]

private theorem instFormed {G : Context} (s : Slots G) : ∃ w, HasSort G instType w := by
  have a := appCheck (Γ := G) (A := .sort L) (B := .pi N (.sort L)) (typeF s.former .zero)
    (checkN s.nat) rfl (by decide) ⟨rfl,rfl⟩
  have n : Core.Check G.1 G.2 (atNat (.fvar 0 N)) (.sort L) :=
    appCheck (Γ := G) (A := N) (B := .sort L) a (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact ⟨_,_,piCheck (Γ := G) (A := N) (B := atNat (.bvar 0)) (checkN s.nat) n (by familyImaxFact) rfl,.inl rfl⟩

private theorem instChecked {G : Context} (s : Slots G) : Core.Check G.1 G.2 instValue instType := by
  have c : Core.Check G.1 G.2 (C .zero) (ctorAt .zero) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.ctor (instC .zero) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (A := .sort L) (B := .pi N (.pi (.bvar 1) (apps (F .zero) [.bvar 2,.bvar 1]))) c
    (checkN s.nat) rfl (by decide) ⟨rfl,rfl⟩
  have h : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have g := appCheck (Γ := G) (A := N) (B := .pi N (atNat (.bvar 1))) f h rfl (by decide) ⟨rfl,rfl⟩
  have payload := appCheck (Γ := G) (A := N) (B := atNat (.fvar 0 N)) g h rfl (by decide) ⟨rfl,rfl⟩
  exact EqualityElimination.lamCheck (Γ := G) (D := N) (d := 0)
    (b := apps (C .zero) [N,.bvar 0,.bvar 0]) (T := atNat (.fvar 0 N)) (checkN s.nat) payload (by decide) ⟨rfl,rfl⟩ (by simp [Example.agrees,atNat,N,F,apps]) (by decide)

theorem projStep {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 31)
    (matched : auth projPoint) : PointStep auth G projPoint (publishPoint G projPoint) := by
  obtain ⟨w,formed⟩ := projFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,projType,projChecked s,.inl rfl⟩

theorem instStep {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 32)
    (matched : auth instPoint) : PointStep auth G instPoint (publishPoint G instPoint) := by
  obtain ⟨w,formed⟩ := instFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,instType,instChecked s,.inl rfl⟩

theorem Slots.point {G : Context} (s : Slots G) {p : Point} (off : p.index ≠ 28) :
    Slots (publishPoint G p) := by
  refine ⟨s.nat.point p,s.data,s.parent,s.fields,?_,.inl s.former,.inl s.ctor⟩
  change (if 28 = p.index then p.universes else G.2.universeCount 28) = 1
  rw [ite_eq_right (Ne.symm off),s.universes]

abbrev projPrior := Declaration.point projPoint :: prior
abbrev projContext := publishPoint context projPoint
abbrev instPrior := Declaration.point instPoint :: projPrior
abbrev instContext := publishPoint projContext instPoint

theorem reachesProj : Admits projPrior projContext :=
  .point reachesOfNat (NatAddWitness.freshName (by decide)) (projStep (publishedSlots _ NatAddWitnessCases.natSlotsBefore)
    (NatAddWitness.freshIndex reachesOfNat (by decide))
    (fun h => ((by decide : projName ∉ Reserved.protectedNames) h).elim))

theorem reachesInst : Admits instPrior instContext :=
  .point reachesProj (NatAddWitness.freshName (by decide))
    (instStep ((publishedSlots _ NatAddWitnessCases.natSlotsBefore).point (by decide))
      (NatAddWitness.freshIndex reachesProj (by decide))
      (fun h => ((by decide : instName ∉ Reserved.protectedNames) h).elim))

theorem projMatched : Reserved.pointMatches (canonical prior) projPoint = true := by decide
theorem instMatched : Reserved.pointMatches (canonical projPrior) instPoint = true := by decide

/-- The resolved exported numeral term, before its typeclass wrappers
reduce. This is the term that appears in the primitive address cone. -/
def numeral (n : Nat) : Expr :=
  apps (.const 31 [.zero]) [N,.natLit n,.app (.const 32 []) (.natLit n)]

structure NumeralSlots (G : Context) : Prop where
  basis : Slots G
  projTypeAt : G.1.constType 31 1 projType 0
  instTypeAt : G.1.constType 32 0 instType 0
  projValueAt : G.1.constValue 31 projValue 0
  instValueAt : G.1.constValue 32 instValue 0
  projClass : G.1.natOpClass 31 = 0
  instClass : G.1.natOpClass 32 = 0
  projElim : G.1.eliminator 31 = false
  instElim : G.1.eliminator 32 = false

theorem numeralSlots : NumeralSlots instContext :=
  ⟨((publishedSlots _ NatAddWitnessCases.natSlotsBefore).point (by decide)).point (by decide),
    .inl (.inr ⟨rfl,rfl,rfl⟩),.inr ⟨rfl,rfl,rfl⟩,.inl (.inr ⟨rfl,rfl⟩),.inr ⟨rfl,rfl⟩,
    rfl,rfl,rfl,rfl⟩

private def projTypeAtZero : Expr := .pi (.sort L) (.pi N (fieldTy .zero))
private def projValueAtZero : Expr :=
  .lam (.sort L) (.lam N (.lam (apps (F .zero) [.bvar 1,.bvar 0]) (.proj 28 0 (.bvar 0))))

private theorem projTypeLevels : LInstS projType [.zero] projTypeAtZero := by ofNatLevels
private theorem projValueLevels : LInstS projValue [.zero] projValueAtZero := by ofNatLevels

theorem numeralTyped {G : Context} (s : NumeralSlots G) {n : Nat} (valid : natBounded n)
    (addr : G.1.natAddress 0 = true) (support : Core.NatSlots G.1) :
    Core.Check G.1 G.2 (numeral n) N := by
  let lit := Expr.natLit n
  have t : Core.Check G.1 G.2 lit N :=
    baseFull (.check_nat _ 0 0 _ valid addr s.basis.nat.former support ⟨rfl,rfl⟩)
  have ih : Core.Check G.1 G.2 (.const 32 []) instType :=
    NatAddWitnessCases.fixedConst s.instTypeAt rfl rfl rfl
  have h := appCheck (Γ := G) (A := N) (B := atNat (.bvar 0)) ih t rfl (by decide) ⟨rfl,rfl⟩
  have ph : Core.Check G.1 G.2 (.const 31 [.zero]) projTypeAtZero :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.projTypeAt projTypeLevels ⟨rfl,rfl⟩)
  have pa := appCheck (Γ := G) (A := .sort L) (B := .pi N (fieldTy .zero)) ph (checkN s.basis.nat)
    rfl (by decide) ⟨rfl,rfl⟩
  have pn := appCheck (Γ := G) (A := N) (B := .pi (atNat (.bvar 0)) N) pa t rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := atNat lit) (B := N) pn h rfl (by decide) ⟨rfl,rfl⟩

theorem numeralRed {G : Context} (s : NumeralSlots G) (n : Nat) :
    Core.Red G.1 G.2 (numeral n) (.natLit n) := by
  let t := Expr.natLit n
  let i := Expr.app (.const 32 []) t
  let c := apps (C .zero) [N,t,t]
  have projDelta : Core.Red G.1 G.2 (.const 31 [.zero]) projValueAtZero :=
    baseFull (.red_delta _ _ 0 _ _ _ _ rfl s.projClass s.projElim s.projValueAt s.projTypeAt projValueLevels ⟨rfl,rfl⟩)
  have instDelta : Core.Red G.1 G.2 (.const 32 []) instValue :=
    baseFull (.red_delta _ _ 0 _ _ _ _ rfl s.instClass s.instElim s.instValueAt s.instTypeAt
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have appl := baseFull (.red_app _ _ N projDelta ⟨rfl,rfl⟩)
  have appl' := baseFull (.red_app _ _ t appl ⟨rfl,rfl⟩)
  have appl'' := baseFull (.red_app _ _ i appl' ⟨rfl,rfl⟩)
  have beta : Core.Red G.1 G.2 (apps projValueAtZero [N,t,i]) (.proj 28 0 i) :=
    Recursive.betaChainRow (k := 2) rfl rfl
  have instBeta : Core.Red G.1 G.2 (.app instValue t) c :=
    Recursive.betaChainRow (k := 0) rfl rfl
  have normInst : Core.Red G.1 G.2 i c :=
    baseFull (.red_trans _ _ _ (baseFull (.red_app _ _ t instDelta ⟨rfl,rfl⟩)) instBeta ⟨rfl,rfl⟩)
  have field : Core.Red G.1 G.2 (.proj 28 0 i) t := by
    apply Recursive.deriveFull
    refine .core (.reduce (.red_proj 28 0 i c t (.inr normInst) ?_ ⟨rfl,rfl⟩))
    exact ⟨29,2,1,0,0,[.zero],[N,t,t],s.basis.fields,by decide,s.basis.parent,
      IotaWitness.spine 29 [.zero] [N,t,t],getOfLookup rfl,⟨rfl,⟨0,s.basis.data⟩,rfl,s.basis.universes.symm⟩⟩
  exact baseFull (.red_trans _ _ _ appl'' (baseFull (.red_trans _ _ _ beta field ⟨rfl,rfl⟩)) ⟨rfl,rfl⟩)

end VLean.TermAdmission.NatWitnessOfNat
