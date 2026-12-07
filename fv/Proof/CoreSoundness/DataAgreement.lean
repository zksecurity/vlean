import Proof.CoreSoundness.DataModel
import Proof.CoreSoundness.WitnessData.StringDerivations

set_option autoImplicit false
namespace VLean.CoreSoundness.DataWitness
open VLean.Core ConLeche.Model
open VLean.Core.Recursive (Full baseFull deriveFull openInst)

def stringMotive (u : Level) := Expr.pi (.const 0 []) (.sort u)
def stringMinor := Expr.pi stringField (.app (.bvar 1) (.app (.const 1 []) (.bvar 0)))
def stringRecType (u : Level) := Expr.pi (stringMotive u) (.pi stringMinor (.pi (.const 0 []) (.app (.bvar 2) (.bvar 0))))
def stringRhs (u : Level) := Expr.lam (stringMotive u) (.lam stringMinor (.lam stringField (.app (.bvar 1) (.bvar 0))))
def source : Environment := { Examples.stringEnv with
  kind := fun c => if c = 8 then .recursorSlot else if c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 10 then .ctorSlot
    else if c = 5 then .definition else .other
  recData := fun c p i q => c = 8 ∧ p = 2 ∧ i = 0 ∧ q = 1
  constType := fun c ar t p => Examples.stringEnv.constType c ar t p ∨
    (p = 1 ∧ ((c = 8 ∧ ar = 1 ∧ t = stringRecType (.param 0)) ∨
      (c = 9 ∧ ar = 0 ∧ t = pairType) ∨ (c = 10 ∧ ar = 0 ∧ t = mkType))) }

def ds : RecursorRows.Declarations where
  universeCount c := if c = 2 ∨ c = 3 ∨ c = 7 ∨ c = 8 then 1 else 0
  ctorOf k c j := j = 0 ∧ ((k = 1 ∧ c = 0) ∨ (k = 10 ∧ c = 9))
  ctorData k np nf q := q = 1 ∧ ((k = 1 ∧ np = 0 ∧ nf = 1) ∨ (k = 10 ∧ np = 2 ∧ nf = 2))
  indData c np ni nc rf := ni = 0 ∧ nc = 1 ∧ rf = 0 ∧ ((c = 0 ∧ np = 0) ∨ (c = 9 ∧ np = 2))
  isInd c := c == 0 || c == 9
  exprPrivate _ := false
  recK _ _ _ := False
  recItem r j nf k rhs := r = 8 ∧ j = 0 ∧ nf = 1 ∧ k = 1 ∧ rhs = stringRhs (.param 0)

def pairTable : ConLeche.ProjTable := ⟨pairName,[],2,pairMk,2,#[.bvar 2,.bvar 1]⟩
def stringTable : ConLeche.ProjTable := ⟨ConLeche.stringName,[],0,ConLeche.stringOfListName,1,#[term names id stringField]⟩
def pairDecl := ConLeche.ConstantInfo.indInfo ⟨pairName,[],term names id pairType⟩
  {eta := true,all := [pairName],ctors := [pairMk],nparams := 2,neverZero := true}
def stringDecl := ConLeche.ConstantInfo.indInfo ⟨ConLeche.stringName,[],.sort (.succ .zero)⟩
  {eta := true,all := [ConLeche.stringName],ctors := [ConLeche.stringOfListName],neverZero := true}
def pairCtor := ConLeche.ConstantInfo.ctorInfo ⟨pairMk,[],term names id mkType⟩ 2 2 pairName
def stringCtor := ConLeche.ConstantInfo.ctorInfo ⟨ConLeche.stringOfListName,[],term names id (Examples.stringSlotType 1)⟩ 0 1 ConLeche.stringName
def stringRec := ConLeche.ConstantInfo.recInfo ⟨ConLeche.stringName.str "rec",[ConLeche.BasisDSL.uN],
  term names id (stringRecType (.param 0))⟩ 2 2 false [⟨ConLeche.stringOfListName,1,.plain,term names id (stringRhs (.param 0))⟩]

private theorem slots {c : Nat} (h : c < 8) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega

theorem agrees : EnvironmentAgreement source names target := by
  constructor
  · intro _ _ _ k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ h; cases h
  · intro c _ _ flag addr _; dsimp [source,Examples.stringEnv] at addr; split at addr <;> (try split at addr) <;> first | contradiction | (subst_vars; cases addr; rfl)
  · rintro c q t addr (h | ⟨_,⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩⟩)
    · rcases h.1 with lt | rfl | rfl <;> try cases addr
      rcases slots lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases addr
    all_goals cases addr
  · rintro c ar q pin ⟨addr,h | ⟨_,⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩⟩⟩
    · rcases h.1 with lt | rfl | rfl <;> try cases addr
      rcases slots lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases addr <;> rfl
    all_goals cases addr
  · intro c q t pin h
    obtain rfl : c = 6 := by exact beq_iff_eq.mp pin
    rfl
  · rintro c ar ty q (⟨lt,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩)
    · rcases lt with lt | rfl | rfl
      · rcases slots lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,rfl,rfl,by decide,rfl⟩
      all_goals exact ⟨_,rfl,rfl,by decide,rfl⟩
    all_goals exact ⟨_,rfl,rfl,by decide,rfl⟩
  · intro _ _ _ _ _ _ h; cases h

theorem recFacts : RecursorAgreement source ds names target := by
  constructor
  · rintro _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩; exact ⟨_,_,_,rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ ⟨_,h | h⟩ <;> rcases h with ⟨_,rfl,rfl⟩ <;>
      first | contradiction | exact ⟨_,_,rfl⟩
  · rintro _ _ _ ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> exact ⟨_,_,rfl⟩
  · rintro _ _ _ _ _ cv mi rp ik rs ⟨rfl,rfl,rfl,rfl,rfl⟩ found
    change some stringRec = _ at found
    cases found
    refine ⟨_,rfl,rfl,rfl,?_⟩
    rintro _ _ cc np nf cf caps ⟨_,⟨_,rfl⟩ | ⟨bad,_⟩⟩ ck fam us xs
    · change some stringCtor = _ at ck
      change some stringDecl = _ at fam
      cases ck; cases fam; rfl
    · cases bad

theorem kFacts : RecursorKAgreement source ds names target := by
  intro _ _ _ _ _ _ h; cases h
theorem liftFacts : QuotientLiftAgreement source names := by
  constructor <;> rintro _ _ ⟨_,h,_⟩ <;> cases h
theorem indFacts : QuotientIndAgreement source names := by
  constructor; intro _ _ _ h; cases h

theorem projectionFacts : ProjectionAgreement ds.toDeclarations names target := by
  constructor
  rintro _ _ _ _ _ _ ⟨_,_,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ ⟨_,⟨rfl,_⟩ | ⟨rfl,_⟩⟩ ⟨_,h | h⟩ <;>
    rcases h with ⟨_,_,rfl⟩ <;> first | contradiction | exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
theorem structureFacts : StructureAgreement ds.toDeclarations names target := by
  constructor
  rintro _ _ ⟨_,_,_,⟨rfl,_⟩ | ⟨rfl,_⟩⟩ cv caps h
  · change some stringDecl = _ at h; cases h; rfl
  · change some pairDecl = _ at h; cases h; rfl

theorem domainFacts : CoreSoundness.RecursorDomainAgreement source ds names target := by
  constructor
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ cv ik rules cc count rl ⟨rfl,rfl,rfl,rfl⟩
    ⟨_,rfl,rfl,rfl,rfl⟩ ⟨_,⟨_,rfl⟩ | ⟨bad,_⟩⟩ ⟨_,data⟩ rec ck sel us args major dom body lvls _arity len cl peel head
  · change some stringRec = _ at rec
    change some stringCtor = _ at ck
    cases rec; cases ck; cases sel
    match args,len with
    | [a,b],_ =>
      change some (ConLeche.Expr.forallE (.const ConLeche.stringName []) _) = some (.forallE dom body) at peel
      cases peel; cases head; rfl
  · cases bad

private theorem fixed {a v : ConLeche.Expr} {d : Nat} (h : a.looseBVarsBounded 0 = true) :
    a.instantiate1 v d = a := ConLeche.Expr.instantiate1_eq_self (by
      rw [ConLeche.Expr.looseBVarsBounded_iff] at h ⊢; omega)

theorem bodiesAgree : ProjectionBodiesAgree ds.toDeclarations names target := by
  rintro _ _ _ _ _ _ ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ ind ctor tbl cv np nf T found ck
  · change some stringTable = _ at found
    change some stringCtor = _ at ck
    cases found; cases ck
    obtain ⟨_,_,rfl⟩ := ctor.2.resolve_right (fun h => by cases h.1)
    obtain ⟨_,rfl⟩ := ind.2.2.2.resolve_right (fun h => by cases h.1)
    intro i hi us ps x hu hp cx cps a b residual
    have : i = 0 := by omega
    subst i
    obtain rfl : us = [] := List.length_eq_zero_iff.mp hu
    obtain rfl : ps = [] := List.length_eq_zero_iff.mp hp
    change some (ConLeche.Expr.forallE (term names id stringField) (.const ConLeche.stringName [])) = _ at residual
    cases residual
    exact ConLeche.Expr.instantiateList_eq_self (vs := [x]) (e := term names id stringField) rfl
  · change some pairTable = _ at found
    change some pairCtor = _ at ck
    cases found; cases ck
    obtain ⟨_,_,rfl⟩ := ctor.2.resolve_left (fun h => by cases h.1)
    obtain ⟨_,rfl⟩ := ind.2.2.2.resolve_left (fun h => by cases h.1)
    intro i hi us ps x hu hp cx cps a b residual
    obtain rfl : us = [] := List.length_eq_zero_iff.mp hu
    match ps,hp with
    | [A,B],_ =>
      have idx : i = 0 ∨ i = 1 := by omega
      rcases idx with rfl | rfl
      all_goals
        simp [ConLeche.piResidual,ConLeche.etaProjs,mkType,pairFamily,typeSort,term,ConLeche.Expr.instantiate1,
          ConLeche.Expr.instantiateLevelParams,fixed (cps A (by simp)),fixed (cps B (by simp))] at residual
        obtain ⟨rfl,rfl⟩ := residual
      · change (ConLeche.Expr.bvar 2).instantiateList [x,B,A] = A
        rw [ConLeche.Expr.instantiateList]; simpa using (ConLeche.Expr.instantiateList_eq_self (vs := [x,B]) (cps A (by simp)))
      · change (ConLeche.Expr.bvar 1).instantiateList [x,B,A] = B
        rw [ConLeche.Expr.instantiateList]; simpa using (ConLeche.Expr.instantiateList_eq_self (vs := [x]) (cps B (by simp)))

end VLean.CoreSoundness.DataWitness
