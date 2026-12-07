import Proof.CoreSoundness.DataAgreement

set_option autoImplicit false
namespace VLean.CoreSoundness.DataWitness.Large
open VLean.Core ConLeche.Model
open VLean.CoreSoundness.AccExample

def classType := Expr.const 15 []
def classCtor := Expr.pi (.const 6 []) classType
def classMotive (v : Level) := Expr.pi classType (.sort v)
def classMinor := Expr.pi (.const 6 []) (.app (.bvar 1) (.app (.const 16 []) (.bvar 0)))
def classRec (v : Level) := Expr.pi (classMotive v) (.pi classMinor (.pi classType (.app (.bvar 2) (.bvar 0))))
def classRhs (v : Level) := Expr.lam (classMotive v) (.lam classMinor (.lam (.const 6 []) (.app (.bvar 1) (.bvar 0))))

-- The provider's numeric universe parameters are local to each declaration.
abbrev rawAccRec := recType (.param 0) (.param 1)
abbrev rawAccRhs := rhs (.param 0) (.param 1)
def source : Environment := { DataWitness.source with
  natOpClass := fun c => if c = 20 then 1 else 0
  constValue := fun c t q => c = 20 ∧ t = .const 21 [] ∧ q = 1
  kind := fun c => if c = 20 ∨ c = 21 then .definition else if c = 14 ∨ c = 17 then .recursorSlot else if c = 13 ∨ c = 16 then .ctorSlot else DataWitness.source.kind c
  recData := fun c p i q => if c = 14 then p = 4 ∧ i = 1 ∧ q = 1 else if c = 17 then p = 2 ∧ i = 0 ∧ q = 1
    else DataWitness.source.recData c p i q
  constType := fun c ar t p => match c with
    | 12 => ar = 1 ∧ t = former (.param 0) ∧ p = 1
    | 13 => ar = 1 ∧ t = constructorType (.param 0) ∧ p = 1
    | 14 => ar = 2 ∧ t = rawAccRec ∧ p = 1
    | 15 => ar = 0 ∧ t = typeSort ∧ p = 1
    | 16 => ar = 0 ∧ t = classCtor ∧ p = 1
    | 17 => ar = 1 ∧ t = classRec (.param 0) ∧ p = 1
    | 20 | 21 => ar = 0 ∧ t = addType ∧ p = 1
    | k => DataWitness.source.constType k ar t p }

def tables : RecursorRows.Declarations := { DataWitness.ds with
  universeCount := fun c => if c = 14 then 2 else if c = 12 ∨ c = 13 ∨ c = 17 then 1 else DataWitness.ds.universeCount c
  indData := fun c np ni nc rf => if c = 15 then np = 0 ∧ ni = 0 ∧ nc = 1 ∧ rf = 0 else DataWitness.ds.indData c np ni nc rf
  isInd := fun c => c == 15 || DataWitness.ds.isInd c
  ctorOf := fun k c j => if k = 13 then c = 12 ∧ j = 0 else if k = 16 then c = 15 ∧ j = 0 else DataWitness.ds.ctorOf k c j
  ctorData := fun k p f q => if k = 13 then p = 2 ∧ f = 2 ∧ q = 1 else if k = 16 then p = 0 ∧ f = 1 ∧ q = 1
    else DataWitness.ds.ctorData k p f q
  recItem := fun r j f k body => if r = 14 then j = 0 ∧ f = 2 ∧ k = 13 ∧ body = rawAccRhs
    else if r = 17 then j = 0 ∧ f = 1 ∧ k = 16 ∧ body = classRhs (.param 0)
    else DataWitness.ds.recItem r j f k body }

private def accCV := ConLeche.ConstantVal.mk (names.constant 14) [ConLeche.BasisDSL.vN,ConLeche.BasisDSL.uN]
  (term names id (recType (.param 1) (.param 0)))
private def accRule := ConLeche.RecRule.mk (names.constant 13) 2 .plain (term names id (rhs (.param 1) (.param 0)))
private def accCC := ConLeche.ConstantVal.mk (names.constant 13) [ConLeche.BasisDSL.uN] (term names id (constructorType (.param 0)))
private def classCV := ConLeche.ConstantVal.mk (names.constant 17) [ConLeche.BasisDSL.uN] (term names id (classRec (.param 0)))
private def classRule := ConLeche.RecRule.mk (names.constant 16) 1 .plain (term names id (classRhs (.param 0)))
private def classCC := ConLeche.ConstantVal.mk (names.constant 16) [] (term names id classCtor)

private theorem typeFound {c ar q : Nat} {t : Expr} (d : source.constType c ar t q) :
    ∃ ci, target.find? (names.constant c) = some ci ∧ ci.toConstantVal.levelParams.length = ar ∧
    ci.toConstantVal.levelParams.Nodup ∧ ci.toConstantVal.type = term (declarationNames names ci.toConstantVal.levelParams) id t := by
  dsimp only [source] at d
  split at d
  all_goals first | (rcases d with ⟨rfl,rfl,rfl⟩; exact ⟨_,rfl,rfl,by decide,rfl⟩) | exact DataWitness.agrees.typeLookup _ _ _ _ d

theorem agrees : EnvironmentAgreement source names target := by
  constructor
  · intro c _ _ k cls lo _ _
    change (if c = 20 then 1 else 0) = k at cls
    split at cls
    · subst c; subst k; rfl
    · omega
  · intro _ _ _ _ h; cases h
  · intro c _ _ flag addr _
    dsimp [source,DataWitness.source,Examples.stringEnv] at addr
    split at addr <;> (try split at addr) <;> first | contradiction | (subst_vars; cases addr; rfl)
  · intro c _ _ addr _
    change (match c with | 0 => _ | 1 => _ | 2 => _ | 3 => _ | 4 => _ | 5 => _ | _ => _) = _ at addr
    split at addr <;> cases addr <;> rfl
  · rintro c _ _ pin ⟨addr,_⟩
    change (match c with | 0 => _ | 1 => _ | 2 => _ | 3 => _ | 4 => _ | 5 => _ | _ => _) = _ at addr
    split at addr <;> cases addr <;> rfl
  · intro c _ _ h _; obtain rfl : c = 6 := beq_iff_eq.mp h; rfl
  · exact fun _ _ _ _ => typeFound
  · rintro _ _ _ _ _ decl ⟨rfl,rfl,rfl⟩ _
    obtain ⟨rfl,rfl,_⟩ := decl
    exact ⟨_,.abbrev,rfl⟩

private theorem owners {k c j : Nat} (h : tables.ctorOf k c j) :
    (k = 13 ∧ c = 12 ∧ j = 0) ∨ (k = 16 ∧ c = 15 ∧ j = 0) ∨
    (k = 1 ∧ c = 0 ∧ j = 0) ∨ (k = 10 ∧ c = 9 ∧ j = 0) := by
  change (if k = 13 then _ else if k = 16 then _ else _) at h
  split at h
  · exact .inl ⟨by assumption,h⟩
  split at h
  · exact .inr (.inl ⟨by assumption,h⟩)
  obtain ⟨j0,h|h⟩ := h
  · exact .inr (.inr (.inl ⟨h.1,h.2,j0⟩))
  · exact .inr (.inr (.inr ⟨h.1,h.2,j0⟩))

private theorem items {r j f k : Nat} {t : Expr} (h : tables.recItem r j f k t) :
    (r = 14 ∧ j = 0 ∧ f = 2 ∧ k = 13 ∧ t = rawAccRhs) ∨
    (r = 17 ∧ j = 0 ∧ f = 1 ∧ k = 16 ∧ t = classRhs (.param 0)) ∨
    (r = 8 ∧ j = 0 ∧ f = 1 ∧ k = 1 ∧ t = stringRhs (.param 0)) := by
  change (if r = 14 then _ else if r = 17 then _ else _) at h
  split at h
  · exact .inl ⟨by assumption,h⟩
  split at h
  · exact .inr (.inl ⟨by assumption,h⟩)
  exact .inr (.inr h)

theorem recFacts : RecursorAgreement source tables names target := by
  constructor
  · intro r p i q _ d
    change (if r = 14 then _ else if r = 17 then _ else _) at d
    split at d
    · subst r; obtain ⟨rfl,rfl,rfl⟩ := d; exact ⟨_,_,_,rfl⟩
    split at d
    · subst r; obtain ⟨rfl,rfl,rfl⟩ := d; exact ⟨_,_,_,rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := d; exact ⟨_,_,_,rfl⟩
  · intro k c j p f q _ own d
    rcases owners own with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := d; exact ⟨_,_,rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := d; exact ⟨_,_,rfl⟩
    all_goals exact DataWitness.recFacts.ctorLookup _ _ _ _ _ _ rfl (by assumption) d
  · intro k c j h
    rcases owners h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ⟨_,_,rfl⟩
  · intro r j f k t cv mi rp ik rs item rec
    rcases items item with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    all_goals
      first | change some (ConLeche.ConstantInfo.recInfo accCV 5 4 false [accRule]) = _ at rec
            | change some (ConLeche.ConstantInfo.recInfo classCV 2 2 false [classRule]) = _ at rec
            | change some stringRec = _ at rec
      cases rec
      refine ⟨_,rfl,rfl,rfl,?_⟩
      intro c j cc np nf cf caps own ck fam us xs
      rcases owners own with ⟨hk,rfl,_⟩ | ⟨hk,rfl,_⟩ | ⟨hk,rfl,_⟩ | ⟨hk,rfl,_⟩ <;> try contradiction
      all_goals
        first | change some (ConLeche.ConstantInfo.ctorInfo accCC 2 2 _) = _ at ck
              | change some (ConLeche.ConstantInfo.ctorInfo classCC 0 1 _) = _ at ck
              | change some stringCtor = _ at ck
        cases ck
        have len := congrArg (fun o => (o.map (fun ci => ci.toConstantVal.levelParams.length)).getD 0) fam
        exact len

theorem domainFacts : CoreSoundness.RecursorDomainAgreement source tables names target := by
  constructor
  intro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl rd item own data rec ck sel us args major dom body lvls ar len cl peel head
  rcases items item with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    rcases owners own with ⟨hk,rfl,_⟩ | ⟨hk,rfl,_⟩ | ⟨hk,rfl,_⟩ | ⟨hk,rfl,_⟩ <;> try contradiction
  · obtain ⟨rfl,rfl,rfl⟩ := rd
    obtain ⟨rfl,rfl,rfl⟩ := data
    change some (ConLeche.ConstantInfo.recInfo accCV 5 4 false [accRule]) = _ at rec
    change some (ConLeche.ConstantInfo.ctorInfo accCC 2 2 _) = _ at ck
    cases rec; cases ck; cases sel
    match args,len,us,ar with
    | [a,r,m,h,x],_,[v,u],_ =>
      have ca := cl a (by simp)
      have cr := cl r (by simp)
      change some (ConLeche.Expr.forallE _ _) = some (ConLeche.Expr.forallE dom body) at peel
      obtain ⟨rfl,rfl⟩ := ConLeche.Expr.forallE.inj (Option.some.inj peel)
      cases head
      apply Prod.ext
      · rfl
      change [a,r] = _
      simp [family,apps,b,term,ConLeche.Expr.instantiateLevelParams,ConLeche.Expr.instantiate1,
        AndWitness.unchanged ca,AndWitness.unchanged cr,ConLeche.Expr.getAppArgs]
  · obtain ⟨rfl,rfl,rfl⟩ := rd
    obtain ⟨rfl,rfl,rfl⟩ := data
    change some (ConLeche.ConstantInfo.recInfo classCV 2 2 false [classRule]) = _ at rec
    change some (ConLeche.ConstantInfo.ctorInfo classCC 0 1 _) = _ at ck
    cases rec; cases ck; cases sel
    match args,len with
    | [a,b],_ =>
      change some (ConLeche.Expr.forallE (.const (names.constant 15) []) _) = some (ConLeche.Expr.forallE dom body) at peel
      cases peel; cases head; rfl
  · exact DataWitness.domainFacts.domain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd item own data rec ck sel
      us args major dom body lvls ar len cl peel head

theorem allAgreements : CoreSoundness.Agreements source tables names target := by
  refine ⟨agrees,?_,?_,?_,recFacts,domainFacts,?_,?_,?_⟩
  · constructor
    intro c k np nf q rf d own cd
    rcases owners own with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · rcases d.2.2.2 with h | h <;> cases h.1
    · obtain ⟨rfl,_,_,rfl⟩ := d
      obtain ⟨_,rfl,rfl⟩ := cd
      exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    all_goals exact DataWitness.projectionFacts.tableLookup _ _ _ _ _ _ d own cd
  · intro c k np nf q rf own d cd
    rcases owners own with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · rcases d.2.2.2 with h | h <;> cases h.1
    · obtain ⟨rfl,_,_,rfl⟩ := d
      obtain ⟨_,rfl,rfl⟩ := cd
      intro tbl cv p f T found ck
      change some (ConLeche.ProjTable.mk (names.constant 15) [] 0 (names.constant 16) 1 #[.const ConLeche.natName []]) = _ at found
      change some (ConLeche.ConstantInfo.ctorInfo classCC 0 1 (names.constant 15)) = _ at ck
      cases found; cases ck
      intro i hi us ps x hu hp cx cps a b residual
      obtain rfl : i = 0 := by omega
      obtain rfl : us = [] := List.length_eq_zero_iff.mp hu
      obtain rfl : ps = [] := List.length_eq_zero_iff.mp hp
      cases residual
      exact ConLeche.Expr.instantiateList_eq_self (vs := [x]) (e := .const ConLeche.natName []) rfl
    all_goals exact DataWitness.bodiesAgree _ _ _ _ _ _ own d cd
  · constructor
    intro c np d cv caps found
    by_cases h : c = 15
    · subst c
      change some (ConLeche.ConstantInfo.indInfo _ {eta := true,all := [className],ctors := [className.str "mk"],neverZero := true}) = _ at found
      cases found; rfl
    · exact DataWitness.structureFacts.etaFlag _ _ (by simpa only [tables,ite_eq_right h] using d) _ _ found
  · intro _ _ _ _ _ _ h; cases h
  · constructor <;> rintro _ _ ⟨_,h,_⟩ <;> cases h
  · constructor; intro _ _ _ h; cases h

end VLean.CoreSoundness.DataWitness.Large
