/- The first shared definition of the source Nat.add witness. The point
uses the actual exported Nat.below expression and the admitted natural,
PUnit and PProd declarations, not an axiom with the same type. -/
import Proof.TermAdmission.NaturalLiteralExample
import Proof.TermAdmission.StructuralFamilyShape
import Proof.TermAdmission.EqualityElimination

set_option autoImplicit false
namespace VLean.TermAdmission.NatAddBelow
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N Z S L U recType zType sType)
open NaturalLiteral (recLevelsAt instRecTypeAt instMotiveAt levelAt)

def resultLevel : Level := .max L U
def carrier : Expr := .sort resultLevel
def motiveTy : Expr := .pi N (.sort U)
def motive : Expr := .lam N carrier
def punit : Expr := .const 4 [resultLevel]
def pprod : Expr := .const 7 [U,resultLevel]
def branch : Expr :=
  .lam N (.lam carrier (.app (.app pprod (.app (.bvar 3) (.bvar 1))) (.bvar 0)))

def body : Expr := .lam motiveTy (.lam N
  (.app (.app (.app (.app (.const 3 [.succ resultLevel]) motive) punit) branch) (.bvar 0)))
def declType : Expr := .pi motiveTy (.pi N carrier)
def point : Point := ⟨10,.str ConLeche.natName "below",1,declType,.definition body⟩

/-- Lookups supplied by the actual history prefix. -/
structure Slots (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort L) 0
  recursor : G.1.constType 3 1 recType 0
  punit : G.1.constType 4 1 (.sort U) 0
  pprod : G.1.constType 7 2 StructuralShape.pprodFormer 0

private theorem typeNat {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 N (.sort L) :=
  baseFull (.check_const 0 0 0 [] _ _ rfl s.nat (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

private theorem sortAt {G : Context} (u : Level) : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

private theorem typeMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 motiveTy (.sort (.max L (.succ U))) :=
  piCheck (Γ := G) (A := N) (B := .sort U) (typeNat s) (sortAt U) (by familyImaxFact) rfl

theorem formed {G : Context} (s : Slots G) : ∃ u, HasSort G declType u := by
  have inside := piCheck (Γ := G) (A := N) (B := carrier) (typeNat s) (sortAt resultLevel)
      (w := .max L (.succ resultLevel)) (by familyImaxFact) rfl
  refine ⟨_,_,piCheck (Γ := G) (A := motiveTy) (B := .pi N carrier) (typeMotive s) inside
    (w := .max (.max L (.succ U)) (.max L (.succ resultLevel))) (by familyImaxFact) rfl,.inl rfl⟩

private theorem typePUnit {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 punit carrier :=
  baseFull (.check_const 4 1 0 _ _ _ rfl s.punit (.linsts_sort _ _ _ rfl (levelAt _)) ⟨rfl,rfl⟩)

private theorem pprodLevels :
    LInstS StructuralShape.pprodFormer [U,resultLevel] (.pi (.sort U) (.pi carrier carrier)) := by
  unfold StructuralShape.pprodFormer
  have a : LInstLS (.param 0) [U,resultLevel] U := .linstls_param 0 _ _ (.lget_prev [_] _ _ _ (by decide)
    (.lget_last [] _ _ rfl))
  have b : LInstLS (.param 1) [U,resultLevel] resultLevel := .linstls_param 1 _ _ (.lget_last [_] _ _ rfl)
  have out : LInstLS (.max (.max L (.param 0)) (.param 1)) [U,resultLevel] resultLevel :=
    .linstls_max _ _ _ _ _ _ (by decide)
      (.linstls_max _ _ _ _ _ _ (by decide) (.linstls_skip _ _ rfl) a (by familyMaxFact))
      b (.lmax_same _)
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl a)
    (.linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl b) (.linsts_sort _ _ _ rfl out))

private theorem typePProd {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 pprod (.pi (.sort U) (.pi carrier carrier)) :=
  baseFull (.check_const 7 2 0 _ _ _ rfl s.pprod pprodLevels ⟨rfl,rfl⟩)

private theorem typeFixedMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 motive (instMotiveAt (.succ resultLevel)) := by
  exact EqualityElimination.lamCheck (Γ := G) (d := 0) (D := N) (b := carrier)
    (typeNat s) (sortAt resultLevel) (by decide) ⟨rfl,rfl⟩ trivial (by decide)

private theorem toCarrier {G : Context} {x : Expr} (hx : x.lbr = 0) (mode : Bool) :
    Core.DefEq G.1 G.2 (.app motive x) carrier mode := by
  have reduction : Core.Red G.1 G.2 (.app motive x) carrier :=
    Recursive.beta hx (b := carrier) (by decide) ⟨hx,rfl⟩
  exact baseFull (.defeq_red _ _ _ mode mode false reduction (fun _ => by contradiction) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨hx,rfl,by cases mode <;> simp⟩)

private theorem fromCarrier {G : Context} {x : Expr} (hx : x.lbr = 0) :
    Core.DefEq G.1 G.2 carrier (.app motive x) true :=
  baseFull (.defeq_symm _ _ true true (toCarrier hx true) ⟨rfl,hx,.inr rfl⟩)

private theorem branchConversion {G : Context} :
    Core.DefEq G.1 G.2 (.pi N (.pi carrier carrier))
      (.pi N (.pi (.app motive (.bvar 0)) (.app motive (.app S (.bvar 1))))) true := by
  let k := Expr.fvar 0 N
  have inner : Core.DefEq G.1 G.2 (.pi carrier carrier)
      (.pi (.app motive k) (.app motive (.app S k))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 1 true true (fun _ => fromCarrier rfl) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => fromCarrier rfl) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_pi _ _ _ _ _ _ 0 true true (fun h => (h rfl).elim) (by decide) (by decide)
    (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
    (fun _ => inner) ⟨rfl,rfl,.inr rfl⟩)

private theorem checkBranch {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (plug [.fvar 1 N,.fvar 0 motiveTy] 0 branch) (.pi N (.pi carrier carrier)) := by
  let p := Expr.fvar 0 motiveTy
  let k := Expr.fvar 2 N
  let h := Expr.fvar 3 carrier
  have checkF : Core.Check G.1 G.2 (.app p k) (.sort U) :=
    appCheck (Γ := G) (B := .sort U) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have checkProduct : Core.Check G.1 G.2 (.app (.app pprod (.app p k)) h) carrier :=
    appCheck (Γ := G) (B := carrier)
      (appCheck (Γ := G) (B := .pi carrier carrier) (typePProd s) checkF rfl (by decide) ⟨rfl,rfl⟩)
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have inner : Core.Check G.1 G.2 (.lam carrier (.app (.app pprod (.app p k)) (.bvar 0)))
      (.pi carrier carrier) :=
    EqualityElimination.lamCheck (Γ := G) (d := 3) (D := carrier) (T := carrier)
      (b := .app (.app pprod (.app p k)) (.bvar 0))
      (sortAt resultLevel) checkProduct (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact EqualityElimination.lamCheck (Γ := G) (d := 2) (D := N) (T := .pi carrier carrier)
    (b := .lam carrier (.app (.app pprod (.app p (.bvar 1))) (.bvar 0)))
    (typeNat s) inner (by decide) ⟨rfl,rfl⟩ (by simp [agrees,carrier]) (by decide)

private theorem applyMinor {G : Context} {f x A A' B : Expr} (fn : Core.Check G.1 G.2 f (.pi A B))
    (typed : Core.Check G.1 G.2 x A') (conv : Core.DefEq G.1 G.2 A' A true)
    (inst : Inst B [x] 0 B) (cl : closedPair (.app f x) B) :
    Core.Check G.1 G.2 (.app f x) B :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inl rfl) typed (fun _ => conv) inst cl)

theorem checkedBody {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 body (.pi motiveTy (.pi N (.app motive (.bvar 0)))) := by
  let recExpr := Expr.const 3 [.succ resultLevel]
  let motiveParam := Expr.fvar 0 motiveTy
  let major := Expr.fvar 1 N
  let minor := plug [major,motiveParam] 0 branch
  have hc : Core.Check G.1 G.2 recExpr (instRecTypeAt (.succ resultLevel)) :=
    baseFull (.check_const 3 1 0 _ _ _ rfl s.recursor (recLevelsAt _) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi zType (.pi sType (.pi N (.app (.bvar 3) (.bvar 0)))))
    hc (typeFixedMotive s) rfl (by decide) ⟨rfl,rfl⟩
  have g : Core.Check G.1 G.2 (.app (.app recExpr motive) punit)
      (.pi (.pi N (.pi (.app motive (.bvar 0)) (.app motive (.app S (.bvar 1)))))
        (.pi N (.app motive (.bvar 0)))) :=
    applyMinor f (typePUnit s) (fromCarrier rfl) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  have j : Core.Check G.1 G.2 (.app (.app (.app recExpr motive) punit) minor)
      (.pi N (.app motive (.bvar 0))) :=
    applyMinor g (checkBranch s) branchConversion (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  have k : Core.Check G.1 G.2 (.app (.app (.app (.app recExpr motive) punit) minor) major) (.app motive major) :=
    appCheck (Γ := G) (B := .app motive (.bvar 0)) j
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have inner : Core.Check G.1 G.2 (plug [motiveParam] 0 (Expr.lam N
    (.app (.app (.app (.app recExpr motive) punit) branch) (.bvar 0)))) (.pi N (.app motive (.bvar 0))) :=
    EqualityElimination.lamCheck (Γ := G) (d := 1) (D := N)
      (b := .app (.app (.app (.app recExpr motive) punit) (plug [motiveParam] 1 branch)) (.bvar 0))
      (T := .app motive major) (typeNat s) k (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,motive,carrier,major,N]) (by decide)
  exact EqualityElimination.lamCheck (Γ := G) (d := 0) (D := motiveTy)
    (b := .lam N (.app (.app (.app (.app recExpr motive) punit) branch) (.bvar 0)))
    (T := .pi N (.app motive (.bvar 0))) (typeMotive s) inner (by decide) ⟨rfl,rfl⟩ (by simp [agrees,motive,carrier,N]) (by decide)

theorem typeConversion {G : Context} :
    Converts G (.pi motiveTy (.pi N (.app motive (.bvar 0)))) declType := by
  have inside : Core.DefEq G.1 G.2 (.pi N (.app motive (.bvar 0))) (.pi N carrier) false :=
    baseFull (.defeq_pi _ _ _ _ _ _ 0 false false (fun h => (h rfl).elim) (by decide) (by decide)
      (plugCorrect _ rfl _ 0 (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => toCarrier rfl false) ⟨rfl,rfl,.inl rfl⟩)
  exact .inr (baseFull (.defeq_pi _ _ _ _ _ _ 0 false false (fun h => (h rfl).elim) (by decide) (by decide)
    (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
    (fun _ => inside) ⟨rfl,rfl,.inl rfl⟩))

theorem step {G : Context} (s : Slots G) {prior : List Declaration} (fresh : Fresh G point.index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  obtain ⟨u,ht⟩ := formed s
  refine .admit fresh (fun h => ((by decide : point.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ u ht ?_ ?_
  · intro w e
    have same : body = w := Option.some.inj e
    subst w
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkedBody s,typeConversion⟩
  · intro _ h
    contradiction

private def canonicalKeys : Reserved.History
  | 0 => some ConLeche.natName
  | 3 => some (ConLeche.natName.str "rec")
  | 4 => some (.str .anonymous "PUnit")
  | 7 => some (.str .anonymous "PProd")
  | _ => none

/-- The witness body is the exact exported identity at its allocated slots. -/
theorem authenticates {h : Reserved.History} (n : h 0 = canonicalKeys 0)
    (r : h 3 = canonicalKeys 3) (p : h 4 = canonicalKeys 4) (q : h 7 = canonicalKeys 7) :
    Reserved.pointMatches h point = true := by
  have ref : Reserved.pointMatches canonicalKeys point = true := by decide
  have namedTypes (ps : List ConLeche.Name) :
      Reserved.namedTerm h ps declType = Reserved.namedTerm canonicalKeys ps declType := by
    simp [Reserved.namedTerm,declType,motiveTy,N,carrier,resultLevel,U,L,term,level,n]
  have namedBody (ps : List ConLeche.Name) :
      Reserved.namedTerm h ps body = Reserved.namedTerm canonicalKeys ps body := by
    simp [Reserved.namedTerm,body,motiveTy,N,motive,branch,punit,pprod,carrier,resultLevel,U,L,term,level,n,r,p,q]
  have noRecord : Reserved.record (ConLeche.natName.str "below") = none := by decide
  obtain ⟨cv,rhs,stored⟩ : ∃ cv rhs,
      Reserved.NatData.points.lookup (ConLeche.natName.str "below") = some (.definitionRecord cv rhs) :=
    ⟨_,_,rfl⟩
  have matcher (keys : Reserved.History) : Reserved.pointMatches keys point =
      (Reserved.matchesType keys ⟨point.index,point.name,declType⟩ point.universes cv &&
        Reserved.namedTerm keys cv.levelParams body == rhs) := by
    simp only [Reserved.pointMatches,noRecord,Reserved.arithmeticPointMatches,stored,point,Reserved.matchesType]
  rw [matcher,Reserved.matchesType,namedTypes,namedBody,← Reserved.matchesType,← matcher]
  exact ref

end VLean.TermAdmission.NatAddBelow
