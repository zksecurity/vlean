/- The Boolean reflection matcher used by Decidable. Its two minors take
   the same proposition, but are checked at distinct motives. -/
import Proof.TermAdmission.NatWitnessBoolCases
import Proof.TermAdmission.NatAddWitnessPrefix

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatReflectsMatch
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open BoolWitness (choice left right)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)

def reflectsName : ConLeche.Name := ConLeche.boolName.str "Reflects"

private abbrev u : Level := .param 0
private abbrev one : Level := .succ .zero
private abbrev P : Expr := .sort .zero
private abbrev U : Expr := .sort u
private def moTy : Expr := .pi choice (.pi P U)
private def mo : Expr := .fvar 0 moTy
private def b : Expr := .fvar 1 choice
private def p : Expr := .fvar 2 P
private def minor (x : Expr) : Expr := .pi P (apps mo [x,.bvar 0])
private def l : Expr := .fvar 3 (minor left)
private def r : Expr := .fvar 4 (minor right)
private def sl : Expr := .lam choice (apps mo [.bvar 0,p])

def matchTypeAt (v : Level) : Expr :=
  .pi (.pi choice (.pi P (.sort v))) (.pi choice (.pi P
    (.pi (.pi P (apps (.bvar 3) [left,.bvar 0]))
      (.pi (.pi P (apps (.bvar 4) [right,.bvar 0])) (apps (.bvar 4) [.bvar 3,.bvar 2])))))
def matchType : Expr := matchTypeAt u
def matchValueAt (v : Level) : Expr :=
  .lam (.pi choice (.pi P (.sort v))) (.lam choice (.lam P
    (.lam (.pi P (apps (.bvar 3) [left,.bvar 0]))
      (.lam (.pi P (apps (.bvar 4) [right,.bvar 0]))
        (apps (.const 157 [v]) [.lam choice (apps (.bvar 5) [.bvar 0,.bvar 3]),.bvar 3,
          .app (.bvar 1) (.bvar 2),.app (.bvar 0) (.bvar 2)])))))
def matchValue : Expr := matchValueAt u
def point : Point := ⟨158,reflectsName.str "match_1",1,matchType,.definition matchValue⟩

private theorem typeP (G : Context) : Core.Check G.1 G.2 P (.sort one) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem typeMo {G : Context} (s : NatBoolCases.Slots G) :
    Core.Check G.1 G.2 moTy (.sort (.max one (.succ u))) :=
  piCheck (Γ := G) (B := .pi P U) (NatBoolCases.BoolType G s)
    (piCheck (Γ := G) (B := U) (typeP G) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl)
    (.limax_pos _ _ _ rfl (.lmax_absorb_r _ _ _ (.inl rfl))) rfl

private theorem moAt {G : Context} {x y : Expr}
    (cx : Core.Check G.1 G.2 x choice) (cy : Core.Check G.1 G.2 y P)
    (clx : x.lbr = 0) (cly : y.lbr = 0) : Core.Check G.1 G.2 (apps mo [x,y]) U :=
  appCheck (Γ := G) (B := U)
    (appCheck (Γ := G) (B := .pi P U) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) cx
      clx (by decide) ⟨by simp [Expr.lbr,mo,clx],rfl⟩)
    cy cly (by decide) ⟨by simp [Expr.lbr,mo,clx,cly],rfl⟩

private theorem minorTypes {G : Context} (s : NatBoolCases.Slots G) :
    Core.Check G.1 G.2 (minor left) U ∧ Core.Check G.1 G.2 (minor right) U := by
  constructor
  · exact piCheck (Γ := G) (B := apps mo [left,.bvar 0]) (typeP G)
      (moAt (fixedConst s.low rfl rfl rfl) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl rfl)
      (.limax_one_l _ rfl) rfl
  · exact piCheck (Γ := G) (B := apps mo [right,.bvar 0]) (typeP G)
      (moAt (fixedConst s.high rfl rfl rfl) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl rfl)
      (.limax_one_l _ rfl) rfl

theorem formed {G : Context} (s : NatBoolCases.Slots G) : ∃ k, HasSort G matchType k := by
  obtain ⟨tyL,tyR⟩ := minorTypes s
  have last : Core.Check G.1 G.2 (apps mo [b,p]) U :=
    moAt (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl rfl
  have hr := piAt (Γ := G) (d := 4) tyR last (.limax_same u) (by decide) (by decide) rfl rfl
  have hl := piAt (Γ := G) (d := 3) tyL hr (.limax_same u) (by decide) (by decide) rfl rfl
  have hp := piAt (Γ := G) (d := 2) (typeP G) hl (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have hb := piAt (Γ := G) (d := 1) (NatBoolCases.BoolType G s) hp (.limax_one_l _ rfl)
    (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (typeMo s) hb
    (k := .imax (.max one (.succ u)) u) (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

local macro "levelsReflects" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param)

private theorem casesLevels : LInstS NatBoolCases.casesType [u] NatBoolCases.casesType := by
  levelsReflects

theorem levelsOne : LInstS matchType [one] (matchTypeAt one) := by
  levelsReflects

theorem valueLevelsOne : LInstS matchValue [one] (matchValueAt one) := by
  levelsReflects

private theorem typedSlice {G : Context} (s : NatBoolCases.Slots G) :
    Core.Check G.1 G.2 sl (.pi choice U) :=
  lamCheck (Γ := G) (d := 5) (D := choice) (b := apps mo [.bvar 0,p])
    (NatBoolCases.BoolType G s)
    (moAt (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl rfl)
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees]) (by decide)

private abbrev tail (x : Expr) := apps mo [x,p]
private theorem fromSlice {G : Context} {x : Expr} (cl : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app sl x) (tail x) true := by
  have beta : Core.Red G.1 G.2 (.app sl x) (tail x) :=
    Core.Recursive.beta cl (a := choice) (b := apps mo [.bvar 0,p]) (by decide)
      ⟨by simp [sl,apps,Expr.lbr,choice,mo,p,cl], by simp [apps,Core.Recursive.openOne,Expr.lbr,mo,p,cl]⟩
  exact baseFull (.defeq_red _ _ _ true true false beta (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [x,p]
      (.spine_app _ _ _ [x] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
    ⟨by simp [sl,apps,Expr.lbr,choice,mo,p,cl],by simp [apps,Expr.lbr,mo,p,cl],.inr rfl⟩)

private theorem toSlice {G : Context} {x : Expr} (cl : x.lbr = 0) :
    Core.DefEq G.1 G.2 (tail x) (.app sl x) true :=
  baseFull (.defeq_symm _ _ true true (fromSlice cl)
    ⟨by simp [apps,Expr.lbr,mo,p,cl],by simp [sl,apps,Expr.lbr,choice,mo,p,cl],.inr rfl⟩)

private def inferred : Expr :=
  .pi moTy (.pi choice (.pi P
    (.pi (.pi P (apps (.bvar 3) [left,.bvar 0]))
      (.pi (.pi P (apps (.bvar 4) [right,.bvar 0]))
        (.app (.lam choice (apps (.bvar 5) [.bvar 0,.bvar 3])) (.bvar 3))))))

private theorem lamBind {G : Context} {d : Nat} {D body T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 body T)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 body) = body)
    (fresh : (Expr.lam D (Example.bind d 0 body)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 body)) (.pi D (Example.bind d 0 T)))
    (scope : agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 body)) (.pi D (Example.bind d 0 T)) :=
  lamCheck (b := Example.bind d 0 body) dom (by rw [opened]; exact val) fresh closed scope small

theorem checked {G : Context} (s : NatBoolCases.Slots G)
    (cases : G.1.constType 157 1 NatBoolCases.casesType 0) :
    Core.Check G.1 G.2 matchValue inferred := by
  have hd : Core.Check G.1 G.2 (.const 157 [u]) NatBoolCases.casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl cases casesLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi choice (.pi (.app (.bvar 1) left)
    (.pi (.app (.bvar 2) right) (.app (.bvar 3) (.bvar 2))))) hd (typedSlice s) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (B := .pi (.app sl left) (.pi (.app sl right)
    (.app sl (.bvar 2)))) f (baseFull (.check_fvar 1 choice ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have hp : Core.Check G.1 G.2 p P := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have cl := appCheck (Γ := G) (B := apps mo [left,.bvar 0])
    (baseFull (.check_fvar 3 (minor left) ⟨rfl,rfl⟩)) hp rfl (by decide) ⟨rfl,rfl⟩
  have cr := appCheck (Γ := G) (B := apps mo [right,.bvar 0])
    (baseFull (.check_fvar 4 (minor right) ⟨rfl,rfl⟩)) hp rfl (by decide) ⟨rfl,rfl⟩
  have h := appCheckC (Γ := G) (B := .pi (.app sl right) (.app sl b))
    g cl (fun _ => toSlice rfl) rfl (by decide) ⟨rfl,rfl⟩
  have body : Core.Check G.1 G.2 (apps (.const 157 [u]) [sl,b,.app l p,.app r p]) (.app sl b) :=
    appCheckC (Γ := G) (B := .app sl b) h cr (fun _ => toSlice rfl) rfl (by decide) ⟨rfl,rfl⟩
  obtain ⟨tyL,tyR⟩ := minorTypes s
  have hR := lamBind (d := 4) tyR body rfl (by decide) ⟨rfl,rfl⟩ (by simp [agrees,sl,apps,mo,b,p,choice,left,right,moTy]) (by decide)
  have hL := lamBind (d := 3) tyL hR rfl (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,minor,sl,apps,mo,b,p,choice,left,right,moTy]) (by decide)
  have hP := lamBind (d := 2) (typeP G) hL rfl (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,minor,sl,apps,mo,b,p,choice,left,right,moTy]) (by decide)
  have hB := lamBind (d := 1) (NatBoolCases.BoolType G s) hP rfl (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,minor,sl,apps,mo,b,p,choice,left,right,moTy]) (by decide)
  exact lamBind (d := 0) (typeMo s) hB rfl (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,minor,sl,apps,mo,b,p,choice,left,right,moTy]) (by decide)

private theorem converts (G : Context) : Converts G inferred matchType := by
  apply Or.inr
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact fromSlice rfl

theorem step {G : Context} {prior : List Declaration} (s : NatBoolCases.Slots G)
    (cases : G.1.constType 157 1 NatBoolCases.casesType 0) (fresh : Fresh G 158) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  obtain ⟨k,formed⟩ := formed s
  refine .admit fresh (fun h => ((by decide : point.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ bad => nomatch bad)
  intro body h
  obtain rfl : matchValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s cases,converts G⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 15 => some ConLeche.boolName
  | 16 => some ConLeche.boolFalseName
  | 17 => some ConLeche.boolTrueName
  | 157 => some (ConLeche.boolName.str "casesOn")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

end VLean.TermAdmission.NatReflectsMatch
