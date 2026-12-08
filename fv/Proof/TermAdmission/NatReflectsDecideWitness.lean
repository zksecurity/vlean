/- The exported statement and projection proof of Decidable.reflects_decide.
   The proof is NatArithmetic expression 703 and LiteralAdmission expression
   1928, after stripping binder names and translating the Decidable slot. -/
import Proof.TermAdmission.DiteWitness

set_option autoImplicit false
namespace VLean.TermAdmission.NatReflectsDecide
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (piDefEq)
open NatAddWitness.PUnitBlock (piAt)

def key : ConLeche.Name := DecidableClass.key.str "reflects_decide"
def proposition := DiteWitness.reflectsType

private abbrev P : Expr := .sort .zero
private abbrev one : Level := .succ .zero
private abbrev B : Expr := .const 15 []
private abbrev D : Expr := .const 162 []
private def q := Expr.fvar 0 P
private def dT := Expr.app D q
private def d := Expr.fvar 1 dT
private def reflects (b p : Expr) := Expr.app (.app (.const 159 []) b) p
private def decideAt (p x : Expr) := Expr.app (.app (.const 165 []) p) x
private def flag := Expr.proj 162 0 d
private def projected := reflects flag q

def proof : Expr := .lam P (.lam (.app D (.bvar 0)) (.proj 162 1 (.bvar 0)))
def point : Point := ⟨182,key,0,proposition,.theoremDecl proof⟩

structure Needs (G : Context) : Prop where
  dec : G.1.constType 162 0 DecidableClass.formerType 0
  decides : G.1.constType 165 0 DecidableClass.projType 0
  reflects : G.1.constType 159 0 (.pi B (.pi P P)) 0

structure Reads (G : Context) : Prop where
  types : Needs G
  dec : DecidableClass.Slots G
  body : G.1.constValue 165 DecidableClass.projValue 0
  plain : G.1.natOpClass 165 = 0
  noElim : G.1.eliminator 165 = false
  reflPlain : G.1.natOpClass 159 = 0
  reflNoElim : G.1.eliminator 159 = false

theorem formed {G : Context} (s : Needs G) : HasSort G proposition .zero := by
  have pq : Core.Check G.1 G.2 q P := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have pd : Core.Check G.1 G.2 d dT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have td : Core.Check G.1 G.2 dT (.sort one) :=
    appCheck (Γ := G) (B := .sort one) (fixedConst s.dec rfl rfl rfl) pq rfl (by decide) ⟨rfl,rfl⟩
  have pr := appCheck (Γ := G) (B := .pi (.app (.const 162 []) (.bvar 0)) B)
    (fixedConst s.decides rfl rfl rfl) pq rfl (by decide) ⟨rfl,rfl⟩
  have atD := appCheck (Γ := G) (B := B) pr pd rfl (by decide) ⟨rfl,rfl⟩
  have rf := appCheck (Γ := G) (B := .pi P P) (fixedConst s.reflects rfl rfl rfl) atD
    rfl (by decide) ⟨rfl,rfl⟩
  have result := appCheck (Γ := G) (B := P) rf pq rfl (by decide) ⟨rfl,rfl⟩
  have inner := piAt (Γ := G) (d := 1) td result (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) inner
    (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem inferDec {G : Context} (s : Reads G) : Core.Infer G.1 G.2 dT (.sort one) := by
  have f : Core.Infer G.1 G.2 D DecidableClass.formerType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.dec.former (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  exact appInfer (Γ := G) (x := q) (A := P) (B := .sort one) f rfl (by decide) ⟨rfl,rfl⟩

private theorem projection {G : Context} (s : Reads G) :
    Core.Check G.1 G.2 (.proj 162 1 d) projected := by
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨dT,dT,DecidableClass.ctorType,DecidableClass.ctorType,163,2,0,0,
    [],[q],[],[flag],s.dec.universes.symm,by decide,s.dec.parent,IotaWitness.spine 162 [] [q],
    rfl,.linsts_skip _ _ rfl rfl,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,s.dec.data,
    s.dec.fields,s.dec.ctor,?_,rfl,DecidableClass.formerType,0,1,one,s.dec.former,
    .inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_nil _),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data projected dT
  · exact ⟨_,one,inferDec s,.inl rfl,rfl⟩
  · refine .proj_cursor_field [q] B (.pi (reflects (.bvar 0) q) dT) _
      (.proj_cursor_param [] q P _ _ .proj_cursor_nil (by decide)
        (plugCorrect [q] rfl _ 0 (by decide))) (by decide) (fun h => nomatch h) ?_
    exact plugCorrect [flag] rfl _ 0 (by decide)

private theorem redFlag {G : Context} (s : Reads G) : Core.Red G.1 G.2 (decideAt q d) flag := by
  have delta : Core.Red G.1 G.2 (.const 165 []) DecidableClass.projValue :=
    baseFull (.red_delta 165 0 0 [] _ DecidableClass.projType _ rfl s.plain s.noElim s.body
      s.types.decides (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have liftQ := baseFull (.red_app _ _ q delta ⟨rfl,rfl⟩)
  have liftD := baseFull (.red_app _ _ d liftQ ⟨rfl,rfl⟩)
  exact baseFull (.red_trans _ _ _ liftD (Recursive.betaChainRow (k := 1) rfl rfl) ⟨rfl,rfl⟩)

private theorem reflConv {G : Context} (s : Reads G) :
    Core.DefEq G.1 G.2 projected (reflects (decideAt q d) q) true := by
  have normalD : Recursive.Normal (Recursive.Full G.1 G.2) d 1 :=
    baseFull (.normal_shape _ _ (.inl rfl) (.shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial))
  have normalFlag : Recursive.Normal (Recursive.Full G.1 G.2) flag 1 :=
    baseFull (.normal_proj _ d d 162 0 [] []
      (.spine_head _ (fun _ _ h => nomatch h)) normalD
      (.spine_head _ (fun _ _ h => nomatch h)) trivial)
  have same : Core.DefEq G.1 G.2 flag flag true :=
    baseFull (.defeq_proj _ _ _ _ true true (fun h => (h rfl).elim) normalFlag normalFlag ⟨rfl,rfl,.inr rfl⟩)
  have eqFlag : Core.DefEq G.1 G.2 (decideAt q d) flag true :=
    baseFull (.defeq_red _ _ _ true true true (redFlag s) (fun _ => same) (fun h => nomatch h)
      (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)
  have eqFlag' : Core.DefEq G.1 G.2 flag (decideAt q d) true :=
    baseFull (.defeq_symm _ _ true true eqFlag ⟨rfl,rfl,.inr rfl⟩)
  have shape (args : List Expr) : Core.Shape G.1 (apps (.const 159 []) args) :=
    .shape_const _ 159 [] args (IotaWitness.spine 159 [] args) s.reflNoElim
      (fun h => (h s.reflPlain).elim) (fun h => by rw [s.reflPlain] at h; cases h)
  have head : Core.DefEq G.1 G.2 (.app (.const 159 []) flag) (.app (.const 159 []) (decideAt q d)) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim) (fun _ => eqFlag')
      (shape [flag]) (shape [decideAt q d]) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_app _ q _ q true true (fun _ => head) (fun h => (h rfl).elim)
    (shape [flag,q]) (shape [decideAt q d,q]) ⟨rfl,rfl,.inr rfl⟩)

private def inferred : Expr :=
  .pi P (.pi (.app D (.bvar 0)) (reflects (.proj 162 0 (.bvar 0)) (.bvar 1)))

private theorem checked {G : Context} (s : Reads G) : Core.Check G.1 G.2 proof inferred := by
  have dt : Core.Check G.1 G.2 dT (.sort one) :=
    appCheck (Γ := G) (A := P) (B := .sort one) (fixedConst s.types.dec rfl rfl rfl)
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have inner := EqualityElimination.lamCheck (Γ := G) (D := dT) (d := 1)
    (b := .proj 162 1 (.bvar 0)) (T := projected) dt (projection s)
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,projected,reflects,flag,d,q]) (by decide)
  exact EqualityElimination.lamCheck (Γ := G) (D := P) (d := 0)
    (b := .lam (.app D (.bvar 0)) (.proj 162 1 (.bvar 0)))
    (T := .pi dT (reflects (.proj 162 0 (.bvar 0)) q))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,dT,reflects,q]) (by decide)

private theorem converts {G : Context} (s : Reads G) : Converts G inferred proposition := by
  refine .inr (piDefEq (A := P) (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl ?_)
  exact piDefEq (A := dT) (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl (reflConv s)

theorem step {G : Context} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G 182)
    (matchAuth : auth point) : PointStep auth G point (publishPoint G point) := by
  refine .admit fresh matchAuth ⟨rfl,rfl,by decide⟩ .zero (formed s.types) ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,inferred,checked s,converts s⟩

end VLean.TermAdmission.NatReflectsDecide
