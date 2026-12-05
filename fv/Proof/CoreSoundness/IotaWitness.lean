import Proof.CoreSoundness.FamilyInduction
import Spec.CoreSoundness.Agreements.Recursor
import Proof.CoreSoundness.LiteralWitness

set_option autoImplicit false
namespace VLean.CoreSoundness.IotaWitness
open VLean.Core

private def nat := Expr.const 0 []
private def z := Expr.const 1 []
private def motiveTy (u : Level) := Expr.pi nat (.sort u)
private def zTy := Expr.app (.bvar 0) z
private def sTy := Expr.pi nat (.pi (.app (.bvar 2) (.bvar 0))
  (.app (.bvar 3) (.app (.const 2 []) (.bvar 1))))
def rt := Expr.pi (motiveTy (.param 0)) (.pi zTy (.pi sTy (.pi nat (.app (.bvar 3) (.bvar 0)))))
def rhs (u : Level) := Expr.lam (motiveTy u) (.lam zTy (.lam sTy (.bvar 1)))
def u := Level.succ .zero
def args := [Expr.lam nat nat,z,Expr.lam nat (.lam nat (.bvar 0))]

def names : Names := ⟨fun c => match c with
  | 0 => ConLeche.natName | 1 => ConLeche.natZeroName | 2 => ConLeche.natSuccName
  | _ => ConLeche.natName.str "rec", fun i => .num .anonymous i⟩

def source : Environment := { Examples.natEnv with
  kind := fun c => if c = 1 then .ctorSlot else if c = 3 then .recursorSlot else .other
  natAddress := fun _ => false
  recData := fun r p i q => r = 3 ∧ p = 3 ∧ i = 0 ∧ q = 2
  constType := fun c ar t p => p = 2 ∧ ((c = 3 ∧ ar = 1 ∧ t = rt) ∨
    (c = 0 ∧ ar = 0 ∧ t = Examples.typeSort)) }

def ds : RecursorRows.Declarations where
  universeCount c := if c = 3 then 1 else 0
  ctorOf k c j := k = 1 ∧ c = 0 ∧ j = 0
  ctorData k np nf q := k = 1 ∧ np = 0 ∧ nf = 0 ∧ q = 2
  indData c np ni nc rf := c = 0 ∧ np = 0 ∧ ni = 0 ∧ nc = 2 ∧ rf = 1
  exprPrivate _ := false
  isInd c := c == 0
  recK _ _ _ := False
  recItem r j f k body := r = 3 ∧ j = 0 ∧ f = 0 ∧ k = 1 ∧ body = rhs (.param 0)

theorem agrees : EnvironmentAgreement source names LiteralWitness.target := by
  constructor
  · intro _ _ _ k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨h,_⟩; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨ConLeche.natRecA,rfl,rfl,by decide,rfl⟩
    · exact ⟨ConLeche.natI,rfl,rfl,.nil,rfl⟩
  · intro _ _ _ _ _ _ h; contradiction

theorem recFacts : RecursorAgreement source ds names LiteralWitness.target := by
  constructor
  · rintro _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨_,_,_,rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩
    exact ⟨_,_,rfl⟩
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro _ _ _ _ _ cv mi rp ik rs ⟨rfl,rfl,rfl,rfl,rfl⟩ found
    change some ConLeche.natRecA = _ at found
    cases found
    refine ⟨_,rfl,rfl,rfl,?_⟩
    rintro _ _ cc np nf cf caps ⟨_,rfl,rfl⟩ ck fam us xs
    change some ConLeche.natZeroA = _ at ck
    change some ConLeche.natI = _ at fam
    cases ck; cases fam; rfl

def row : RecursorRows.Row :=
  ⟨3,1,2,0,[u],[],args,[],[],z,z,[],[],rhs (.param 0),rhs u⟩

theorem spine (c : Nat) (us : List Level) (xs : List Expr) :
      Spine (xs.foldl Expr.app (.const c us)) (.const c us) xs := by
    have push {f h : Expr} {ys : List Expr} (head : Spine f h ys) (as : List Expr) :
        Spine (as.foldl Expr.app f) h (ys ++ as) := by
      induction as generalizing f ys with
      | nil => simpa using head
      | cons x xs ih => simpa using ih (.spine_app f x h ys head)
    exact push (.spine_head (.const c us) (fun _ _ h => nomatch h)) xs

theorem fires : IotaReduction source ds ((args ++ [z]).foldl Expr.app (.const 3 [u]))
    (args.foldl Expr.app (rhs u)) := by
  apply IotaReduction.red_iota _ _ row
  · exact ⟨rfl,rfl,spine _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact spine 1 [] []
  · refine ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    exact .linsts_lam _ _ _ _ _ rfl (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
      (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ 0 rfl)))) (.linsts_skip _ _ rfl rfl)
  · refine ⟨0,0,2,0,2,0,rt,.app (.bvar 3) (.bvar 0),Examples.typeSort,u,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
      ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,?_,⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩,.pi_tail_nil _,.lp_succ _⟩
    exact .pi_tail_step _ _ _ 3 (.pi_tail_step _ _ _ 2 (.pi_tail_step _ _ _ 1
      (.pi_tail_step _ _ _ 0 (.pi_tail_nil _))))
  · exact ⟨rfl,rfl⟩

def buses : RecursorRows.Buses where
  red := Red source
  infer := Infer source
  eq := DefEq source
  stuck := Stuck source
  natSafe := NatSafe source
  etaMajor _ _ := False
  stringExpansion := StringExpansion source

theorem stuck : RecursorRows.GuardAt source ds buses .many
    ((args ++ [Expr.fvar 0 nat]).foldl Expr.app (.const 3 [u])) true := by
  let x := Expr.fvar 0 nat
  exact .stuck_rec _ x x nat 3 0 0 0 2 1
    ⟨rfl,[u],_,args,[],[],2,spine _ _ _,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,.inl rfl⟩
    (.stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h)))
    ⟨nat,[],[],.infer_fvar _ _ ⟨rfl,rfl⟩,.inl rfl,spine 0 [] [],rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
    (by decide)

-- Exercise the guarded successor branch at Nat.succ x for an open x : Nat.
def rhsSucc (u : Level) := Expr.lam (motiveTy u) (.lam zTy (.lam sTy (.lam nat
  (.app (.app (.bvar 1) (.bvar 0))
    ([Expr.bvar 3,.bvar 2,.bvar 1,.bvar 0].foldl Expr.app (.const 3 [u]))))))

def succSource : Environment := { source with
  natOpClass := fun k => if k = 2 then 15 else 0
  kind := fun c => if c = 2 then .ctorSlot else source.kind c }

def succDS : RecursorRows.Declarations := { ds with
  ctorOf := fun k c j => k = 2 ∧ c = 0 ∧ j = 1
  ctorData := fun k np nf q => k = 2 ∧ np = 0 ∧ nf = 1 ∧ q = 2
  recItem := fun r j f k body => r = 3 ∧ j = 1 ∧ f = 1 ∧ k = 2 ∧ body = rhsSucc (.param 0) }

theorem succAgrees : EnvironmentAgreement succSource names LiteralWitness.target := by
  constructor
  · intro c _ _ k cls lo hi
    change (if c = 2 then 15 else 0) = k at cls
    split at cls <;> omega
  · exact agrees.boolCtorLookup
  · exact agrees.natCtorLookup
  · exact agrees.stringLookup
  · exact agrees.stringHead
  · exact agrees.natLookup
  · exact agrees.typeLookup
  · intro _ _ _ _ _ _ h; contradiction

theorem succFacts : RecursorAgreement succSource succDS names LiteralWitness.target := by
  constructor
  · rintro _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩; exact ⟨_,_,_,rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro _ _ _ _ _ cv mi rp ik rs ⟨rfl,rfl,rfl,rfl,rfl⟩ found
    change some ConLeche.natRecA = _ at found
    cases found
    refine ⟨_,rfl,rfl,rfl,?_⟩
    rintro _ _ cc np nf cf caps ⟨_,rfl,rfl⟩ ck fam us xs
    change some ConLeche.natSuccA = _ at ck
    change some ConLeche.natI = _ at fam
    cases ck; cases fam; rfl

def x := Expr.fvar 0 nat
def sx := Expr.app (.const 2 []) x
def sw : RecursorRows.Row := ⟨3,2,2,1,[u],[],args,[],[],sx,sx,[],[x],rhsSucc (.param 0),rhsSucc u⟩

theorem successorFires : IotaReduction succSource succDS ((args ++ [sx]).foldl Expr.app (.const 3 [u]))
    (.app (args.foldl Expr.app (rhsSucc u)) x) := by
  apply IotaReduction.red_iota_succ _ _ x sw
  · exact ⟨rfl,rfl,spine _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · rfl
  · apply VLean.Core.Induction.NatSafe.nat_safe_stuck (.const 2 []) x _ ⟨rfl,rfl⟩
    exact .stuck_succ 2 x x true rfl rfl rfl false (fun h => nomatch h) (fun _ => rfl)
      (.stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h)))
  · exact spine 2 [] [x]
  · refine ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    change LInstS (rhsSucc (.param 0)) [u] (rhsSucc u)
    repeat' first | exact .linsts_skip _ _ rfl rfl | apply LInstS.linsts_lam _ _ _ _ _ rfl
                  | apply LInstS.linsts_pi _ _ _ _ _ rfl | apply LInstS.linsts_app _ _ _ _ _ rfl
                  | exact .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
                  | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _)
                      (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))
  · refine ⟨0,1,2,0,2,0,rt,.app (.bvar 3) (.bvar 0),Examples.typeSort,u,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
      ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,?_,⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

end VLean.CoreSoundness.IotaWitness
