import Proof.CoreSoundness.RecursiveFull
import Proof.CoreSoundness.IotaWitness
import Proof.CoreSoundness.RecursiveEmbedding

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow Derivation)
variable {s : Environment} {ds : RecursorRows.Declarations}

theorem deriveFull {f : Fact} (r : FullRow s ds (Full s ds) f) : Full s ds f :=
  Derivation.step _ r (fun _ x => x)

theorem baseFull {f : Fact} (r : BaseRow s basePremises (Full s ds) f) : Full s ds f :=
  deriveFull (.core (.base r))

def openOne (v : Expr) (k : Nat) : Expr → Expr
  | .bvar i => if i = k then v else .bvar i
  | .app a b => .app (openOne v k a) (openOne v k b)
  | .pi a b => .pi (openOne v k a) (openOne v (k+1) b)
  | .lam a b => .lam (openOne v k a) (openOne v (k+1) b)
  | .letE t a b => .letE (openOne v k t) (openOne v k a) (openOne v (k+1) b)
  | .proj c i x => .proj c i (openOne v k x)
  | e => e

theorem openInst (e v : Expr) (k : Nat) (cl : v.lbr = 0) (bound : e.lbr ≤ k+1) :
    Inst e [v] k (openOne v k e) := by
  have arr : arrayLbr [v] = 0 := by simp [arrayLbr,cl]
  induction e generalizing k with
  | bvar i =>
    by_cases h : i = k
    · subst i; simp only [openOne]
      apply Inst.inst_var _ _ _ _ arr (Nat.le_refl _) (by simp)
      simpa using Get.get_last [] v 0 rfl
    · simp [openOne,h]; exact .inst_skip _ _ _ arr (by simp [Expr.lbr] at *; omega)
  | app a b ia ib =>
    exact .inst_app _ _ _ _ _ _ arr (ia _ (by simp [Expr.lbr] at bound; omega)) (ib _ (by simp [Expr.lbr] at bound; omega))
  | lam a b ia ib =>
    exact .inst_lam _ _ _ _ _ _ arr (ia _ (by simp [Expr.lbr] at bound; omega)) (ib _ (by simp [Expr.lbr] at bound; omega))
  | pi a b ia ib =>
    exact .inst_pi _ _ _ _ _ _ arr (ia _ (by simp [Expr.lbr] at bound; omega)) (ib _ (by simp [Expr.lbr] at bound; omega))
  | letE t a b it ia ib =>
    apply Inst.inst_let _ _ _ _ _ _ _ _ arr
    all_goals first | apply it | apply ia | apply ib
    all_goals simp [Expr.lbr] at bound; omega
  | proj c i x ih => exact .inst_proj _ _ _ _ _ _ arr (ih _ bound)
  | _ => exact .inst_skip _ _ _ arr (Nat.zero_le _)

theorem beta {a b x : Expr} (cx : x.lbr = 0) (cb : b.lbr ≤ 1) (cl : closedPair (.app (.lam a b) x) (openOne x 0 b)) :
    Full s ds (.red (.app (.lam a b) x) (openOne x 0 b)) :=
  baseFull (.red_beta _ _ _ _ (openInst b x 0 cx cb) cl)

-- Compute one head beta step through the application spine and return its row proof.
def betaStep : Expr → Option Expr
  | .app f x =>
    match f with
    | .lam _ b => some (openOne x 0 b)
    | _ => (betaStep f).map (fun g => .app g x)
  | _ => none

theorem betaStepRow {e t : Expr} (h : betaStep e = some t) (cl : closedPair e t) : Full s ds (.red e t) := by
  induction e generalizing t with
  | app f x ih _ =>
    have bounds := cl.1
    simp [Expr.lbr] at bounds
    cases f with
    | lam a b =>
      simp only [betaStep,Option.some.injEq] at h
      subst t
      exact beta bounds.2 (by simp [Expr.lbr] at bounds; omega) cl
    | _ =>
      all_goals
        simp only [betaStep] at h
        obtain ⟨mid,hm,rfl⟩ := Option.map_eq_some_iff.mp h
        exact baseFull (.red_app _ _ _ (ih hm ⟨bounds.1,(by have ct := cl.2; simp [Expr.lbr] at ct; exact ct.1)⟩) cl)
  | _ => simp [betaStep] at h

-- A bounded number of beta steps is enough to expose the branches of these concrete recursors.
def betaChain : Nat → Expr → Option Expr
  | 0, e => some e
  | k+1, e => do
    let mid ← betaStep e
    if e.lbr = 0 ∧ mid.lbr = 0 then betaChain k mid else none

theorem betaChainRow {e t : Expr} {k : Nat} (h : betaChain (k+1) e = some t) (endCl : t.lbr = 0) :
    Full s ds (.red e t) := by
  induction k generalizing e with
  | zero =>
    simp only [betaChain,Option.bind_eq_bind] at h
    cases hs : betaStep e with
    | none => simp [hs] at h
    | some mid =>
      simp [hs] at h
      obtain ⟨cl,rfl⟩ := h
      exact betaStepRow hs cl
  | succ k ih =>
    cases hs : betaStep e with
    | none => simp [betaChain,hs] at h
    | some mid =>
      change (betaStep e).bind _ = _ at h
      simp only [hs,Option.bind_some] at h
      split at h
      next cl =>
        have rest := ih h
        exact baseFull (.red_trans _ _ _ (betaStepRow hs cl) rest ⟨cl.1,endCl⟩)
      next => contradiction

theorem embedOrdinary {e t : Expr} (h : IotaReduction s ds e t) : Full s ds (.red e t) := by
  let bs : ∀ {f}, BaseRow s basePremises (Full s ds) f → Full s ds f := @baseFull s ds
  cases h with
  | red_iota row pre step pub succ ctor fire data cl =>
    apply deriveFull; apply Core.Recursive.FullRowWith.iota (k := .ordinary)
    exact .red_iota _ _ row pre (step.imp_right (embedRed @bs)) pub succ ctor fire (.inl data) cl
  | red_iota_succ safe row pre step pub succ safety ctor fire data cl =>
    apply deriveFull; apply Core.Recursive.FullRowWith.iota (k := .succ)
    exact .red_iota_succ _ _ safe row pre (step.imp_right (embedRed @bs)) pub succ (embedNatSafe @bs safety) ctor fire (.inl data) cl
  | red_iota_string ex str row pre lit exp step pub ctor fire data cl =>
    apply deriveFull; apply Core.Recursive.FullRowWith.iota (k := .string)
    exact .red_iota_string _ _ ex str row pre (lit.imp_right (embedRed @bs)) (embedStringExpansion @bs exp)
      (step.imp_right (embedRed @bs)) pub ctor fire (.inl data) cl

namespace NatConversion
open IotaWitness
def nat := Expr.const 0 []
def zero := Expr.const 1 []
def u := Level.succ (.succ .zero)
def motive := Expr.lam nat (.sort (.succ .zero))
def field := Expr.pi nat nat
def step := Expr.lam nat (.lam (.sort (.succ .zero)) (.bvar 0))
def prefixArgs := [motive,field,step]
def prefixCall (major : Expr) := (prefixArgs ++ [major]).foldl Expr.app (.const 3 [u])
def row (major : Expr) : RecursorRows.Row :=
  ⟨3,1,2,0,[u],[],prefixArgs,[],[],major,zero,[],[],IotaWitness.rhs (.param 0),IotaWitness.rhs u⟩
def result := prefixArgs.foldl Expr.app (IotaWitness.rhs u)

theorem projectionFacts : ProjectionAgreement IotaWitness.ds.toDeclarations names LiteralWitness.target := by
  constructor; rintro _ _ _ _ _ _ ⟨_,_,_,h,_⟩; contradiction
theorem bodyFacts : ProjectionBodiesAgree IotaWitness.ds.toDeclarations names LiteralWitness.target := by
  rintro _ _ _ _ _ _ _ ⟨_,_,_,h,_⟩; contradiction
theorem structureFacts : StructureAgreement IotaWitness.ds.toDeclarations names LiteralWitness.target := by
  constructor; rintro _ _ ⟨_,_,_,h,_⟩; contradiction
theorem kFacts : RecursorKAgreement source IotaWitness.ds names LiteralWitness.target := by
  rintro _ _ _ _ _ _ h; contradiction

theorem domainFacts : RecursorDomainAgreement source IotaWitness.ds names LiteralWitness.target := by
  constructor
  rintro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl ⟨rfl,rfl,rfl,rfl⟩
    ⟨_,rfl,rfl,rfl,rfl⟩ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩ rec ck sel us args major dom body lvls _arity len cl peel head
  change some ConLeche.natRecA = _ at rec
  change some ConLeche.natZeroA = _ at ck
  cases rec; cases ck
  cases sel
  match args, len with
  | [a,b,c],_ =>
    change some (ConLeche.Expr.forallE (.const ConLeche.natName []) _) = some (.forallE dom body) at peel
    cases peel; cases head; rfl

theorem reduce (major : Expr) (cl : major.lbr = 0) (prep : major = zero ∨ Full source IotaWitness.ds (.red major zero)) :
    Full source IotaWitness.ds (.red (prefixCall major) result) := by
  apply deriveFull
  apply Core.Recursive.FullRowWith.iota
  apply RecursorRows.ReductionWith.red_iota _ _ (row major)
  · exact ⟨rfl,rfl,spine _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact prep
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact spine 1 [] []
  · refine ⟨rfl,rfl,by change 1 ≤ 1; decide,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    exact .linsts_lam _ _ _ _ _ rfl (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
      (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ 0 rfl)))) (.linsts_skip _ _ rfl rfl)
  · left
    refine ⟨0,0,2,0,2,0,IotaWitness.rt,.app (.bvar 3) (.bvar 0),Examples.typeSort,.succ .zero,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
      ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,?_,⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨by change max 0 major.lbr = 0; simp [cl],rfl⟩

private abbrev J := Full source IotaWitness.ds
theorem betas : J (.red result field) := by
  apply baseFull
  apply BaseRow.red_trans
  · apply baseFull; apply BaseRow.red_app
    · apply baseFull; apply BaseRow.red_app
      · exact beta rfl (by decide) ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · apply baseFull
    apply BaseRow.red_trans
    · apply baseFull; apply BaseRow.red_app
      · exact beta rfl (by decide) ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    · exact beta rfl (by decide) ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem toPi : J (.red (prefixCall zero) field) :=
  baseFull (.red_trans _ _ _ (reduce zero rfl (.inl rfl)) betas ⟨rfl,rfl⟩)

theorem converts : J (.defeq (prefixCall zero) field true) :=
  baseFull (.defeq_red _ _ _ true true false toPi (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨rfl,rfl,.inr rfl⟩)

theorem checks : J (.check (.app (.fvar 0 (prefixCall zero)) (.fvar 1 nat)) nat) :=
  baseFull (.check_app _ _ (prefixCall zero) nat nat nat nat
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.inr toPi) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (fun h => (h rfl).elim) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)

def inner := (IotaWitness.args ++ [zero]).foldl Expr.app (.const 3 [IotaWitness.u])
theorem innerToZero : J (.red inner zero) := by
  apply baseFull
  exact .red_trans _ _ _ (embedOrdinary IotaWitness.fires) (betaChainRow (k := 2) rfl rfl) ⟨rfl,rfl⟩

theorem nested : J (.red (prefixCall inner) field) :=
  baseFull (.red_trans _ _ _ (reduce inner rfl (.inr innerToZero)) betas ⟨rfl,rfl⟩)

def succCall := (IotaWitness.args ++ [IotaWitness.sx]).foldl Expr.app (.const 3 [IotaWitness.u])
def predCall := (IotaWitness.args ++ [IotaWitness.x]).foldl Expr.app (.const 3 [IotaWitness.u])
theorem succToPred : Full succSource succDS (.red succCall predCall) :=
  baseFull (.red_trans _ _ _ (embedOrdinary successorFires) (betaChainRow (k := 5) rfl rfl) ⟨rfl,rfl⟩)

theorem successorEquality : Full succSource succDS (.defeq succCall predCall true) :=
  baseFull (.defeq_red _ _ _ true true false succToPred (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_const _ 3 _ _ (spine _ _ _) rfl (fun h => (h rfl).elim) (fun h => nomatch h))
    ⟨rfl,rfl,.inr rfl⟩)

end NatConversion
end VLean.Core.Recursive
