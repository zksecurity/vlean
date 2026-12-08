import Proof.Families.NestedLiteralKeys
import Proof.Families.NestedLiteralStream
import ConLeche.Kernel.Inductives.GenRec
import Proof.Families.NestedLiteralRules

/-!
Literal public class resolution. These finite certificates use stored
family readings, literal parameter telescopes and typing, and a positive
universe comparison. No inference, conversion or checker-stage run is a
premise. The class pre-pass itself is a syntax-only reading of recursor
types; it is checked against the certificate rather than assumed sound.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralMajors
open ConLeche VLean.Families.NestedLiteralKeys
  VLean.FamilySoundness.NestedLiteralInference
open VLean.FamilySoundness.NestedLiteralStream (Pairs)

inductive MajorLiteral (fe : FEnv) (p : BlockShape) (params : List Expr) :
    ClassKey → TargetMajor → Prop where
  | member (I : Name) (us : List Level) (args : List Expr) (t : Nat) (m : MemberShape)
      (member : p.memberNames.findIdx? (· == I) = some t)
      (atMember : p.members[t]? = some m)
      (levels : us = p.lps.map .param) (parameters : args.take p.nP = params.take p.nP) :
      MajorLiteral fe p params ⟨I,us,args⟩
        { ind := I, lvls := us, ds := params.take p.nP, nPc := p.nP,
          nIdx := m.nIdx, ctors := m.ctors, member := some t, pfvs := params }
  | outside (I : Name) (us : List Level) (args : List Expr) (np : Nat)
      (ctors : List (ConstantVal × Nat)) (cv : ConstantVal) (caps : IndCaps) (ty : Expr) (s : Level)
      (notMember : p.memberNames.findIdx? (· == I) = none) (notQuot : I ≠ quotName)
      (constructors : targetCtorsOf fe I = some (np,ctors))
      (arity : (args.take np).length = np)
      (scope : (args.take np).all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
      (nested : (args.take np).any (fun x => x.nestOcc p.memberNames 0 0) = true)
      (stored : fe.find? I = some (.indInfo cv caps))
      (literal : formerDefHeaded cv = false)
      (inst : instPisWith (args.take np) (cv.type.instantiateLevelParams cv.levelParams us) = some ty)
      (sort : ty.piBinders.2 = .sort s)
      (sameLevel : Level.isEquiv s p.resSort = some true) :
      MajorLiteral fe p params ⟨I,us,args⟩
        { ind := I, lvls := us, ds := args.take np, nPc := np,
          nIdx := ty.piBinders.1.length, ctors := ctors, member := none, pfvs := params }

theorem outsideInst_of_literal {fe : FEnv} {I : Name} {us : List Level} {ds : List Expr}
    {cv : ConstantVal} {caps : IndCaps} {ty : Expr} {s : Level}
    (stored : fe.find? I = some (.indInfo cv caps)) (literal : formerDefHeaded cv = false)
    (inst : instPisWith ds (cv.type.instantiateLevelParams cv.levelParams us) = some ty)
    (sort : ty.piBinders.2 = .sort s) :
    targetOutsideInst (pureOps .verified) fe I us ds = .ok (ty.piBinders.1.length,s) := by
  unfold targetOutsideInst
  simp only [stored,familyTelescope_literal _ _ _ _ literal,bind,Except.bind,pure,Except.pure,inst]
  cases h : ty.piBinders with
  | mk bs r =>
    have eq : r = .sort s := by simpa only [h] using sort
    subst r
    rfl

theorem MajorLiteral.run {fe : FEnv} {p : BlockShape} {params : List Expr}
    {key : ClassKey} {M : TargetMajor} (h : MajorLiteral fe p params key M) :
    targetMajorOf (pureOps .verified) fe p params params
      (Expr.mkAppN (.const key.ind key.lvls) key.ds) = .ok M := by
  cases h with
  | member I us args t m member atMember levels parameters =>
    simp [targetMajorOf,Expr.getAppFn_mkAppN,Expr.getAppArgs_mkAppN,Expr.getAppFn,Expr.getAppArgs,member,atMember,
      levels,parameters,unwrapOr,bind,Except.bind,pure,Except.pure]
  | outside I us args np ctors cv caps ty s notMember notQuot constructors arity scope
      nested stored literal inst sort sameLevel =>
    have outside := outsideInst_of_literal stored literal inst sort
    simp [targetMajorOf,Expr.getAppFn_mkAppN,Expr.getAppArgs_mkAppN,Expr.getAppFn,Expr.getAppArgs,notMember,notQuot,
      constructors,arity,scope,nested,outside,sameLevel,liftFueled,bind,Except.bind,pure,Except.pure]

def PinsLiteral (fe : FEnv) (d : Nat) (M : TargetMajor) : Prop :=
  M.member = none →
    (∀ a ∈ M.ds, ∃ ty, LiteralInfer fe.env d a ty) ∧
    ∃ cv caps, fe.find? M.ind = some (.indInfo cv caps) ∧
      M.lvls.length = cv.levelParams.length ∧ formerDefHeaded cv = false ∧
      SpineTyped fe.env d (cv.type.instantiateLevelParams cv.levelParams M.lvls) M.ds

theorem pinTys_of_literal {env : Env} {d : Nat} :
    ∀ ds : List Expr, (∀ a ∈ ds, ∃ ty, LiteralInfer env d a ty) →
      targetPinTys (pureOps .verified) env d ds = .ok ()
  | [], _ => rfl
  | a :: ds, h => by
    obtain ⟨ty,typed⟩ := h a (List.mem_cons_self ..)
    have tail := pinTys_of_literal ds (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have inference : (pureOps .verified).inferType env d a = .ok ty := typed.run .verified false
    simp only [targetPinTys,inference,bind,Except.bind]
    exact tail

theorem PinsLiteral.run {fe : FEnv} {d : Nat} {M : TargetMajor} (h : PinsLiteral fe d M) :
    targetMajorPins (pureOps .verified) fe d M = .ok () := by
  cases hm : M.member with
  | some t => simp [targetMajorPins,hm,pure,Except.pure]
  | none =>
    obtain ⟨typed,cv,caps,stored,arity,literal,spine⟩ := h hm
    have pins := pinTys_of_literal M.ds typed
    have key := familyKeyCheck_literal .verified stored arity literal spine
    simp [targetMajorPins,hm,pins,key,bind,Except.bind]

theorem classMajors_of_literal {fe : FEnv} {p : BlockShape} {params : List Expr}
    {keys : List ClassKey} {Ms : List TargetMajor}
    (h : Pairs (fun key M => MajorLiteral fe p params key M ∧ PinsLiteral fe p.nP M) keys Ms) :
    classMajors (pureOps .verified) fe p params keys = .ok Ms := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp [classMajors,h.1.run,h.2.run,ih,bind,Except.bind,pure,Except.pure]

theorem classKeys_of_literal {np : Nat} {params : List Expr} :
    ∀ keys : List ClassKey,
      (∀ key ∈ keys, ((classKeyCanon params key).ds.all
        (fun x => x.bvarB == 0 && x.fvarB ≤ np)) = true) →
      keys.mapM (classKeyOf (m := CheckM) np params) = .ok (keys.map (classKeyCanon params))
  | [], _ => rfl
  | key :: keys, h => by
    have head := h key (List.mem_cons_self ..)
    have tail := classKeys_of_literal keys (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.mapM_cons]
    have checked : classKeyOf (m := CheckM) np params key = .ok (classKeyCanon params key) := by
      simp [classKeyOf,head,pure,Except.pure]
    simp [checked,tail,bind,Except.bind,pure,Except.pure]

theorem checkBlockClasses_of_literal {fe : FEnv} {p : BlockShape} {params : List Expr}
    {rd : ClassRead} {Ms : List TargetMajor}
    (read : classRead p.nP (classNPcOf p fe) p.recs = some rd)
    (scopeKeys : ∀ key ∈ rd.classes, ((classKeyCanon params key).ds.all
      (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP)) = true)
    (majors : Pairs (fun key M => MajorLiteral fe p params key M ∧ PinsLiteral fe p.nP M)
      (rd.classes.map (classKeyCanon params)) Ms)
    (members : (List.range p.k).all (fun t => (Ms.filter (·.member == some t)).length == 1) = true) :
    checkBlockClasses (pureOps .verified) fe p params = .ok (rd,Ms) := by
  have keys := classKeys_of_literal rd.classes scopeKeys
  have resolved := classMajors_of_literal majors
  simp [checkBlockClasses,read,unwrapOr,keys,resolved,members,bind,Except.bind,pure,Except.pure]

end VLean.FamilySoundness.NestedLiteralMajors
