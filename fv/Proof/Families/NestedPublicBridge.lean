import Proof.Families.NestedK53
import Proof.Families.SingleBlock
import Proof.TermAdmission.HistoryModel
import ConLeche.Semantics.Inductives.DeclBlock

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicBridge
open Core Core.Families Core.Families.Nested Core.Admission CoreSoundness
open ConLeche (BlockShape BlockPass ClassRead Env TargetMajor NestFieldKind ConstantInfo
  ConstantVal NestCtorNf CheckM pureOps)

/-- Precisely the published interface, with no records for private members.
The checked install regenerates firing modes rather than trusting this stream. -/
def records (p : PublicBlock) (n : Names) : List ConstantInfo :=
  let b := p.original
  let ps := familyFormals b.numUniverses
  let rs := b.recFormals
  (b.members.map fun m => .indInfo (m.former.translate n ps) {}) ++
    (b.members.flatMap fun m => m.ctors.map fun c =>
      .ctorInfo (c.toConstant.translate n ps) b.numParams c.numFields (n.constant m.former.index)) ++
    (p.recursors.map fun r => .recInfo (r.constant.translate n rs) (p.recPrefix+r.numIndices)
      p.recPrefix false (r.rules.map fun row =>
        ⟨n.constant row.ctor,row.numFields,.plain,term (declarationNames n rs) id row.rhs⟩))

/-! ## Open proof targets

These definitions name goals, not hypotheses of `Admits` or exports of a
challenge. In particular neither a checker run nor a model is an added
admission premise. The checker-rejection case makes an unrestricted
completion claim for the raw certificate inappropriate. -/

/-- The structural result needed at every normalized constructor before U4.
Here `walked` is the closed walked constructor telescope including its result,
not the input constructor type and not the closed shadow constructor. -/
def WalkedSeparation (kinds : List NestFieldKind) (walked : ConLeche.Expr) : Prop :=
  ∀ i, i < kinds.length → kinds.getD i .ordinary ≠ .ordinary →
    ConLeche.structUsedLater walked 0 i = false

/-- Q1 needs a positive comparison at every selected outside-major key. -/
def OutsideResultUniverse (fe : ConLeche.FEnv) (p : BlockShape) (M : TargetMajor) : Prop :=
  M.member = none → ∃ s,
    ConLeche.targetOutsideInst (m := CheckM) (pureOps .verified) fe M.ind M.lvls M.ds = .ok (M.nIdx,s) ∧
    ConLeche.Level.isEquiv s p.resSort = some true

/-- Literal agreement at the read-out sort is a sufficient positive circuit
check for the universe comparison. Alignment of this read with the private
former opening is a separate goal. -/
theorem outsideResultUniverse_of_literal {fe : ConLeche.FEnv} {p : BlockShape} {M : TargetMajor}
    (read : M.member = none →
      ConLeche.targetOutsideInst (m := CheckM) (pureOps .verified) fe M.ind M.lvls M.ds =
        .ok (M.nIdx,p.resSort)) : OutsideResultUniverse fe p M := by
  intro outside
  exact ⟨p.resSort,read outside,ConLeche.Level.isEquiv_of_beq (beq_self_eq_true _)⟩

/-- Once generation succeeds, compare the restored stream against that family,
including the rule keys, generated types, rules, and constructor arities. -/
def RestoredStreamAgreement (q : BlockPass Env)
    (out : List (ConstantVal × TargetMajor × List ConLeche.Expr)) : Prop :=
  let env₂ := ConLeche.consBlockCtors q.p.nP q.p.ctorGroups q.env₁
  ConLeche.streamKCheck (m := CheckM) q.p q.p.recs out = .ok () ∧
  ConLeche.streamRecsCheck (m := CheckM) (pureOps .verified)
    (ConLeche.mkFEnv (ConLeche.consBlockRecsT q.p 0 out env₂)) q.p.recs out = .ok ()

/-- The block-level K.53′ hypothesis for the public reader. It is conditional
on a successful read and public pass, not evidence that either succeeds.
The constructor environment is the one the recursor stage actually uses. -/
def BlockClassAgreement (env : Env) (numParams : Nat) (block : List ConstantInfo) : Prop :=
  ∀ p ms q, ConLeche.readBlock numParams block = .ok p →
    ConLeche.reduceMembers (m := CheckM) (pureOps .verified) env p.nP p.members = .ok ms →
    ConLeche.checkBlockPass (m := CheckM) (pureOps .verified) env { p with members := ms }
      (ConLeche.blockIsRec { p with members := ms }) = .ok q →
    VLean.Families.NestedClassAgreement.ClassAgreement
      (ConLeche.mkFEnv (ConLeche.consBlockCtors q.p.nP q.p.ctorGroups q.env₁))
      q.p q.rd q.cls q.tbl.toList

/-- End point of the public checker bridge, after an independently checked
structural premise is derived from the circuit's certificate. -/
def PublicInstallation (p : PublicBlock) (n : Names) (env : Env) : Prop :=
  ∃ shape installed, ConLeche.readBlock p.original.numParams (records p n) = .ok shape ∧
    ConLeche.Semantics.BlockRun env (records p n) shape installed

/-- Model integration must rebuild every core agreement, not only the model's
carrier, while retaining the declarations and axiom valuation of the prefix. -/
def HistoryExtension (V : Type _) [ConLeche.SetTheory V] {prior : List Declaration}
    {before : Context} {n : Names} {a : Nat → List Nat → V} {base : Env}
    (state : VLean.TermAdmission.HistoryModel V prior before n a base)
    (p : PublicBlock) (after : Context) : Prop :=
  ∃ next : VLean.TermAdmission.HistoryModel V (.nested p :: prior) after n a base,
    ConLeche.Sem.AgreeOn state.env state.model.M next.model.M

end VLean.FamilySoundness.NestedPublicBridge
