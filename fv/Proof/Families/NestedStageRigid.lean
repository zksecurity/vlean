import Proof.Families.NestedSourceAvoid
import Proof.Families.NestedRigidRename

/-!
# Rigid leaves of the public literal check, read from the stage

`RawRigid stage` is the positive head shape of a raw term at a stage: a `∀`, a free-variable spine, or
the spine of a family whose constant has a type fact and whose fixed `isInd` slot is set. It is
`Nested.PublicCheck.Inert` without the sort and `λ` cases, and never consults a source view.

* `RawRigid.tRigid`: a raw rigid term, closed, translated by any naming `nm`, is a target `TRigid`,
  given only the generic callback that every family slot of the stage is stored as an inductive
  former, whose name is no `Nat` operation and not `Nat.zero`.
* `RawRigid.tRigid_renamed`: the same for the encoded term renamed by `r` with `r (indexNames i)`
  the internal name.
* `RawRigid.tRigid_staged`: the callback discharged at the history naming, for the former stage of
  a nested block: the old formers from the previous history model and the new ones from the
  block's own lookups, `Nat` operation names from `NestedFormerNames` and `Nat.zero` from the
  shapes of `NestedSourceAvoid.formerHead_cases`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedStageRigid
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested
  VLean.CoreSoundness VLean.TermAdmission VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedInertBridge VLean.FamilySoundness.NestedFormerNames
  VLean.FamilySoundness.NestedSourceEnv VLean.FamilySoundness.NestedSourcesBridge
  VLean.FamilySoundness.NestedSourceAvoid VLean.FamilySoundness.NestedStagedInert
  VLean.FamilySoundness.NestedWrapperCompare VLean.FamilySoundness.NestedRigidRename
  VLean.Families.NestedLiteralWhnf

/-- **The positive head shapes of a rigid raw term at a stage.** -/
inductive RawRigid (stage : Context) : Expr → Prop where
  | pi (a b : Expr) : RawRigid stage (.pi a b)
  | fvar (e : Expr) (i : Nat) (ty : Expr) (args : List Expr)
      (spine : Spine e (.fvar i ty) args) : RawRigid stage e
  | family (e : Expr) (i arity provider : Nat) (us : List Level) (args : List Expr) (template : Expr)
      (spine : Spine e (.const i us) args)
      (typed : stage.1.constType i arity template provider)
      (inductiveSlot : stage.2.isInd i = true) : RawRigid stage e

/-- A rigid raw term is inert. -/
theorem RawRigid.toInert {stage : Context} {e : Expr} (h : RawRigid stage e) :
    PublicCheck.Inert stage e := by
  cases h with
  | pi a b => exact .pi a b
  | fvar e i ty args spine => exact .fvar e i ty args spine
  | family e i arity provider us args template spine typed inductiveSlot =>
    exact .family e i arity provider us args template spine typed inductiveSlot

/-- **The generic callback**: every family slot of the stage with a type fact is stored as an
inductive former of the target environment whose name is no `Nat` operation and not `Nat.zero`. -/
def StageFormers (stage : Context) (env : ConLeche.Env) (nm : Names) : Prop :=
  ∀ i arity template provider, stage.1.constType i arity template provider →
    stage.2.isInd i = true →
    (∃ cv caps, env.find? (nm.constant i) = some (.indInfo cv caps)) ∧
      ¬ NatOpName (nm.constant i) ∧ nm.constant i ≠ ConLeche.natZeroName

/-- **The axiom callback**: every axiom or opaque slot of the stage is stored as an axiom entry of the target
environment whose name is no `Nat` operation. -/
def StageAxioms (stage : Context) (env : ConLeche.Env) (nm : Names) : Prop :=
  ∀ i, (stage.1.kind i = .axiomSlot ∨ stage.1.kind i = .opaqueSlot) →
    (∃ cv, env.find? (nm.constant i) = some (.axiomInfo cv)) ∧ ¬ NatOpName (nm.constant i)

/-- **A rigid raw term translates to a target rigid type.** -/
theorem RawRigid.tRigid {stage : Context} {env : ConLeche.Env} {nm : Names}
    (formers : StageFormers stage env nm) {e : Expr} (h : RawRigid stage e)
    (hc : (term nm id e).looseBVarsBounded 0 = true) (d : Nat) : TRigid env d (term nm id e) := by
  cases h with
  | pi a b =>
    have : ∃ x y, term nm id (Expr.pi a b) = ConLeche.Expr.forallE x y := ⟨_, _, rfl⟩
    obtain ⟨x, y, hxy⟩ := this
    rw [hxy] at hc ⊢
    exact TRigid.pi env d x y hc
  | fvar e i ty args spine =>
    exact TRigid.fvarSpine env d (spine_fvar nm spine) hc
  | family e i arity provider us args template spine typed inductiveSlot =>
    obtain ⟨⟨cv, caps, found⟩, notNat, notZero⟩ := formers i arity template provider typed inductiveSlot
    exact TRigid.ind env d (spine_const nm spine found trivial notNat) found notZero hc

/-- **The same for the encoded term renamed by `r`**, `r` sending the positional names to the
internal ones. -/
theorem RawRigid.tRigid_renamed {stage : Context} {env : ConLeche.Env} {n : Names}
    (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i) (ps : List ConLeche.Name)
    (formers : StageFormers stage env (declarationNames n ps)) {e : Expr} (h : RawRigid stage e)
    (hc : (PublicCheck.encode ps e).looseBVarsBounded 0 = true) (d : Nat) :
    TRigid env d (renameExpr r id (PublicCheck.encode ps e)) := by
  rw [PublicCheck.encode, rename_term_decl r _ hr]
  have hc' : (renameExpr r id (PublicCheck.encode ps e)).looseBVarsBounded 0 = true := by
    rw [rename_looseBVarsBounded]; exact hc
  rw [PublicCheck.encode, rename_term_decl r _ hr] at hc'
  exact h.tRigid formers hc' d

/-! ## The history callback -/

theorem stageFormers_history {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before : Context} {p : PublicBlock}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (seen : Declaration.nested p ∈ xs) (base : ConLeche.Env)
    {a : Nat → List Nat → V}
    (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
    (ready : s.NestedReady) {env : ConLeche.Env} (keep : Keeps s.env env)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps))
    (roles : Roles) (ps : List ConLeche.Name) :
    StageFormers (PublicCheck.formerStage before p roles) env
      (declarationNames (historyNames xs (base.consts.map (·.name))) ps) := by
  intro i arity template provider typed ind
  rcases isInd_formerStage ind with old | ⟨m, hm, rfl⟩
  · obtain ⟨cv, caps, hit⟩ := isInd_stored s ready previous old
    obtain ⟨b, o, m, hm, rfl⟩ := isInd_origin previous old
    exact ⟨⟨cv, caps, keep _ _ hit⟩, formerName_not_natOp full suffix previous base old,
      formerHead_ne_natZero (formerHead_cases full (origin_suffix suffix o) hm base)⟩
  · exact ⟨new m hm, former_name_not_natOp full seen base hm,
      formerHead_ne_natZero (formerHead_cases full (.inr ⟨p, seen, rfl⟩) hm base)⟩

/-- **A raw rigid term of the former stage translates to a target rigid type** at the history naming. -/
theorem RawRigid.tRigid_staged {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before : Context} {p : PublicBlock}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (seen : Declaration.nested p ∈ xs) (base : ConLeche.Env)
    {a : Nat → List Nat → V}
    (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
    (ready : s.NestedReady) {env : ConLeche.Env} (keep : Keeps s.env env)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps))
    (roles : Roles) (ps : List ConLeche.Name) {e : Expr}
    (h : RawRigid (PublicCheck.formerStage before p roles) e)
    (hc : (term (declarationNames (historyNames xs (base.consts.map (·.name))) ps) id e).looseBVarsBounded 0 = true)
    (d : Nat) :
    TRigid env d (term (declarationNames (historyNames xs (base.consts.map (·.name))) ps) id e) :=
  h.tRigid (stageFormers_history full suffix previous seen base s ready keep new roles ps) hc d

end VLean.FamilySoundness.NestedStageRigid
