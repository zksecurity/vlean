import Spec.Rules.Families.NestedPublicNormalization
import Proof.Families.NestedStageRigid
import Proof.Families.NestedHeadProbe
import Proof.Families.NestedDefinitionChain

/-!
# The public normalization transports to the target checker

`Spec.Rules.Families.NestedPublicNormalization` states finite normalization for the planned public
nested rule over a raw stage: head reduction, rigid terms, an inert head normal form, a chain of stored
definition unfoldings in the authenticated view, and the head probe for proof irrelevance. This module
carries each of them to the target environment along a renaming `r`:

* `HeadReduction` is the proof's `HeadSteps`, and renames;
* `RigidTerm` is `NestedStageRigid.RawRigid`; `EncodedRigid` transports to a target `TRigid` (from
  `StageFormers` and the global `hr`, or through a generic rigid callback);
* `HeadNormalAt` transports to the target `HeadNormal`, with a generic inert callback;
* `DefinitionPath` transports to the proof's `DefChain`, given a proof-side relation of specialized
  definition lookups between the view and the target (`SpecializedDefs`): this is a callback about the
  environments, not a premise of the specification;
* `NormalAt` gives the checker's `whnf` of the renamed terms at either eagerness, through the chain's
  bound;
* `nonProofHead` is the proof's head probe, so `InstRenamedLookups` gives the target's `notProofFast`.

No leaf is a generic `whnf` oracle.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicNormalizationBridge
open VLean.Core.Families.Nested VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedHeadReduction (HeadNormal HeadSteps)
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups renameLevel_id renameLevels_id
  renameExpr_instantiateLevelParams)
open VLean.FamilySoundness.NestedWrapperCompare (TRigid)
open VLean.FamilySoundness.NestedDefinitionChain
open VLean.FamilySoundness.NestedDefinitionNormalization (unfoldDefinition_mkAppN)
open VLean.Families.NestedLiteralWhnf
open ConLeche

/-! ## Head reduction -/

theorem headSteps_of_reduction {e nf : ConLeche.Expr} (h : PublicCheck.HeadReduction e nf) :
    HeadSteps e nf := by
  induction h with
  | refl e => exact .refl e
  | beta ty body a => exact .beta ty body a
  | zeta ty v body => exact .zeta ty v body
  | app _ a ih => exact .app ih a
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem headSteps_of_reduction_renamed (r : ConLeche.Name → ConLeche.Name) {e nf : ConLeche.Expr}
    (h : PublicCheck.HeadReduction e nf) : HeadSteps (renameExpr r id e) (renameExpr r id nf) :=
  (headSteps_of_reduction h).renamed r

/-! ## Rigidity -/

theorem rawRigid_of_rigidTerm {stage : VLean.Core.Families.Context} {e : VLean.Expr}
    (h : PublicCheck.RigidTerm stage e) : VLean.FamilySoundness.NestedStageRigid.RawRigid stage e := by
  cases h with
  | pi a b => exact .pi a b
  | fvar e i ty args spine => exact .fvar e i ty args spine
  | family e i arity provider us args template spine typed inductiveSlot =>
    exact .family e i arity provider us args template spine typed inductiveSlot

/-- **An encoded rigid term renames to a target rigid type**, from the stage's formers and the global
renaming. -/
theorem encodedRigid_tRigid {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {n : VLean.CoreSoundness.Names} {env' : ConLeche.Env}
    (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i)
    (formers : VLean.FamilySoundness.NestedStageRigid.StageFormers stage env'
      (VLean.CoreSoundness.declarationNames n ps))
    {nf : ConLeche.Expr} (h : PublicCheck.EncodedRigid stage ps nf) (d : Nat) :
    TRigid env' d (renameExpr r id nf) := by
  obtain ⟨hc, raw, rfl, rigid⟩ := h
  exact (rawRigid_of_rigidTerm rigid).tRigid_renamed r hr ps formers hc d

/-! ## Head normal forms -/

/-- **The inert callback**: every raw inert term of the stage, encoded and renamed, is a target
weak-head normal form. Generic, so no history coupling here. -/
def InertCallback (stage : VLean.Core.Families.Context) (ps : List ConLeche.Name)
    (r : ConLeche.Name → ConLeche.Name) (env' : ConLeche.Env) : Prop :=
  ∀ raw, PublicCheck.Inert stage raw →
    VLean.Families.NestedLiteralWalk.WalkWhnf env' (renameExpr r id (PublicCheck.encode ps raw))

theorem headNormalAt_headNormal {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {r : ConLeche.Name → ConLeche.Name} {env' : ConLeche.Env}
    (cb : InertCallback stage ps r env') {e nf : ConLeche.Expr} (h : PublicCheck.HeadNormalAt stage ps e nf) :
    HeadNormal env' (renameExpr r id e) (renameExpr r id nf) := by
  obtain ⟨steps, raw, rfl, inert⟩ := h
  exact ⟨headSteps_of_reduction_renamed r steps, cb raw inert⟩


/-! ## Definition paths -/

/-- **The specialized definition lookups** between the authenticated view and the target: a stored
definition of the view is found at the renamed name, with the same level arity, every correctly sized
specialization of the target's body the renaming of the view's, and the target name not a `Nat`
operation. A proof-side relation between environments, not a premise of the specification. -/
def SpecializedDefs (r : ConLeche.Name → ConLeche.Name) (view env' : ConLeche.Env) : Prop :=
  ∀ (C : ConLeche.Name) (cv : ConLeche.ConstantVal) (value : ConLeche.Expr)
    (hint : ConLeche.ReducibilityHint), view.find? C = some (.defnInfo cv value hint) →
    ∃ (cv' : ConLeche.ConstantVal) (value' : ConLeche.Expr) (hint' : ConLeche.ReducibilityHint),
      env'.find? (r C) = some (.defnInfo cv' value' hint') ∧
      cv'.levelParams.length = cv.levelParams.length ∧
      (∀ us : List ConLeche.Level, us.length = cv.levelParams.length →
        value'.instantiateLevelParams cv'.levelParams us =
          renameExpr r id (value.instantiateLevelParams cv.levelParams us)) ∧
      ¬ NatOpName (r C)

/-- The bound on the number of unfoldings is within the checker's loop fuel. -/
theorem normalizationLimit_succ_le : PublicCheck.normalizationLimit + 1 ≤ ConLeche.whnfLoopFuel := by
  have h : ConLeche.whnfLoopFuel = 4611686018427387904 := by unfold ConLeche.whnfLoopFuel; rfl
  rw [h]
  unfold PublicCheck.normalizationLimit
  omega

/-- **A public definition path renames to a target chain**, the rigid end read through a generic
callback. -/
theorem definitionPath_chain {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name}
    {view env' : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name} {d : Nat}
    (defs : SpecializedDefs r view env')
    (rigid : ∀ nf, PublicCheck.EncodedRigid stage ps nf → TRigid env' d (renameExpr r id nf))
    {n : Nat} {e nf : ConLeche.Expr} (h : PublicCheck.DefinitionPath stage ps view n e nf) :
    DefChain env' d n (renameExpr r id e) (renameExpr r id nf) := by
  induction h with
  | stop steps rg => exact .stop (headSteps_of_reduction_renamed r steps) (rigid _ rg)
  | @delta n e h nf steps c us args cv value hint hh stored arity rest ih =>
    obtain ⟨cv', value', hint', found, hlen, hval, notOp⟩ := defs c cv value hint stored
    have arity' : us.length = cv'.levelParams.length := by rw [hlen]; exact arity
    have hh' : renameExpr r id h = ConLeche.Expr.mkAppN (ConLeche.Expr.const (r c) us)
        (args.map (renameExpr r id)) := by
      rw [hh, renameExpr_mkAppN]
      simp [renameExpr, renameLevels_id]
    have rest' : DefChain env' d n
        (ConLeche.Expr.mkAppN (value'.instantiateLevelParams cv'.levelParams us) (args.map (renameExpr r id)))
        (renameExpr r id nf) := by
      rw [hval us arity, ← renameExpr_mkAppN]
      exact ih
    exact .delta (headSteps_of_reduction_renamed r steps) (r c) us (args.map (renameExpr r id)) cv' value'
      hint' hh' found arity' notOp rest'

/-- **The same, the rigid end from the stage's formers and the global renaming.** -/
theorem definitionPath_chain_formers {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name}
    {view env' : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name} {n0 : VLean.CoreSoundness.Names}
    {d : Nat} (defs : SpecializedDefs r view env')
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n0.constant i)
    (formers : VLean.FamilySoundness.NestedStageRigid.StageFormers stage env'
      (VLean.CoreSoundness.declarationNames n0 ps))
    {n : Nat} {e nf : ConLeche.Expr} (h : PublicCheck.DefinitionPath stage ps view n e nf) :
    DefChain env' d n (renameExpr r id e) (renameExpr r id nf) :=
  definitionPath_chain defs (fun _ rg => encodedRigid_tRigid r hr formers rg d) h

/-! ## The bounded normalization runs on the renamed terms -/

/-- **`NormalAt` renames to a target head normal form or chain.** -/
theorem normalAt_target {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name}
    {view env' : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name} {d : Nat}
    (cb : InertCallback stage ps r env') (defs : SpecializedDefs r view env')
    (rigid : ∀ nf, PublicCheck.EncodedRigid stage ps nf → TRigid env' d (renameExpr r id nf))
    {e nf : ConLeche.Expr} (h : PublicCheck.NormalAt stage ps view e nf) :
    HeadNormal env' (renameExpr r id e) (renameExpr r id nf) ∨
      ∃ n, n + 1 ≤ ConLeche.whnfLoopFuel ∧ DefChain env' d n (renameExpr r id e) (renameExpr r id nf) := by
  rcases h with h | ⟨n, hn, hp⟩
  · exact Or.inl (headNormalAt_headNormal cb h)
  · exact Or.inr ⟨n, Nat.le_trans (Nat.succ_le_succ hn) normalizationLimit_succ_le,
      definitionPath_chain defs rigid hp⟩

/-- **The checker's `whnf` of the renamed terms**, at either eagerness: the bounded public
normalization is exactly what the checker computes. -/
theorem normalAt_whnf {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name}
    {view env' : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name} {d : Nat}
    (cb : InertCallback stage ps r env') (defs : SpecializedDefs r view env')
    (rigid : ∀ nf, PublicCheck.EncodedRigid stage ps nf → TRigid env' d (renameExpr r id nf))
    {e nf : ConLeche.Expr} (h : PublicCheck.NormalAt stage ps view e nf) (eager : Bool) :
    ConLeche.whnf .verified eager env' d (renameExpr r id e) = .ok (renameExpr r id nf) := by
  rcases normalAt_target cb defs rigid h with hn | ⟨n, hf, hc⟩
  · exact hn.run .verified eager d
  · exact whnf_chain eager hc hf

/-! ## The proof-irrelevance head probe -/

theorem endsInSort_eq (e : ConLeche.Expr) :
    PublicCheck.endsInSort e = VLean.FamilySoundness.NestedHeadProbe.endsSortTeleB e := by
  induction e with
  | forallE a b _ ih => simp [PublicCheck.endsInSort, VLean.FamilySoundness.NestedHeadProbe.endsSortTeleB, ih]
  | _ => simp [PublicCheck.endsInSort, VLean.FamilySoundness.NestedHeadProbe.endsSortTeleB]

/-- **The specification's non-proof head reading is the proof's head probe.** -/
theorem nonProofHead_eq (view : ConLeche.Env) :
    ∀ e : ConLeche.Expr, PublicCheck.nonProofHead view e =
      VLean.FamilySoundness.NestedHeadProbe.headEndsSortB view e
  | .sort _ | .forallE _ _ | .lit _ => rfl
  | .fvar _ ty => by simp [PublicCheck.nonProofHead, VLean.FamilySoundness.NestedHeadProbe.headEndsSortB,
      endsInSort_eq]
  | .const c us => by
    simp only [PublicCheck.nonProofHead, VLean.FamilySoundness.NestedHeadProbe.headEndsSortB]
    cases view.find? c <;> simp [endsInSort_eq]
  | .app f _ => by
    simp only [PublicCheck.nonProofHead, VLean.FamilySoundness.NestedHeadProbe.headEndsSortB]
    exact nonProofHead_eq view f
  | .lam _ b => by
    simp only [PublicCheck.nonProofHead, VLean.FamilySoundness.NestedHeadProbe.headEndsSortB]
    exact nonProofHead_eq view b
  | .letE _ _ b => by
    simp only [PublicCheck.nonProofHead, VLean.FamilySoundness.NestedHeadProbe.headEndsSortB]
    exact nonProofHead_eq view b
  | .bvar _ | .proj _ _ _ => rfl

/-- **A non-proof head in the view reads as non-proof at the target after the renaming.** -/
theorem nonProofHead_notProofFast {view env' : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name}
    (hI : InstRenamedLookups r view env') {e : ConLeche.Expr}
    (h : PublicCheck.nonProofHead view e = true) :
    ConLeche.notProofFast env'.find? env'.findTable? (renameExpr r id e) = true :=
  VLean.FamilySoundness.NestedHeadProbe.notProofFast_rename hI (by rwa [← nonProofHead_eq])

end VLean.FamilySoundness.NestedPublicNormalizationBridge
