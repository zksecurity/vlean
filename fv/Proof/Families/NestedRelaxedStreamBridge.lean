import Proof.Families.NestedRelaxedLeaves
import Proof.Families.NestedRelaxedConstantGuards
import Proof.Families.NestedPublicStreamComparison
import Proof.Families.NestedConvertedBlock
import Proof.Families.NestedRigidRename

/-!
The public stream readings become the typed stream certificate at the actual
environment containing the generated recursors and their rules. The two
callbacks below are supplied by a bundle's `LeafAgreement`; they do not occur
in the public certificate.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedRelaxedStreamBridge
open ConLeche VLean.TermAdmission.PublicRename
open VLean.Core.Families.Nested
open VLean.FamilySoundness.NestedRelaxedInference
open VLean.FamilySoundness.NestedTermInference
open VLean.FamilySoundness.NestedPublicInferenceRun
open VLean.FamilySoundness.NestedPublicStreamComparison
open VLean.FamilySoundness.NestedConvertedStream
open VLean.FamilySoundness.NestedConvertedBlock
open VLean.FamilySoundness.NestedGeneratorRename
open VLean.FamilySoundness.NestedLiteralRename
open VLean.FamilySoundness.NestedFinishRename
open VLean.FamilySoundness.NestedRelaxedConstantGuards
open VLean.FamilySoundness.NestedTermRename
open VLean.FamilySoundness.NestedPublicRowsRename
open VLean.FamilySoundness.NestedLiteralWalkRename
open VLean.FamilySoundness.NestedRigidRename
open VLean.FamilySoundness.NestedLiteralStream
open VLean.FamilySoundness.NestedLiteralBlock (ctorEnv)

theorem pairs_maps_of_indexed {α β γ δ : Type} (f : α → γ) (g : β → δ)
    {R : γ → δ → Prop} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (∀ (j : Nat) (x : α) (y : β), xs[j]? = some x → ys[j]? = some y → R (f x) (g y)) →
      Pairs R (xs.map f) (ys.map g)
  | [], [], _, _ => .nil
  | x :: xs, y :: ys, len, h =>
    .cons (h 0 x y rfl rfl)
      (pairs_maps_of_indexed f g xs ys (by simpa using len)
        (fun j x y hx hy => h (j + 1) x y (by simpa using hx) (by simpa using hy)))
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len

theorem abstractPrefix_rename (r : Name → Name) :
    ∀ (n k : Nat) (e : ConLeche.Expr), renameExpr r id (e.abstractPrefix n k) =
      (renameExpr r id e).abstractPrefix n k
  | 0, _, _ => rfl
  | n + 1, k, e => by
    simp only [ConLeche.Expr.abstractPrefix, abstractPrefix_rename r n,
      renameExpr_abstract1]

theorem generatedFire_rename (r : Name → Name) (M : TargetMajor) (rP : Nat) :
    generatedFire (renameTargetMajor r id M) rP = renameRecRuleFire r id (generatedFire M rP) := by
  cases h : M.member <;> simp [generatedFire, renameTargetMajor, auxRuleFire, h,
    renameRecRuleFire, List.map_map, Function.comp_def, abstractPrefix_rename, renameLevels_id]

theorem streamNestedOk_rename (r : Name → Name) (inj : Function.Injective r)
    (ty : ConLeche.Expr) (mI rP : Nat) (fire : RecRuleFire) :
    streamNestedOk (renameExpr r id ty) mI rP (renameRecRuleFire r id fire) =
      streamNestedOk ty mI rP fire := by
  cases fire with
  | plain => rfl
  | levels us => rfl
  | nested us pins =>
    simp only [streamNestedOk, renameRecRuleFire, renameLevels_id, renameExpr_stripPis]
    cases h : ty.stripPis mI with
    | none => rfl
    | some q =>
      obtain ⟨ds, body⟩ := q
      cases body <;> simp only [renameExpr, Option.map_some, streamNestedOk]
      rename_i dom rest
      rw [renameExpr_getAppFn, renameExpr_getAppArgs]
      have hp : (pins.map (renameExpr r id)).map (ConLeche.Expr.liftLooseBVars (mI - rP) 0) ++
          (List.range (mI - rP)).map (fun i => ConLeche.Expr.bvar (mI - rP - 1 - i)) =
          (pins.map (ConLeche.Expr.liftLooseBVars (mI - rP) 0) ++
            (List.range (mI - rP)).map (fun i => ConLeche.Expr.bvar (mI - rP - 1 - i))).map
              (renameExpr r id) := by
        simp [List.map_append, List.map_map, Function.comp_def, renameExpr_liftLooseBVars, renameExpr]
      rw [hp]
      have hb : ∀ xs ys : List ConLeche.Expr,
          (xs.map (renameExpr r id) == ys.map (renameExpr r id)) = (xs == ys) := by
        intro xs ys
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact List.map_inj_right (fun x y hxy => renameExpr_injective r inj hxy)
      rw [hb]
      cases dom.getAppFn <;> simp [renameExpr, renameLevels_id]

theorem recKExpected_rename (r : Name → Name) (p : BlockShape) (M : TargetMajor) :
    recKExpected (renameBlockShape r p) (renameTargetMajor r id M) = recKExpected p M := by
  cases h : M.member <;> cases hc : M.ctors with
  | nil => simp [recKExpected, renameTargetMajor, h, hc]
  | cons x xs =>
    cases xs <;> simp [recKExpected, renameTargetMajor, h, hc, renameBlockShape_k,
      renameBlockShape, BlockShape.k]

section Readings
variable {source : VLean.Core.Environment} {b : PublicCheck.StageBundle}
  {fe : FEnv} {r : Name → Name}
  (types : ∀ d e ty, b.infer source d e ty →
    TermInfer RunCmp fe.env d (renameExpr r id e) (renameExpr r id ty))
  (compare : ∀ d x y, b.compare d x y →
    RunCmp fe.env d (renameExpr r id x) (renameExpr r id y))
  (find : ∀ k, fe.find? k = fe.env.find? k)

include types compare in
theorem streamCompare_target {d : Nat} {s g : ConLeche.Expr}
    (h : b.streamCompare source d s g) :
    RunCmp fe.env d (renameExpr r id s) (renameExpr r id g) :=
  fun eager => streamCompareAt_run compare types h eager

include types compare find in
theorem recTypeAt_typed {lps : List Name} {n : Nat} {s g : ConLeche.Expr}
    (h : PublicCheck.RecTypeAt source b lps n s g) :
    RecTyTyped (TermInfer RunCmp) RunCmp fe lps n (renameExpr r id s) (renameExpr r id g) := by
  obtain ⟨u, hu⟩ := h.typed
  have hs := types 0 _ _ hu
  have sf : (renameExpr r id s).hasFvar = false := by rw [hasFvar_rename]; exact h.closed.2.1
  refine ⟨?_, sf, ?_, ?_, ?_, ⟨u, ?_⟩, ?_⟩
  · rw [rename_looseBVarsBounded]; exact h.closed.1
  · rw [hasFvar_rename]; exact h.closed.2.2.1
  · rw [allLevelParamsDefined_rename]; exact h.closed.2.2.2
  · rw [constsResolveF_of_find find]; exact constsResolve_of_termInfer hs sf
  · simpa only [renameExpr, renameLevel_id] using hs
  · obtain ⟨sfvs, srest, gfvs, grest, os, og, domains, residue⟩ := h.opened
    refine ⟨sfvs.map (renameExpr r id), renameExpr r id srest,
      gfvs.map (renameExpr r id), renameExpr r id grest, ?_, ?_, ?_, ?_⟩
    · rw [← renameExpr_openPisAtFvars, os]; rfl
    · rw [← renameExpr_openPisAtFvars, og]; rfl
    · intro j hj
      obtain ⟨x, y, hx, hy, hc⟩ := domains j hj
      refine ⟨renameExpr r id x, renameExpr r id y, ?_, ?_, ?_⟩
      · simp only [List.getElem?_map, hx, Option.map_some]
      · simp only [List.getElem?_map, hy, Option.map_some]
      · simpa only [renameExpr_fvarTypeD] using streamCompare_target types compare hc
    · exact streamCompare_target types compare residue

include types compare find in
theorem ruleAgreeAt_typed {lps : List Name} {s g : ConLeche.Expr}
    (h : PublicCheck.RuleAgreeAt source b lps s g) :
    RuleTyped (TermInfer RunCmp) RunCmp fe lps (renameExpr r id s) (renameExpr r id g) := by
  obtain ⟨ts, tg, hs, hg, ht, he⟩ := h.typed
  have hs' := types 0 _ _ hs
  have sf : (renameExpr r id s).hasFvar = false := by rw [hasFvar_rename]; exact h.closed.2.1
  refine ⟨?_, sf, ?_, ?_, ?_, ?_⟩
  · rw [rename_looseBVarsBounded]; exact h.closed.1
  · rw [hasFvar_rename]; exact h.closed.2.2.1
  · rw [allLevelParamsDefined_rename]; exact h.closed.2.2.2
  · rw [constsResolveF_of_find find]; exact constsResolve_of_termInfer hs' sf
  · exact ⟨renameExpr r id ts, renameExpr r id tg, hs', types 0 _ _ hg,
      streamCompare_target types compare ht, streamCompare_target types compare he⟩

include types compare find in
theorem ruleConv_renamed {lps : List Name} {rP : Nat} {rule : RecRule} {g : ConLeche.Expr}
    (binders : (rule.rhs.stripLams (rP + rule.nfields)).isSome = true)
    (agree : rule.rhs = g ∨ PublicCheck.RuleAgreeAt source b lps rule.rhs g) :
    RuleConv (TermInfer RunCmp) RunCmp fe lps rP (renameRecRule r id rule) (renameExpr r id g) := by
  refine ⟨?_, ?_⟩
  · change ((renameExpr r id rule.rhs).stripLams (rP + rule.nfields)).isSome = true
    rw [stripLams_rename]
    simpa only [Option.isSome_map] using binders
  · rcases agree with he | ha
    · exact Or.inl (congrArg (renameExpr r id) he)
    · exact Or.inr (ruleAgreeAt_typed types compare find ha)

include types compare find in
theorem recConv_renamed (inj : Function.Injective r)
    {rc : RecShape} {M : TargetMajor} {t : ConLeche.Expr} {gens : List ConLeche.Expr}
    (typeReading : rc.cvR.type = t ∨ PublicCheck.RecTypeAt source b rc.cvR.levelParams
      (rc.mI + 1) rc.cvR.type t)
    (shape : rc.rules.map (fun rule => (rule.ctor, rule.nfields)) =
      M.ctors.map (fun x => (x.1.name, x.2)))
    (major : streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire M rc.rP) = true)
    (binders : ∀ rule ∈ rc.rules, (rule.rhs.stripLams (rc.rP + rule.nfields)).isSome = true)
    (len : rc.rules.length = gens.length)
    (rules : ∀ (j : Nat) (rule : RecRule) (g : ConLeche.Expr), rc.rules[j]? = some rule → gens[j]? = some g →
      rule.rhs = g ∨ PublicCheck.RuleAgreeAt source b rc.cvR.levelParams rule.rhs g) :
    RecConv (TermInfer RunCmp) RunCmp fe (renameRecShape r rc)
      (renameConstantVal r id {rc.cvR with type := t}, renameTargetMajor r id M,
        gens.map (renameExpr r id)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases typeReading with he | ht
    · exact Or.inl (congrArg (renameExpr r id) he)
    · right
      simpa only [renameConstantVal, renameRecShape, List.map_id] using recTypeAt_typed types compare find ht
  · have hs := congrArg (List.map fun q : Name × Nat => (r q.1, q.2)) shape
    simpa only [renameRecShape, renameRecRule, renameTargetMajor, renameConstantVal,
      List.map_map, Function.comp_def] using hs
  · change streamNestedOk (renameExpr r id rc.cvR.type) rc.mI rc.rP
      (generatedFire (renameTargetMajor r id M) rc.rP) = true
    rw [generatedFire_rename, streamNestedOk_rename r inj]
    exact major
  · change Pairs (RuleConv (TermInfer RunCmp) RunCmp fe (rc.cvR.levelParams.map id) rc.rP)
      (rc.rules.map (renameRecRule r id)) (gens.map (renameExpr r id))
    simp only [List.map_id]
    exact pairs_maps_of_indexed (renameRecRule r id) (renameExpr r id) rc.rules gens len
      (fun j rule g hr hg => ruleConv_renamed types compare find
        (binders rule (List.mem_of_getElem? hr)) (rules j rule g hr hg))

end Readings

section Certificate
variable {before : VLean.Core.Families.Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : VLean.Core.Families.Roles} {annotations : Nat → Option Nat}
  {src : PublicCheck.Sources before groups} {w : PublicCheck.RelaxedWitness}
  {after : VLean.Core.Families.Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  {fe : FEnv} {r : Name → Name}
  (types : BundleCallback before.1 (PublicCheck.streamBundle roles src p w) RunCmp fe.env r)
  (compare : ∀ d x y, (PublicCheck.streamBundle roles src p w).compare d x y →
    RunCmp fe.env d (renameExpr r id x) (renameExpr r id y))
  (find : ∀ k, fe.find? k = fe.env.find? k)
  (inj : Function.Injective r) (hanon : r .anonymous = .anonymous)

include cert types compare find inj hanon in
theorem relaxed_stream_pairs :
    Pairs (RecConv (TermInfer RunCmp) RunCmp fe)
      (renameBlockShape r (PublicCheck.shape p w.sort)).recs
      (convOut (renameBlockShape r (PublicCheck.shape p w.sort))
        (fun c => (w.classes.map (renameTargetMajor r id)).getD c default)
        (w.gtys.map (renameExpr r id)) w.read.recCls (w.gens.map (List.map (renameExpr r id)))) := by
  apply pairs_convOut (R := RecConv (TermInfer RunCmp) RunCmp fe)
    (fun c => (w.classes.map (renameTargetMajor r id)).getD c default)
    (renameBlockShape r (PublicCheck.shape p w.sort)).recs
    (w.gtys.map (renameExpr r id)) w.read.recCls (w.gens.map (List.map (renameExpr r id)))
  · simpa only [renameBlockShape, List.length_map] using cert.generatedLengths.1.symm
  · simpa only [renameBlockShape, List.length_map] using cert.records
  · simpa only [renameBlockShape, List.length_map] using cert.generatedLengths.2.symm
  · intro j rc t c gens hr ht hc hg
    change ((PublicCheck.shape p w.sort).recs.map (renameRecShape r))[j]? = some rc at hr
    rw [List.getElem?_map, Option.map_eq_some_iff] at hr ht hg
    obtain ⟨rc0, hr, rfl⟩ := hr
    obtain ⟨t0, ht, rfl⟩ := ht
    obtain ⟨gens0, hg, rfl⟩ := hg
    rw [getD_map_default _ (renameTargetMajor_default r id hanon)]
    have hs := cert.streamRules j rc0 gens0 hr hg
    exact recConv_renamed types compare find inj (cert.streamTypes j rc0 t0 hr ht)
      (cert.ruleShapes j rc0 c hr hc) (cert.majorsFire j rc0 c hr hc)
      (cert.ruleBinders rc0 (List.mem_of_getElem? hr)) hs.1 hs.2

include cert hanon in
theorem relaxed_stream_isK (j : Nat) (rc : RecShape) (c : Nat)
    (hr : (renameBlockShape r (PublicCheck.shape p w.sort)).recs[j]? = some rc)
    (hc : w.read.recCls[j]? = some c) :
    rc.isK = recKExpected (renameBlockShape r (PublicCheck.shape p w.sort))
      ((w.classes.map (renameTargetMajor r id)).getD c default) := by
  change ((PublicCheck.shape p w.sort).recs.map (renameRecShape r))[j]? = some rc at hr
  rw [List.getElem?_map, Option.map_eq_some_iff] at hr
  obtain ⟨rc0, hr, rfl⟩ := hr
  rw [getD_map_default _ (renameTargetMajor_default r id hanon), recKExpected_rename]
  exact cert.recursorK j rc0 c hr hc

include cert types compare find inj hanon in
theorem relaxed_stream_cert {env : Env} {pT : BlockShape} {sort : ConLeche.Level}
    (shape : pT.withSort sort = renameBlockShape r (PublicCheck.shape p w.sort))
    (stage : fe = mkFEnv (consBlockRecsT (pT.withSort sort) 0
      (convOut (pT.withSort sort) (fun c => (w.classes.map (renameTargetMajor r id)).getD c default)
        (w.gtys.map (renameExpr r id)) w.read.recCls (w.gens.map (List.map (renameExpr r id))))
      (ctorEnv env pT sort))) :
    StreamCertConverted (TermInfer RunCmp) RunCmp env pT sort (renameClassRead r w.read)
      (w.classes.map (renameTargetMajor r id)) (w.gtys.map (renameExpr r id))
      (w.gens.map (List.map (renameExpr r id))) := by
  refine ⟨?_, ?_⟩
  · intro j rc c hr hc
    rw [shape] at hr ⊢
    exact relaxed_stream_isK cert hanon j rc c hr hc
  · have hp := relaxed_stream_pairs cert types compare find inj hanon
    rw [stage] at hp
    simpa only [shape, renameClassRead] using hp

end Certificate
end VLean.FamilySoundness.NestedRelaxedStreamBridge
