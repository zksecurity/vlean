import Spec.Rules.Families.NestedPublicApartness
import Proof.Families.NestedRigidIORun
import Proof.Families.NestedPublicNormalizationBridge
import Proof.Families.NestedLiteralWalkRename

/-!
# The public rigid apartness transports to the target checker

`Spec.Rules.Families.NestedPublicApartness` states positive rigid apartness over the encoded stage: heads
that are free variables or staged family constants, syntactic separation, inference by `InferAt`,
and universe readings. This module carries a derivation to the proof's `Apart (TermInfer cmp)` of the
renamed terms, and hence to the checker's `isDefEqCore … = .ok false`, along a global renaming `r`.

The only assumptions are generic callbacks about the target, bundled in `ApartRenaming` (none is a
checker verdict, nor a conversion or `whnf` oracle):

* `hr`: `r` sends the positional constant names to the internal ones, and `inj`: `r` is injective;
* `formers`: every family slot of the stage with a type fact is a stored inductive former of the target
  at the internal name, whose name is no `Nat` operation and not `Nat.zero`;
* `lookups`: the weak stored-lookup relation (`InstRenamedLookups`) between the view and the target;
* `typed`: every public inference `InferAt` of the stage renames to the finite target judgment
  `TermInfer cmp`.

Results: `apartInert_inert` (inert spines), `directApart_direct`, `apartPairAt_pair`,
`apartHeadsAt_headsApart`, `apartAt_apart` / `apartArgsAt_argsApart`, and `apartAt_run_renamed`: the
checker's comparison of the renamed terms answers `false`, at every mode and eagerness.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicApartnessBridge
open VLean.Core.Families.Nested VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedRigidHeads VLean.FamilySoundness.NestedRigidIORun
  VLean.FamilySoundness.NestedTermInference VLean.FamilySoundness.NestedLevelCompare
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups renameLevel_id renameLevels_id)
open VLean.FamilySoundness.NestedStageRigid (StageFormers)
open VLean.Families.NestedLiteralWhnf (NatOpName)
open VLean.FamilySoundness.NestedHeadProbe (headEndsSortB endsSortTeleB endsSortTeleB_sound
  endsSortTeleB_rename headEndsSortB_rename notProofFast_rename)
open VLean.FamilySoundness.NestedPublicNormalizationBridge (endsInSort_eq nonProofHead_eq)

/-- **The generic callbacks of the transport.** -/
structure ApartRenaming (source : VLean.Core.Environment) (stage : VLean.Core.Families.Context)
    (ps : List ConLeche.Name) (view : ConLeche.Env) (r : ConLeche.Name → ConLeche.Name)
    (n : VLean.CoreSoundness.Names) (env' : ConLeche.Env)
    (cmp : VLean.FamilySoundness.NestedRelaxedInference.Cmp) : Prop where
  hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i
  inj : Function.Injective r
  formers : StageFormers stage env' (VLean.CoreSoundness.declarationNames n ps)
  lookups : InstRenamedLookups r view env'
  typed : ∀ d e ty, PublicCheck.InferAt source stage ps view d e ty →
    TermInfer cmp env' d (renameExpr r id e) (renameExpr r id ty)

variable {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
  {ps : List ConLeche.Name} {view : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name}
  {n : VLean.CoreSoundness.Names} {env' : ConLeche.Env}
  {cmp : VLean.FamilySoundness.NestedRelaxedInference.Cmp} {d : Nat}

/-! ## Inert spines -/

theorem natFree_of {C : ConLeche.Name} (hz : C ≠ ConLeche.natZeroName) (hn : ¬ NatOpName C) :
    NatFree C := fun h => h.elim hz hn

/-- **A public inert spine renames to a target inert spine.** -/
theorem apartInert_inert (R : ApartRenaming source stage ps view r n env' cmp) :
    ∀ {x : ConLeche.Expr}, PublicCheck.ApartInert stage x → Inert env' (renameExpr r id x)
  | _, .fvar i type => Inert.fvar i _
  | _, .family i arity provider template us typed inductiveSlot => by
    obtain ⟨⟨cv, caps, found⟩, notNat, notZero⟩ := R.formers i arity template provider typed inductiveSlot
    have e : renameExpr r id (ConLeche.Expr.const (PublicCheck.indexNames.constant i) us) =
        ConLeche.Expr.const (n.constant i) us := by
      simp [renameExpr, renameLevels_id, R.hr]
    rw [e]
    exact Inert.const _ us found (natFree_of notZero notNat)
  | _, .app a head => Inert.app _ (apartInert_inert R head)

/-- A probe-positive inert spine has a head sort. -/
theorem headSort_of_probe {env : ConLeche.Env} {x : ConLeche.Expr} (hi : Inert env x)
    (h : headEndsSortB env x = true) : HeadSort env x := by
  have hg : ∀ {y : ConLeche.Expr}, Inert env y → headEndsSortB env y = headEndsSortB env y.getAppFn := by
    intro y hy
    induction hy with
    | fvar i t => rfl
    | const C us hC hn => rfl
    | app a _ ih => exact ih
  rw [hg hi] at h
  rcases hi.head with ⟨i, t, h1⟩ | ⟨C, us, cv, caps, h1, hC, -⟩
  · refine Or.inl ⟨i, t, h1, ?_⟩
    rw [h1] at h
    exact endsSortTeleB_sound (by simpa [headEndsSortB] using h)
  · refine Or.inr ⟨C, us, cv, caps, h1, hC, ?_⟩
    rw [h1] at h
    simp only [headEndsSortB, hC, ConLeche.ConstantInfo.toConstantVal, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, endsSortTeleB_sound h.2⟩

/-! ## Syntactic separation -/

theorem getAppArgs_length_rename (f a : ConLeche.Expr) :
    (ConLeche.Expr.app (renameExpr r id f) (renameExpr r id a)).getAppArgs.length =
      (ConLeche.Expr.app f a).getAppArgs.length := by
  have := renameExpr_getAppArgs r id (.app f a)
  simp only [renameExpr] at this
  rw [this]
  simp

theorem directApart_direct (inj : Function.Injective r) {x y : ConLeche.Expr}
    (h : PublicCheck.DirectApart x y) : Direct (renameExpr r id x) (renameExpr r id y) := by
  cases h with
  | fvars different => exact Direct.fvars different
  | consts different => exact Direct.consts (fun e => different (inj e))
  | fvarConst => exact Direct.fvarConst
  | constFvar => exact Direct.constFvar
  | fvarApp => exact Direct.fvarApp
  | appFvar => exact Direct.appFvar
  | constApp => exact Direct.constApp
  | appConst => exact Direct.appConst
  | @lengths f a g b different =>
    refine Direct.lengths ?_
    rw [getAppArgs_length_rename, getAppArgs_length_rename]
    exact different

/-! ## Universe readings -/

theorem levelShape_skel {a b : ConLeche.Expr} (h : PublicCheck.LevelShape a b) :
    ∃ k, Skel k (renameExpr r id a) (renameExpr r id b) := by
  induction h with
  | refl e => exact ⟨0, .refl _⟩
  | sort u v levels =>
    refine ⟨0, ?_⟩
    simpa [renameExpr, renameLevel_id] using Skel.sort levels
  | pi _ _ ih1 ih2 =>
    obtain ⟨k1, s1⟩ := ih1
    obtain ⟨k2, s2⟩ := ih2
    exact ⟨_, Skel.pi s1 s2⟩

/-! ## Pairs and head data -/

theorem sort_typed (R : ApartRenaming source stage ps view r n env' cmp) {x : ConLeche.Expr}
    {u : ConLeche.Level} (h : PublicCheck.InferAt source stage ps view d x (.sort u)) :
    TermInfer cmp env' d (renameExpr r id x) (.sort u) := by
  simpa [renameExpr, renameLevel_id] using R.typed d x _ h

theorem apartPairAt_pair (R : ApartRenaming source stage ps view r n env' cmp) {x y : ConLeche.Expr}
    (P : PublicCheck.ApartPairAt source stage ps view d x y) :
    Pair (TermInfer cmp) env' d (renameExpr r id x) (renameExpr r id y) := by
  refine ⟨apartInert_inert R P.left, apartInert_inert R P.right, ?_, ?_, ?_, ?_⟩
  · have h := P.different
    rw [beq_eq_false_iff_ne] at h ⊢
    exact fun e => h (VLean.FamilySoundness.NestedLiteralWalkRename.renameExpr_injective r R.inj e)
  · obtain ⟨u, hu⟩ := P.leftTyped
    exact ⟨u, sort_typed R hu⟩
  · obtain ⟨v, hv⟩ := P.rightTyped
    exact ⟨v, sort_typed R hv⟩
  · rcases Bool.or_eq_true_iff.mp P.nonProof with h | h
    · exact Or.inl (notProofFast_rename R.lookups (by rwa [← nonProofHead_eq]))
    · exact Or.inr (notProofFast_rename R.lookups (by rwa [← nonProofHead_eq]))


theorem apartHeadData_data (R : ApartRenaming source stage ps view r n env' cmp) {h : ConLeche.Expr}
    (H : PublicCheck.ApartHeadData source stage ps view d h) :
    ∃ T u, TermInfer cmp env' d (renameExpr r id h) T ∧ EndsInSort T ∧
      TermInfer cmp env' d T (.sort u) ∧ ConLeche.Level.isEquiv u .zero = some false := by
  obtain ⟨type, u, hty, hends, hsort, hlev⟩ := H
  refine ⟨renameExpr r id type, u, R.typed d h type hty, ?_, sort_typed R hsort, hlev⟩
  apply endsSortTeleB_sound
  rw [endsSortTeleB_rename, ← endsInSort_eq]
  exact hends

theorem apartHeadsAt_headsApart (R : ApartRenaming source stage ps view r n env' cmp)
    {x y : ConLeche.Expr} (H : PublicCheck.ApartHeadsAt source stage ps view d x y) :
    HeadsApart (TermInfer cmp) env' d (renameExpr r id x) (renameExpr r id y) := by
  have ix := apartInert_inert R H.left
  have iy := apartInert_inert R H.right
  refine ⟨ix, iy, ?_, directApart_direct R.inj H.direct, ?_, apartHeadData_data R H.leftData,
    apartHeadData_data R H.rightData⟩
  · have h := H.different
    rw [beq_eq_false_iff_ne] at h ⊢
    exact fun e => h (VLean.FamilySoundness.NestedLiteralWalkRename.renameExpr_injective r R.inj e)
  · rcases Bool.or_eq_true_iff.mp H.nonProof with h | h
    · exact Or.inl (headSort_of_probe ix (headEndsSortB_rename R.lookups (by rwa [← nonProofHead_eq])))
    · exact Or.inr (headSort_of_probe iy (headEndsSortB_rename R.lookups (by rwa [← nonProofHead_eq])))

/-! ## The derivation -/

mutual
/-- **A public apartness derivation renames to the proof's `Apart` of the finite judgment.** -/
theorem apartAt_apart (R : ApartRenaming source stage ps view r n env' cmp) :
    ∀ {x y : ConLeche.Expr}, PublicCheck.ApartAt source stage ps view d x y →
      Apart (TermInfer cmp) env' d (renameExpr r id x) (renameExpr r id y)
  | _, _, .direct pair shape => .direct (apartPairAt_pair R pair) (directApart_direct R.inj shape)
  | x, y, .spine pair heads lengths args => .spine (apartPairAt_pair R pair)
      (by rw [renameExpr_getAppFn, renameExpr_getAppFn, heads])
      (by rw [renameExpr_getAppArgs, renameExpr_getAppArgs]; simp [lengths])
      (by rw [renameExpr_getAppArgs, renameExpr_getAppArgs]; exact apartArgsAt_argsApart R args)
  | _, _, .heads (f := f) (a := a) (g := g) (b := b) pair lengths atoms => by
    have e1 : (ConLeche.Expr.app (renameExpr r id f) (renameExpr r id a)).getAppFn =
        renameExpr r id (ConLeche.Expr.app f a).getAppFn := renameExpr_getAppFn r id (.app f a)
    have e2 : (ConLeche.Expr.app (renameExpr r id g) (renameExpr r id b)).getAppFn =
        renameExpr r id (ConLeche.Expr.app g b).getAppFn := renameExpr_getAppFn r id (.app g b)
    refine .heads (apartPairAt_pair R pair) ?_ ?_
    · rw [getAppArgs_length_rename, getAppArgs_length_rename]; exact lengths
    · rw [e1, e2]; exact apartHeadsAt_headsApart R atoms

theorem apartArgsAt_argsApart (R : ApartRenaming source stage ps view r n env' cmp) :
    ∀ {as bs : List ConLeche.Expr}, PublicCheck.ApartArgsAt source stage ps view d as bs →
      ArgsApart (TermInfer cmp) env' d (as.map (renameExpr r id)) (bs.map (renameExpr r id))
  | _, _, .here apart => .here (apartAt_apart R apart)
  | _, _, .skip same rest => by
    obtain ⟨k, sk⟩ := levelShape_skel (r := r) same
    exact .skip sk (apartArgsAt_argsApart R rest)
end

/-- **The checker's comparison of the renamed terms answers `false`**, at every mode and
eagerness, from the public apartness derivation alone. -/
theorem apartAt_run_renamed (R : ApartRenaming source stage ps view r n env' cmp) {x y : ConLeche.Expr}
    (h : PublicCheck.ApartAt source stage ps view d x y) (mode : ConLeche.CheckMode) (eager : Bool) :
    ConLeche.isDefEqCore mode eager env' d (renameExpr r id x) (renameExpr r id y) = .ok false :=
  Apart.run_termInfer cmp (apartAt_apart R h) mode eager

end VLean.FamilySoundness.NestedPublicApartnessBridge
