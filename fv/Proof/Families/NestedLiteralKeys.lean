import Proof.Families.NestedLiteralInference
import ConLeche.Kernel.Inductives.Positivity

/-!
# A family's telescope, key check and instantiated type, from literal readings

`familyTelescope`, `familyKeyCheck` and `nestInstType` (`Kernel/Inductives/Positivity.lean`) are
the checker's own steps behind `PosDR`'s container and frame rules. None needs a run of the
operations as a premise:

* `familyTelescope` reads the stored type where it shows a telescope ending in a sort
  (`formerDefHeaded = false`), and runs nothing;
* `familyKeyCheck` is `checkSpineAt` over the instantiated stored type: each argument is inferred
  (`LiteralInfer`) and compared with its binder's domain, which is `isDefEq` at an equal pair;
* `nestInstType` reads the container's type, instantiates it at the key's parameters, reads the
  sort the telescope ends in and compares it with the block's (`Level.isEquiv`, positive).

The hypotheses are syntactic readings (`stripPis`, `instPisWith`, `piBinders`, the boolean
occurrence test, stored lookups), `LiteralInfer` derivations and positive level comparisons.
-/

set_option autoImplicit false
namespace VLean.Families.NestedLiteralKeys
open ConLeche VLean.FamilySoundness.NestedLiteralInference

/-! ## The family telescope -/

/-- A stored type that is a telescope ending in a sort shows its telescope. -/
theorem formerDefHeaded_false {cv : ConstantVal} {s : Level} (h : cv.type.piResult = .sort s) :
    formerDefHeaded cv = false := by
  simp [formerDefHeaded, formerResSort, h]

/-- **The family telescope of a stored former that shows it is its stored type**, for any
operations. -/
theorem familyTelescope_literal {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]
    (ops : CheckerOps m) (env : Env) (cv : ConstantVal) (caps : IndCaps)
    (h : formerDefHeaded cv = false) : familyTelescope ops env cv caps = pure cv.type := by
  simp [familyTelescope, h]

/-! ## The family key check -/

/-- **A literal typing of a spine against a telescope**: each argument has exactly its binder's
domain (`LiteralInfer`), the domains instantiated along the spine. -/
inductive SpineTyped (env : Env) (d : Nat) : Expr → List Expr → Prop
  | nil (t : Expr) : SpineTyped env d t []
  | cons (ty body a : Expr) (as : List Expr) (arg : LiteralInfer env d a ty)
      (rest : SpineTyped env d (body.instantiate1 a) as) :
      SpineTyped env d (.forallE ty body) (a :: as)

theorem defeq_self (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (e : Expr) :
    isDefEqCore mode eager env d e e = .ok true := by
  rw [isDefEqCore_unfold]
  simp only [defeqBody, beq_self_eq_true, ite_true]
  rfl

/-- **`checkSpineAt` accepts a literally typed spine.** -/
theorem checkSpineAt_literal (mode : CheckMode) {env : Env} {d : Nat} {t : Expr} {ds : List Expr}
    (h : SpineTyped env d t ds) : checkSpineAt (pureOps mode) env d t ds = .ok () := by
  induction h with
  | nil t => rfl
  | cons ty body a as arg rest ih =>
    have h1 : (pureOps mode).inferType env d a = .ok ty := arg.run mode false
    have h2 : (pureOps mode).isDefEq env d ty ty = .ok true := defeq_self mode false env d ty
    simp only [checkSpineAt, h1, h2, bind, Except.bind, ite_true]
    simpa using ih

/-- **A family at a key is typed**: a stored inductive, the key's levels of its own count, its
type literal, the arguments literally typed against it at those levels. -/
theorem familyKeyCheck_literal (mode : CheckMode) {env : Env} {find? : Name → Option ConstantInfo}
    {d : Nat} {c : Name} {us : List Level} {ds : List Expr} {cv : ConstantVal} {caps : IndCaps}
    (found : find? c = some (.indInfo cv caps)) (arity : us.length = cv.levelParams.length)
    (shows : formerDefHeaded cv = false)
    (typed : SpineTyped env d (cv.type.instantiateLevelParams cv.levelParams us) ds) :
    familyKeyCheck (pureOps mode) env find? d c us ds = .ok () := by
  unfold familyKeyCheck
  rw [found]
  simp only [arity, familyTelescope_literal _ env cv caps shows, bind, Except.bind, pure,
    Except.pure]
  simpa using checkSpineAt_literal mode typed

/-- **A group at a key is typed**, member by member. -/
theorem familyKeyChecks_literal (mode : CheckMode) {env : Env}
    {find? : Name → Option ConstantInfo} {d : Nat} {us : List Level} {ds : List Expr} :
    ∀ cs : List Name,
      (∀ c ∈ cs, ∃ cv caps, find? c = some (.indInfo cv caps) ∧ us.length = cv.levelParams.length ∧
        formerDefHeaded cv = false ∧
        SpineTyped env d (cv.type.instantiateLevelParams cv.levelParams us) ds) →
      familyKeyChecks (pureOps mode) env find? d us ds cs = .ok ()
  | [], _ => rfl
  | c :: cs, h => by
    obtain ⟨cv, caps, found, arity, shows, typed⟩ := h c List.mem_cons_self
    simp only [familyKeyChecks, familyKeyCheck_literal mode found arity shows typed, bind,
      Except.bind]
    exact familyKeyChecks_literal mode cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem piBinders_snd (e : Expr) : e.piBinders.2 = e.piResult := by
  induction e with
  | forallE a b _ ihb => simp [Expr.piBinders, Expr.piResult, ihb]
  | _ => simp [Expr.piBinders, Expr.piResult]

/-- A stored type that ends in a sort at the literal telescope's end. -/
theorem piBinders_sort {e : Expr} {s : Level} (h : e.piResult = .sort s) : e.piBinders.2 = .sort s :=
  (piBinders_snd e).trans h

/-! ## The instantiated container type -/

/-- **The instantiated container type, from literal readings.** The container is a stored
inductive found in the context at the key's level count, its stored type shows its telescope,
binds the key's parameters, and its instantiation at them (`instPisWith`) is a telescope ending
in a sort `s` whose binders name no member or hole below `hi`; `s` is positively
`Level.isEquiv` to the block's. Then `nestInstType` returns the index count and that
instantiation, for any operations: it runs none. -/
theorem nestInstType_literal (ctx : NestCtx) (ops : CheckerOps CheckM) (env : Env) (hi : Nat)
    (key : NestKey) {cvC : ConstantVal} {capsC : IndCaps} {ty : Expr} {s : Level}
    (found : ctx.find? key.cname = some (.indInfo cvC capsC))
    (arity : key.lvls.length = cvC.levelParams.length) (shows : formerDefHeaded cvC = false)
    (binds : (cvC.type.stripPis key.ds.length).isSome = true)
    (inst : instPisWith key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) = some ty)
    (sortEnd : ty.piBinders.2 = .sort s)
    (noMember : (ty.piBinders.1.any fun b => b.nestOcc ctx.names ctx.nP hi) = false)
    (same : Level.isEquiv s ctx.sort = some true) :
    nestInstType ctx ops env hi key = .ok (ty.piBinders.1.length, ty) := by
  unfold nestInstType
  simp only [found, unwrapOr, familyTelescope_literal ops env cvC capsC shows, arity, binds, inst,
    sortEnd, noMember, same, liftFueled, bind, Except.bind, pure, Except.pure]
  simp

end VLean.Families.NestedLiteralKeys
