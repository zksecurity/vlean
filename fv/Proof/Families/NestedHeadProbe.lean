import Proof.Families.NestedRigidHeads
import Proof.Families.NestedLiteralRename

/-!
# A positive head probe for the proof-irrelevance reading

`headEndsSortB env e` decides, from the stored head alone, that `notProofFast` reads `e` as a
non-proof: the head (under `app` functions and `λ`/`let` bodies, exactly as `proofPW` strips them) is
a sort, a `∀` or a literal, a free variable whose annotation is a `∀` telescope ending in a sort, or a
stored constant at its own number of levels whose type is such a telescope. The levels never matter:
a telescope ending in a sort reads as `never` at every substitution.

* `headEndsSortB_sound`: success gives `notProofFast env.find? env.findTable? e = true`.
* `headEndsSortB_rename`: success transports along a renaming under the weak lookups
  `InstRenamedLookups c env env'` (the instantiated types agree), hence so does `notProofFast`.
No projection, table or checker verdict is consulted.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedHeadProbe
open ConLeche VLean.TermAdmission.PublicRename VLean.FamilySoundness.NestedRigidHeads
  VLean.FamilySoundness.NestedLiteralRename

/-- A `∀` telescope ending in a sort, decided. -/
def endsSortTeleB : ConLeche.Expr → Bool
  | .sort _ => true
  | .forallE _ b => endsSortTeleB b
  | _ => false

theorem endsSortTeleB_sound : ∀ {T : ConLeche.Expr}, endsSortTeleB T = true → EndsInSort T
  | .sort u, _ => .sort u
  | .forallE a b, h => .pi a b (endsSortTeleB_sound (by simpa [endsSortTeleB] using h))
  | .bvar _, h | .fvar _ _, h | .const _ _, h | .app _ _, h | .lam _ _, h | .letE _ _ _, h
  | .lit _, h | .proj _ _ _, h => by simp [endsSortTeleB] at h

/-- **The head probe.** -/
def headEndsSortB (env : Env) : ConLeche.Expr → Bool
  | .sort _ | .forallE _ _ | .lit _ => true
  | .fvar _ ty => endsSortTeleB ty
  | .const c us =>
    match env.find? c with
    | some ci => us.length == ci.toConstantVal.levelParams.length && endsSortTeleB ci.toConstantVal.type
    | none => false
  | .app f _ => headEndsSortB env f
  | .lam _ b => headEndsSortB env b
  | .letE _ _ b => headEndsSortB env b
  | .bvar _ | .proj _ _ _ => false

theorem proofPW_headEndsSort {env : Env} :
    ∀ {e : ConLeche.Expr}, headEndsSortB env e = true →
      proofPW env.find? env.findTable? e = some .never
  | .sort _, _ => rfl
  | .forallE _ _, _ => rfl
  | .lit _, _ => rfl
  | .fvar _ ty, h => by
    simp only [proofPW, headProofPW]
    exact typeSortPW_never _ (endsSortTeleB_sound (by simpa [headEndsSortB] using h))
  | .const c us, h => by
    simp only [headEndsSortB] at h
    cases hc : env.find? c with
    | none => simp [hc] at h
    | some ci =>
      simp only [hc, Bool.and_eq_true, beq_iff_eq] at h
      simp only [proofPW, headProofPW, hc, h.1, ↓reduceIte]
      rw [typeSortPW_never _ (endsSortTeleB_sound h.2)]
      simp [Level.substPW, PropWhen.bindZ]
  | .app f _, h => by
    simp only [proofPW]; exact proofPW_headEndsSort (by simpa [headEndsSortB] using h)
  | .lam _ b, h => by
    simp only [proofPW]; exact proofPW_headEndsSort (by simpa [headEndsSortB] using h)
  | .letE _ _ b, h => by
    simp only [proofPW]; exact proofPW_headEndsSort (by simpa [headEndsSortB] using h)
  | .bvar _, h | .proj _ _ _, h => by simp [headEndsSortB] at h

/-- **The probe is sound for `notProofFast`.** -/
theorem headEndsSortB_sound {env : Env} {e : ConLeche.Expr} (h : headEndsSortB env e = true) :
    notProofFast env.find? env.findTable? e = true := by
  unfold ConLeche.notProofFast
  rw [proofPW_headEndsSort h]
  simp [PropWhen.isProp]

/-! ## Shape invariance -/

theorem endsSortTeleB_instantiate (ks : List Name) (us : List ConLeche.Level) :
    ∀ T : ConLeche.Expr, endsSortTeleB (T.instantiateLevelParams ks us) = endsSortTeleB T
  | .sort _ => rfl
  | .forallE a b => by simp [Expr.instantiateLevelParams, endsSortTeleB, endsSortTeleB_instantiate ks us b]
  | .bvar _ | .fvar _ _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => by
    simp [Expr.instantiateLevelParams, endsSortTeleB]

theorem endsSortTeleB_rename (c : Name → Name) :
    ∀ T : ConLeche.Expr, endsSortTeleB (renameExpr c id T) = endsSortTeleB T
  | .sort _ => rfl
  | .forallE a b => by simp [renameExpr, endsSortTeleB, endsSortTeleB_rename c b]
  | .bvar _ | .fvar _ _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => by
    simp [renameExpr, endsSortTeleB]

/-- **The probe transports along a renaming** under the weak lookups. -/
theorem headEndsSortB_rename {c : Name → Name} {env env' : Env} (hI : InstRenamedLookups c env env') :
    ∀ {e : ConLeche.Expr}, headEndsSortB env e = true → headEndsSortB env' (renameExpr c id e) = true
  | .sort _, _ => rfl
  | .forallE _ _, _ => rfl
  | .lit _, _ => rfl
  | .fvar i ty, h => by
    simpa [renameExpr, headEndsSortB, endsSortTeleB_rename] using h
  | .const C us, h => by
    simp only [headEndsSortB] at h
    cases hc : env.find? C with
    | none => simp [hc] at h
    | some ci =>
      simp only [hc, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨ci', hit, hlen, hty⟩ := hI C ci hc
      have h0 := hty us h.1
      have e1 : endsSortTeleB ci'.toConstantVal.type = true := by
        have := congrArg endsSortTeleB h0
        rw [endsSortTeleB_instantiate, endsSortTeleB_rename, endsSortTeleB_instantiate] at this
        rw [this]; exact h.2
      simp only [renameExpr, headEndsSortB, hit, List.length_map, hlen, Bool.and_eq_true,
        beq_iff_eq, e1, and_true]
      exact h.1
  | .app f a, h => by
    simp only [renameExpr, headEndsSortB]
    exact headEndsSortB_rename hI (by simpa [headEndsSortB] using h)
  | .lam t b, h => by
    simp only [renameExpr, headEndsSortB]
    exact headEndsSortB_rename hI (by simpa [headEndsSortB] using h)
  | .letE t v b, h => by
    simp only [renameExpr, headEndsSortB]
    exact headEndsSortB_rename hI (by simpa [headEndsSortB] using h)
  | .bvar _, h | .proj _ _ _, h => by simp [headEndsSortB] at h

/-- **A source probe gives the target `notProofFast` of the renamed term.** -/
theorem notProofFast_rename {c : Name → Name} {env env' : Env} (hI : InstRenamedLookups c env env')
    {e : ConLeche.Expr} (h : headEndsSortB env e = true) :
    notProofFast env'.find? env'.findTable? (renameExpr c id e) = true :=
  headEndsSortB_sound (headEndsSortB_rename hI h)

end VLean.FamilySoundness.NestedHeadProbe
