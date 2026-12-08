import Proof.Families.NestedTypedGenerator
import Proof.Families.NestedBinderComparison

/-!
# The generated recursor types when the stream's type differs from the generated one

`classRecTyOk` generates the recursor's type `gty = classGenRecTy g c`, checks it as a constant under
the record's name and level parameters (`classConstOk`, the generated constant `cvG`), and requires
the stream's checked type to be definitionally equal to it (`isDefEq cvRi.type cvG.type`). The earlier
stages assume the two are syntactically equal. Here the stream's type may differ: the second premise
is a positive finite conversion certificate `convB` (`NestedBinderComparison`) between the stream's
type and the generated one, at a fixed fuel not above the checker's. The generated constant has its
own guards and its own typing `Ty`, separate from the stream's. The output is the generated constant.
No certificate field is a run of a checker operation; `TypingRun Ty` is a proof-side parameter.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedConvertedRecTypes
open ConLeche VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedTypedGenerator
  VLean.FamilySoundness.NestedBinderComparison
open VLean.FamilySoundness.NestedLiteralInference (ConstantSyntax)

/-- **One recursor's generated type, accepted** with the stream's type related to it by a positive
conversion certificate. The generated constant `{ rc.cvR with type := gty }` has its own guards and a
typing `Ty` as a sort. -/
theorem classRecTyOk_of_conv {Ty : Typing} (typed : TypingRun Ty) {env : Env} {g : ClassGen} {k : Nat}
    {rc : RecShape} {c : Nat} {cvRi : ConstantVal} {gty : ConLeche.Expr} {u : ConLeche.Level} {F : Nat}
    (shape : rc.tgt = (g.cls.getD c default).member.getD k ∧ rc.rP = g.nP + g.slots.length ∧
      rc.mI = rc.rP + (g.cls.getD c default).nIdx)
    (ty : classGenRecTy g c = some gty)
    (guards : ConstantSyntax env { rc.cvR with type := gty })
    (typing : Ty env 0 gty (.sort u))
    (hF : F ≤ 4611686018427387904) (conv : convB env F 0 cvRi.type gty = true) :
    classRecTyOk (pureOps .verified) (mkFEnv env) g k rc cvRi c = .ok { rc.cvR with type := gty } := by
  obtain ⟨htgt, hrP, hmI⟩ := shape
  have hconst := classConstOk_of_typed typed guards typing
  have hdefeq : (pureOps .verified).isDefEq (mkFEnv env).env 0 cvRi.type gty = .ok true :=
    convB_sound_of_le env false F 0 _ _ hF conv
  simp only [classRecTyOk, htgt, hrP, hmI, ty, unwrapOr, classRecTyCheck, beq_self_eq_true,
    Bool.and_self, ite_true, pure_bind, hconst, hdefeq]
  rfl


/-- **Every recursor's generated type, accepted** with a conversion certificate per recursor: the
output is the generated constants, the stream's records with the generated types. -/
theorem classRecTysOk_of_conv {Ty : Typing} (typed : TypingRun Ty) {env : Env} {g : ClassGen} {k F : Nat}
    (hF : F ≤ 4611686018427387904) :
    ∀ (rcs : List RecShape) (cvs : List ConstantVal) (cs : List Nat) (gtys : List ConLeche.Expr),
    rcs.length = cvs.length → rcs.length = cs.length → rcs.length = gtys.length →
    (∀ (r : Nat) rc cvRi c t, rcs[r]? = some rc → cvs[r]? = some cvRi → cs[r]? = some c →
      gtys[r]? = some t →
      (rc.tgt = (g.cls.getD c default).member.getD k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧
      classGenRecTy g c = some t ∧ ConstantSyntax env { rc.cvR with type := t } ∧
      (∃ u, Ty env 0 t (.sort u)) ∧ convB env F 0 cvRi.type t = true) →
    classRecTysOk (pureOps .verified) (mkFEnv env) g k rcs cvs cs =
      .ok ((rcs.zip gtys).map fun q => { q.1.cvR with type := q.2 })
  | [], [], [], [], _, _, _, _ => by simp [classRecTysOk, pure, Except.pure]
  | rc :: rcs, cvRi :: cvs, c :: cs, t :: gtys, h1, h2, h3, h => by
    obtain ⟨hs, hty, hg, ⟨u, hu⟩, hc⟩ := h 0 rc cvRi c t rfl rfl rfl rfl
    have hhead := classRecTyOk_of_conv typed hs hty hg hu hF hc
    have htail := classRecTysOk_of_conv typed (k := k) hF rcs cvs cs gtys (by simpa using h1)
      (by simpa using h2) (by simpa using h3)
      (fun r rc' cv' c' t' a b c'' d => h (r + 1) rc' cv' c' t' (by simpa using a) (by simpa using b)
        (by simpa using c'') (by simpa using d))
    simp [classRecTysOk, hhead, htail, bind, Except.bind, pure, Except.pure]
  | [], [], [], _ :: _, _, _, h3, _ => by simp at h3
  | [], [], _ :: _, _, _, h2, _, _ => by simp at h2
  | [], _ :: _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3, _ => by simp at h3


/-- The certificate is reflexive, so the generated type may equal the stream's (the earlier case). -/
theorem convB_refl (env : Env) (f d : Nat) (a : ConLeche.Expr) : convB env f d a a = true := by
  have h : (a == a) = true := by simp
  by_cases hp : ∃ g t x t' x', f = g + 1 ∧ a = ConLeche.Expr.forallE t x ∧ a = ConLeche.Expr.forallE t' x'
  · obtain ⟨g, t, x, t', x', rfl, rfl, h2⟩ := hp
    rw [convB_pi]
    simp [h]
  · rw [convB_flat env f d a a hp]
    simp [h]

end VLean.FamilySoundness.NestedConvertedRecTypes
