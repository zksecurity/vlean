import Spec.Rules.Families.NestedPublicWalk
import Proof.Families.NestedLiteralWalkLift
import Proof.Families.NestedLiteralRules

/-!
The index-based public walk uses positive inference and inertness leaves.
This module places those leaves into the proof-side walk whose renaming
theorem establishes the actual pure checker run. No checker equation is
assumed when converting the certificate.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open ConLeche VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLiteralWalkLift
  VLean.TermAdmission.PublicRename VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedLiteralRename VLean.FamilySoundness.NestedLiteralWalkRename
  VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralWhnf
  VLean.Families.NestedLiteralWalkRows

theorem Infer.toLiteral {env : Env} {d : Nat} {e ty : ConLeche.Expr}
    (h : Infer env d e ty) : LiteralInfer env d e ty := by
  induction h with
  | sort d u => exact .sort d u
  | fvar d i ty scope => exact .fvar d i ty scope
  | const d n us ci stored arity => exact .const d n us ci stored arity
  | app d f a dom body _ _ ihf iha => exact .app d f a dom body ihf iha
  | pi d dom body u v _ _ ihd ihr => exact .pi d dom body u v ihd ihr
  | lam d dom body ty u _ _ ihd ihr => exact .lam d dom body ty u ihd ihr

theorem SpineInfer.toSpineTyped {env : Env} {d : Nat} {t : ConLeche.Expr}
    {ds : List ConLeche.Expr} (h : SpineInfer env d t ds) :
    VLean.Families.NestedLiteralKeys.SpineTyped env d t ds := by
  induction h with
  | nil t => exact .nil t
  | cons ty body a as arg _ ih => exact .cons ty body a as arg.toLiteral ih

theorem InstLit.toNestInstLit {ctx : NestCtx} {hi : Nat} {key : NestKey}
    {nI : Nat} {cty : ConLeche.Expr} (h : InstLit ctx hi key nI cty) :
    VLean.Families.NestedLiteralWalk.NestInstLit ctx hi key nI cty := h

theorem FamilyKeyLit.toLiteral {ctx : NestCtx} {env : Env} {d : Nat} {c : Name}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h : FamilyKeyLit ctx env d c us ds) :
    VLean.Families.NestedLiteralWalk.FamilyKeyLit ctx env d c us ds := by
  obtain ⟨cv, caps, found, arity, shows, typed⟩ := h
  exact ⟨cv, caps, found, arity, shows, typed.toSpineTyped⟩

def ContainerInert (inert : ConLeche.Expr → Prop) (e : ConLeche.Expr) : Prop :=
  inert e ∧ ∃ c us, e.getAppFn = .const c us

theorem Walk.toQ {inert : ConLeche.Expr → Prop} {P : NestCtorNf → Prop}
    {env : Env} {ctx : NestCtx} {n : Nat} {J : PosJR}
    (h : Walk inert P env ctx n J) : LiteralWalkQ inert (ContainerInert inert) P env ctx n J := by
  induction h with
  | const hlit hocc => exact .const hlit hocc
  | pi hocc ha hm _ ih => exact .pi hocc ha hm ih
  | hole hlit hocc hfn hlo hhi hlen hfree =>
      exact .hole hlit hocc hfn hlo hhi hlen hfree
  | frameHole hlit hocc hfn hlo hhi hk hfree har =>
      exact .frameHole hlit hocc hfn hlo hhi hk hfree har
  | cont hlit hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm _ ih =>
      exact .cont ⟨hlit, _, _, hfn⟩ hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI.toNestInstLit
        hact hhead hm ih
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm _ ih =>
      exact .frame hne hhd hhdC hnd
        (fun p hp => let ⟨nI, hi⟩ := hinst p hp; ⟨nI, hi.toNestInstLit⟩)
        hblk hgrp hctors (fun p hp => (hkty p hp).toLiteral) hm ih
  | ctorsNil => exact .ctorsNil
  | ctorsCons hnd hcrest hinfer hrow hm₁ _ hu4 hres hidx hm₂ _ ihtele ihrest =>
      exact .ctorsCons hnd hcrest hinfer.toLiteral hrow hm₁ ihtele hu4 hres hidx hm₂ ihrest
  | teleNil => exact .teleNil
  | teleCons hm₁ _ hm₃ _ iha ihb => exact .teleCons hm₁ iha hm₃ ihb

theorem Walk.rename {inert : ConLeche.Expr → Prop} {P P' : NestCtorNf → Prop}
    {env env' : Env} {ctx : NestCtx} {find' : Name → Option ConstantInfo}
    (c : Name → Name) (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
    (hquot : QuotAvoid c ctx.find?) (hI : InstRenamedLookups c env env')
    (hF : FamilyLookups c ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    (hInert : ∀ e, inert e → WalkWhnf env' (renameExpr c id e))
    (hrow : ∀ e, P e → P' (renameNf c e)) {n : Nat} {J : PosJR}
    (h : Walk inert P env ctx n J) :
    LiteralWalkP P' env' (renameCtx c find' ctx) n (renameJR c J) := by
  apply LiteralWalkQ.rename inj hanon hquot hI hInert ?_ hF hR hrow h.toQ
  intro e he
  obtain ⟨he, k, us, head⟩ := he
  rcases hInert e he with lit | free
  · exact lit
  · obtain ⟨i, ty, hf⟩ := free.head
    rw [renameExpr_getAppFn, head] at hf
    cases hf

end VLean.Core.Families.Nested.PublicCheck
