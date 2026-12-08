import Spec.Rules.Families.NestedPublicPositiveWalk
import Proof.Families.NestedTypedBlock
import Proof.Families.NestedLiteralRules

/-!
# The positive public walk embeds into the generic typed walk

`WalkAt source stage ps view` is the generic `TypedWalk` at the typing `InferAt source stage ps`, the
normalization `NormalAt stage ps` (the depth is ignored) and the family key `KeyAt`, at the view as
the environment. The ordinary leaf's normalization is used as is; the leaves that read recursion
(`pi`, `hole`, `frameHole`, `cont`) carry the head-only `HeadNormalAt`, which is the first branch of
`NormalAt`. The root and seed certificates embed likewise, at the context of `p.nestCtx`.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open ConLeche VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedTypedWalk
  VLean.Families.NestedTypedRoot VLean.Families.NestedTypedSeeds
open VLean.Core (Environment)
open VLean.Core.Families (Context)

/-- The typing of the positive public walk. -/
def tyAt (source : Environment) (stage : Context) (ps : List ConLeche.Name) :
    VLean.FamilySoundness.NestedInferredStages.Typing :=
  fun view d e ty => InferAt source stage ps view d e ty

/-- Its normalization (the depth is ignored). -/
def nfAt (stage : Context) (ps : List ConLeche.Name) : Normalization :=
  fun view _ e w => NormalAt stage ps view e w

/-- Its family keys. -/
def ktAt (source : Environment) (stage : Context) (ps : List ConLeche.Name) : KeyTyping :=
  fun ctx view d c us ds => KeyAt source stage ps view ctx d c us ds

/-- **The positive public walk is a typed walk.** -/
theorem WalkAt.toTyped {source : Environment} {stage : Context} {ps : List ConLeche.Name}
    {view : ConLeche.Env} {P : NestCtorNf → Prop} {ctx : NestCtx} {n : Nat} {J : PosJR}
    (h : WalkAt source stage ps view P ctx n J) :
    TypedWalk (tyAt source stage ps) (nfAt stage ps) (ktAt source stage ps) P view ctx n J := by
  induction h with
  | const hw hocc => exact .const hw hocc
  | pi _ hw hocc ha hm _ ih => exact .pi (Or.inl hw) hocc ha hm ih
  | hole hw hocc hfn hlo hhi hlen hfree => exact .hole (Or.inl hw) hocc hfn hlo hhi hlen hfree
  | frameHole hw hocc hfn hlo hhi hk hfree har =>
    exact .frameHole (Or.inl hw) hocc hfn hlo hhi hk hfree har
  | cont _ hw hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm _ ih =>
    exact .cont (Or.inl hw) hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm ih
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm _ ih =>
    exact .frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm ih
  | ctorsNil => exact .ctorsNil
  | ctorsCons hnd hcrest hty hrow hm₁ _ hu4 hres hidx hm₂ _ ihtele ihrest =>
    exact .ctorsCons hnd hcrest hty hrow hm₁ ihtele hu4 hres hidx hm₂ ihrest
  | teleNil => exact .teleNil
  | teleCons hm₁ _ hm₃ _ iha ihb => exact .teleCons hm₁ iha hm₃ ihb

theorem AbsCtorAt.toTyped {source : Environment} {stage : Context} {ps : List ConLeche.Name}
    {view : ConLeche.Env} {ctx : NestCtx} {c : ConstantVal × Nat} {nf : ConLeche.Expr}
    (h : AbsCtorAt source stage ps view ctx c nf) :
    AbsCtorTyped (tyAt source stage ps) view ctx c nf := h

theorem RootTeleAt.toTyped {source : Environment} {stage : Context} {ps : List ConLeche.Name}
    {view : ConLeche.Env} {P : NestCtorNf → Prop} {ctx : NestCtx} {holes : List ConLeche.Expr}
    {ctor : ConstantVal × Nat} (h : RootTeleAt source stage ps view P ctx holes ctor) :
    RootTeleTyped (tyAt source stage ps) (nfAt stage ps) (ktAt source stage ps) P view ctx holes ctor := by
  obtain ⟨crest, m, ks, nds, cur, hc, hw, hab⟩ := h
  exact ⟨crest, m, ks, nds, cur, hc, hw.toTyped, hab.toTyped⟩

/-- **The positive root certificate is a typed root certificate**, at the context of the block. -/
theorem RootCertAt.toTyped {source : Environment} {stage : Context} {ps : List ConLeche.Name}
    {view : ConLeche.Env} {P : NestCtorNf → Prop} {p : BlockShape} {params holes : List ConLeche.Expr}
    (h : RootCertAt source stage ps view P p (p.nestCtx params view.find?) params holes) :
    RootCertTyped (tyAt source stage ps) (nfAt stage ps) (ktAt source stage ps) P view p params holes where
  head := h.head
  holesRead := h.holesRead
  uniform := h.uniform
  walk := fun cs hcs => by
    obtain ⟨n, hn, hw⟩ := h.walk cs hcs
    exact ⟨n, hn, hw.toTyped⟩
  fields := fun cs hcs ctor hctor => (h.fields cs hcs ctor hctor).toTyped

/-- **The positive seed certificate is a typed seed certificate.** -/
theorem SeedCertAt.toTyped {source : Environment} {stage : Context} {ps : List ConLeche.Name}
    {view : ConLeche.Env} {P : NestCtorNf → Prop} {ctx : NestCtx} {s : NestKey × Nat}
    (h : SeedCertAt source stage ps view P ctx s) :
    SeedCertTyped (tyAt source stage ps) (nfAt stage ps) (ktAt source stage ps) P view ctx s := by
  obtain ⟨nI, cty, n, grp, hnI, hl, hw, hh, hn⟩ := h
  exact ⟨nI, cty, n, grp, hnI, hl, hw.toTyped, hh, hn⟩

end VLean.Core.Families.Nested.PublicCheck
