import Proof.Families.NestedLiteralWalkRows

/-!
# The seeds, walked from literal frame certificates

After the root frame, the check walks every outside class (`nestSeeds`): each seed's container
instance is met at the empty frame stack, its instantiated type is read (`nestInstType`), and
`nestContKey` either hits the cache or walks the instance's frame at the seed's own fuel. A
`SeedCert` supplies, per seed, the literal data: the container instance's type (`NestInstLit`),
the parameter count, and a literal frame walk (`LiteralWalkP`, rows with `P`) within the seed's
fuel. `nestSeeds_literalRows` shows the seeds run from every state with active list empty and
rows with `P`, keeping `P`.
-/

set_option autoImplicit false
namespace VLean.Families.NestedLiteralSeeds
open ConLeche VLean.Families.NestedLiteralKeys VLean.Families.NestedLiteralWalk
  VLean.Families.NestedLiteralWalkRows

/-- The walk stack of a seed (no enclosing frames) is empty. -/
theorem nestWalkStack_nil (ctx : NestCtx) (ds : List Expr) : nestWalkStack ctx [] ds = [] := by
  unfold nestWalkStack
  split <;> rfl

/-- **The literal certificate of one seed.** -/
def SeedCert (P : NestCtorNf → Prop) (env : Env) (ctx : NestCtx) (s : NestKey × Nat) : Prop :=
  ∃ (nI : Nat) (cty : Expr) (n : Nat) (grp : List (Name × Expr)),
    NestInstLit ctx (ctx.hiAt 0) s.1 nI cty ∧ s.1.ds.length = s.2 ∧
    LiteralWalkP P env ctx n (.frame [] [] s.1.lvls s.1.ds grp) ∧
    (grp.headD default).1 = s.1.cname ∧
    n ≤ s.1.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack

/-- **The seeds run on their literal certificates**, from every state with empty active list
whose rows satisfy `P`, and keep `P`. -/
theorem nestSeeds_literalRows {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}
    (seeds : List (NestKey × Nat)) :
    ∀ (st : NestState), RInvP P st [] →
      (∀ s ∈ seeds, SeedCert P env ctx s) →
      ∃ st', nestSeeds (pureOps .verified) env ctx seeds st = .ok st' ∧ RInvP P st' [] := by
  induction seeds with
  | nil => intro st hI _; exact ⟨st, rfl, hI⟩
  | cons s ks ih =>
    intro st hI hall
    obtain ⟨key, nPc⟩ := s
    obtain ⟨nI, cty, n, grp, hnI, hnPc, hfr, hhead, hn⟩ := hall (key, nPc) List.mem_cons_self
    have hrun : RunOKP P env ctx n (.frame [] [] key.lvls key.ds grp) := literalWalkP_run hfr
    have hfr' : LiteralWalkP P env ctx n
        (.frame [] (nestWalkStack ctx [] key.ds) key.lvls key.ds grp) := by
      rw [nestWalkStack_nil]; exact hfr
    have hFR : FrameRunP P (pureOps .verified) env ctx
        (nestPos (pureOps .verified) env ctx
          (key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack)) [] (nestWalkStack ctx [] key.ds)
        key.lvls key.ds grp := by
      rw [nestWalkStack_nil]
      exact hrun _ hn
    have hnew := newOkP_of hfr' hhead hFR
    have hnI' : nestInstType (m := CheckM) ctx (pureOps .verified) env (ctx.hiAt ([] : List NestHole).length)
        ⟨key.cname, key.lvls, key.ds⟩ = .ok (nI, cty) := hnI.run _ env
    have hact : (⟨key.cname, key.lvls, key.ds⟩ : NestKey) ∉ ([] : List NestKey) := by simp
    obtain ⟨k, st₁, hk, -, hI₁⟩ := nestContKey_okP (P := P) (kb := 0) (c := key.cname)
      (us := key.lvls) (ds := key.ds) (nPc := nPc) (nI := nI) (cty := cty) hI hnPc hnI' hact hnew
    obtain ⟨st', hs, hI'⟩ := ih st₁ hI₁ (fun s' hs' => hall s' (List.mem_cons_of_mem _ hs'))
    refine ⟨st', ?_, hI'⟩
    show (do
      let F := key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack
      let (_, cty) ← nestInstType ctx (pureOps .verified) env (ctx.hiAt 0) key
      let (_, st) ← nestContKey ctx (pureOps .verified) env
        (nestPos (pureOps .verified) env ctx F) [] 0 key.cname key.lvls key.ds nPc cty st
      nestSeeds (pureOps .verified) env ctx ks st) = .ok st'
    have h1 : nestInstType ctx (pureOps .verified) env (ctx.hiAt 0) key = .ok (nI, cty) :=
      hnI.run _ env
    simp only [h1, bind, Except.bind]
    rw [hk]
    simp only []
    exact hs

end VLean.Families.NestedLiteralSeeds
