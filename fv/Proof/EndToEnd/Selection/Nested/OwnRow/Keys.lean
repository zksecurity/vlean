import Proof.Families.NestedSelectedOwn
import Spec.Rules.Families.NestedPublicPositiveWalk
import Spec.Rules.Families.NestedPublicSelection

/-! A root or seed frame reads its own class key. The constructors of a seed
are walked with extra holes. The parameters stay below the extra holes, so
the readback at the empty stack still applies. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested.OwnRow
open Core.Families.Nested.PublicCheck ConLeche ConLeche.Model
open VLean.Families.NestedOwnRows VLean.FamilySoundness.NestedSelectedOwn

private theorem pairs {v : Env} {f : ConLeche.Expr → ConLeche.Expr} {ps : List ConLeche.Expr} :
    ∀ as bs : List ConLeche.Expr, (∀ a ∈ as, a.bvarB = 0 ∧ a.fvarB ≤ ps.length) →
      ErasedEqs as bs → PairsLit v f ps as bs
  | [], [], _, _ => ⟨rfl, by simp⟩
  | a :: as, b :: bs, ranges, ⟨same,rest⟩ => by
    obtain ⟨h0,hf⟩ := ranges a List.mem_cons_self
    obtain ⟨hr,hb⟩ := ConLeche.Expr.ErasedEq.ranges same
    have hfb : b.fvarB = a.fvarB := by rw [ConLeche.Expr.fvarB_eq, ConLeche.Expr.fvarB_eq, hr]
    have hbb : b.bvarB = a.bvarB := by rw [ConLeche.Expr.bvarB_eq, ConLeche.Expr.bvarB_eq, hb]
    have tail := pairs (v := v) (f := f) (ps := ps) as bs
      (fun x hx => ranges x (List.mem_cons_of_mem _ hx)) rest
    refine ⟨by simp [tail.1], ?_⟩
    rintro (_|i) x y hx hy
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst x y
      exact ⟨h0, by omega, hf, by omega, Or.inl (by rw [targetCanonParams_eq_of_erasedEq same hf])⟩
    · exact tail.2 i x y hx hy
  | [], _ :: _, _, he => by simp [ErasedEqs] at he
  | _ :: _, [], _, he => by simp [ErasedEqs] at he

theorem matches_key {v : Env} {sh : BlockShape} {ts : List ConLeche.Expr} {M : TargetMajor}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr} (lv : M.lvls = us)
    (ranges : ∀ a ∈ M.ds, a.bvarB = 0 ∧ a.fvarB ≤ M.pfvs.length) (same : ErasedEqs M.ds ds) :
    KeyMatch v sh ts M us ds :=
  ⟨lv ▸ isEquivList_self _, pairs _ _ ranges same⟩

variable {ctx : NestCtx} {holes : List ConLeche.Expr}

private theorem key_var (root : NestRootOk ctx) (read : nestHoles ctx = some holes)
    {i : Nat} {ty : ConLeche.Expr} (hi : i < ctx.hiAt 0) :
    ((ConLeche.Expr.fvar i ty).replaceFVars (nestKeyMap ctx.params holes)).fvarsBelow (ctx.hiAt 0) := by
  simp only [ConLeche.Expr.replaceFVars, nestKeyMap, root.1]
  split
  · next lt =>
    have get := List.getElem?_eq_getElem (show i < ctx.params.length by rwa [root.1])
    rw [get, Option.getD_some]
    obtain ⟨j,t,eq,small⟩ := root.2 _ (List.getElem_mem _)
    rw [eq]
    simp only [ConLeche.Expr.fvarsBelow, NestCtx.hiAt]
    omega
  · next ge =>
    obtain ⟨cv,t,_,_,get⟩ := nestHoles_getElem? read (t := i - ctx.nP)
      (by simp only [NestCtx.hiAt] at hi; omega)
    rw [get, Option.getD_some]
    simp only [ConLeche.Expr.fvarsBelow]
    omega

private theorem seed_term (root : NestRootOk ctx) (read : nestHoles ctx = some holes)
    {x : ConLeche.Expr} (bound : x.fvarsBelow ctx.nP) :
    ((x.replaceApps (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).replaceFVars
      (nestKeyMap ctx.params holes)).fvarsBelow (ctx.hiAt 0) := by
  let f := nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP
  let g := nestKeyMap ctx.params holes
  have node (e t : ConLeche.Expr) (ok : (t.replaceFVars g).fvarsBelow (ctx.hiAt 0)) :
      (((e.appHole? f 0 ctx.nP).getD t).replaceFVars g).fvarsBelow (ctx.hiAt 0) := by
    cases hit : e.appHole? f 0 ctx.nP with
    | none => exact ok
    | some y =>
      obtain ⟨p,_,im⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨m,hm,_,_,rfl⟩ := nestCanonSub_some im
      exact key_var root read (by simp only [NestCtx.hiAt]; omega)
  induction x with
  | fvar i t =>
    have lt : i < ctx.nP := bound
    exact key_var root read (by simp only [NestCtx.hiAt]; omega)
  | const => exact node _ _ trivial
  | app _ _ ih ih' => exact node _ _ ⟨ih bound.1, ih' bound.2⟩
  | lam _ _ ih ih' | forallE _ _ ih ih' => exact ⟨ih bound.1, ih' bound.2⟩
  | letE _ _ _ it iv ib => exact ⟨it bound.1, iv bound.2.1, ib bound.2.2⟩
  | proj _ _ _ ih => exact ih bound
  | sort | lit | bvar => trivial

theorem seed_bounds (root : NestRootOk ctx) (read : nestHoles ctx = some holes)
    {I : Name} {us : List ConLeche.Level} {ds : List ConLeche.Expr} {np : Nat}
    (ranges : ∀ x ∈ ds, x.fvarsBelow ctx.nP) :
    ∀ x ∈ (nestSeedOf ctx holes I us ds np).1.ds, x.fvarB ≤ ctx.hiAt 0 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [ConLeche.Expr.fvarB_eq]
  exact ConLeche.Expr.fvarsBelow_iff.mp (seed_term root read (ranges y hy))

end VLean.EndToEnd.Selection.Nested.OwnRow
