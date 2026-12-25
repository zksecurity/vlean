import Proof.EndToEnd.Selection.Nested.OwnRow.Keys
import Proof.Families.NestedWalkedTypedBlock

/-! Every constructor of a class has a row in the positive walk at the
class's own key. This only uses the two immediate frames of the certificate,
with no execution of the declaration checker. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested.OwnRow
open Core Core.Families Core.Families.Nested.PublicCheck ConLeche ConLeche.Model
open VLean.Families.NestedOwnRows VLean.FamilySoundness.NestedSelectedOwn
variable {s : Environment} {Γ : Context} {ps : List Name} {v env : Env}
  {P : NestCtorNf → Prop} {ctx : NestCtx} {x : ConstantVal × Nat}

private theorem of_ctors {act : List NestKey} {prog : List NestHole} {hi : Nat}
    {us : List ConLeche.Level} {ds holes : List ConLeche.Expr} {names : List Name}
    {cs : List (ConstantVal × Nat)} {n : Nat}
    (walk : WalkAt s Γ ps v P ctx n (.ctors act prog hi us ds names holes cs))
    (inside : x ∈ cs) : ∃ nds cur, P (nestCtorNf ctx prog hi us ds x.1 nds cur) := by
  induction cs generalizing n with
  | nil => cases inside
  | cons y ys ih =>
    cases walk with
    | ctorsCons _ _ _ row _ _ _ _ _ _ more =>
      rcases List.mem_cons.mp inside with rfl | mem
      · exact ⟨_,_,row⟩
      · exact ih more mem

private theorem of_seed {seed : NestKey × Nat} {cs : List (ConstantVal × Nat)}
    (walk : SeedCertAt s Γ ps v P ctx seed)
    (container : nestContainer ctx seed.1.cname = some (seed.2,cs))
    (bound : ∀ a ∈ seed.1.ds, a.fvarB ≤ ctx.hiAt 0) (inside : x ∈ cs) :
    ∃ e, P e ∧ e.ctor = x.1.name ∧ e.lvls = seed.1.lvls ∧
      e.ds = seed.1.ds.map (nodeRb ctx []) := by
  obtain ⟨_,_,_,grp,_,len,frame,head,_⟩ := walk
  cases frame with
  | frame _ _ _ _ _ _ all ctors _ _ walk =>
    have mem : seed.1.cname ∈ grp.map (·.1) := by rw [all,head]; exact List.mem_cons_self
    rw [← len] at container
    obtain ⟨nds,cur,row⟩ := of_ctors walk (groupCtors_mem ctors mem container _ inside)
    exact ⟨_, row, seedEntry_form _ _ _ _ _ nds cur bound⟩

theorem of_major {sh : BlockShape} {params holes : List ConLeche.Expr}
    {Ms : List TargetMajor} {M : TargetMajor} {k : ClassKey} {table : Env}
    (root : RootCertAt s Γ ps v P sh (sh.nestCtx params env.find?) params holes)
    (seeds : ∀ seed ∈ classSeeds (sh.nestCtx params env.find?) holes Ms,
      SeedCertAt s Γ ps v P (sh.nestCtx params env.find?) seed)
    (major : MajorLiteral (mkFEnv env) sh params k M)
    (mem : M ∈ Ms) (ctor : x ∈ M.ctors) :
    ∃ e, P e ∧ e.ctor = x.1.name ∧ KeyMatch table sh (sh.formers.map (·.type)) M e.lvls e.ds := by
  let ctx := sh.nestCtx params env.find?
  obtain ⟨cv,_,_,opened⟩ := root.head
  have good : NestRootOk ctx := nestRootOk_of_open opened
  have length : params.length = sh.nP := good.1
  cases major with
  | member I us args t m _ get levels =>
    have listed : m.ctors ∈ sh.memberCtors := List.mem_map_of_mem (List.mem_of_getElem? get)
    obtain ⟨_,_,walk⟩ := root.walk _ listed
    obtain ⟨nds,cur,row⟩ := of_ctors walk ctor
    refine ⟨_,row,rfl,matches_key levels (fun a ha => params_scope opened a (List.mem_of_mem_take ha)) ?_⟩
    change ErasedEqs (params.take sh.nP) (nestCtorNf ctx [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params x.1 nds cur).ds
    rw [rootEntry_form good x nds cur]
    have eq : params.take sh.nP = params := by rw [← length]; exact List.take_length
    change ErasedEqs (params.take sh.nP) params
    rw [eq]
    exact erasedEqs_refl _
  | outside I us args np ctors _ _ _ _ _ _ container _ scope =>
    let seed := nestSeedOf ctx holes I us (args.take np) np
    have listed : seed ∈ classSeeds ctx holes Ms :=
      List.mem_filterMap.mpr ⟨_,mem,by simp [seed]⟩
    have read : nestContainer ctx I = some (np,ctors) := by
      have agree : ∀ n, ctx.find? n =
          (⟨[],[],0,[],[],.zero,(mkFEnv env).find?,[]⟩ : NestCtx).find? n :=
        fun n => (mkFEnv_find? _ n).symm
      rw [nestContainer_find_congr agree]
      exact container
    have ranges : ∀ y ∈ args.take np, y.bvarB = 0 ∧ y.fvarB ≤ sh.nP := by
      simpa only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using scope
    have low : ∀ y ∈ args.take np, y.fvarsBelow ctx.nP := fun y hy => Expr.fvarB_le (ranges y hy).2
    have bound : ∀ a ∈ seed.1.ds, a.fvarB ≤ ctx.hiAt 0 :=
      seed_bounds (I := I) (us := us) (np := np) good root.holesRead low
    obtain ⟨e,row,eq,lv,ds⟩ := of_seed (seeds seed listed) read bound ctor
    refine ⟨e,row,eq,matches_key lv.symm (fun a ha => ?_) ?_⟩
    · exact ⟨(ranges a ha).1, by simpa [length] using (ranges a ha).2⟩
    rw [ds]
    exact seed_readback (I := I) (us := us) (nPc := np) root.holesRead
      (params_index opened) length low

end VLean.EndToEnd.Selection.Nested.OwnRow

#print axioms VLean.EndToEnd.Selection.Nested.OwnRow.of_major
