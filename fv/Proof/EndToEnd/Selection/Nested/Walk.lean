import Proof.EndToEnd.Selection.Nested.Walk.Lookups

/-! Transport of the positivity walk of a nested block to a selected stage,
view and source. The induction carries the terms that a judgment receives and
returns the terms that it computes, so the lookups of every subderivation are
at retained names. A frame reads the whole recorded block of its container. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

namespace Walk

variable {Q : ConLeche.Name → Prop} {Γ Δ : Context} {v v' : ConLeche.Env}
  {ps : List ConLeche.Name} {s s' : Environment} {P P' : ConLeche.NestCtorNf → Prop}
  {ctx : ConLeche.NestCtx} {f : ConLeche.Name → Option ConLeche.ConstantInfo}

/-- The terms and names that a judgment of the walk receives. -/
def Inputs (Q : ConLeche.Name → Prop) : ConLeche.PosJR → Prop
  | .field _ prog _ _ e _ _ => FramesFit Q prog ∧ Fits Q e
  | .tele _ prog _ _ _ cur _ _ _ => FramesFit Q prog ∧ Fits Q cur
  | .ctors _ prog _ _ ds _ holes cs => FramesFit Q prog ∧ (∀ x ∈ ds, Fits Q x) ∧
      (∀ x ∈ holes, Fits Q x) ∧ ∀ c ∈ cs, Fits Q c.1.type
  | .frame _ prog _ ds grp => FramesFit Q prog ∧ (∀ x ∈ ds, Fits Q x) ∧ Q (grp.headD default).1

/-- The terms that a judgment of the walk computes. -/
def Outputs (Q : ConLeche.Name → Prop) : ConLeche.PosJR → Prop
  | .field _ _ _ _ _ _ nf => Fits Q nf
  | .tele _ _ _ _ _ _ _ nds res => (∀ x ∈ nds, Fits Q x) ∧ Fits Q res
  | .ctors .. | .frame .. => True

theorem stack_fits {prog : List ConLeche.NestHole} {ds : List ConLeche.Expr}
    (frames : FramesFit Q prog) : FramesFit Q (ConLeche.nestWalkStack ctx prog ds) := by
  unfold ConLeche.nestWalkStack
  split
  · exact fun _ h => nomatch h
  · exact frames

/-- **The positivity walk at the selected stage, view and source.** -/
theorem walk_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    (move : CtxMoves Q ctx f)
    (rows : ∀ e : ConLeche.NestCtorNf, P e → (∀ x ∈ e.ds, Fits Q x) → Fits Q e.ty → P' e)
    {n : Nat} {j : ConLeche.PosJR} (read : WalkAt s Γ ps v P ctx n j) (given : Inputs Q j) :
    WalkAt s' Δ ps v' P' (over ctx f) n j ∧ Outputs Q j := by
  induction read with
  | const hw hocc =>
    obtain ⟨norm, fit⟩ := normal_move stage view hw given.2
    refine ⟨.const norm hocc, ?_⟩
    change Fits Q (ite _ _ _)
    split
    · exact fit
    · exact given.2
  | pi literal hw hocc ha hm _ ih =>
    obtain ⟨norm, fit⟩ := head_move stage hw given.2
    obtain ⟨body, out⟩ := ih ⟨given.1, fit.2.inst (x := .fvar _ _) fit.1⟩
    exact ⟨.pi literal norm hocc ha hm body, fit.1, Fits.abs out⟩
  | hole hw hocc hfn hlo hhi hlen hfree =>
    obtain ⟨norm, fit⟩ := head_move stage hw given.2
    exact ⟨.hole norm hocc hfn hlo hhi hlen hfree, fit⟩
  | frameHole hw hocc hfn hlo hhi hk hfree har =>
    obtain ⟨norm, fit⟩ := head_move stage hw given.2
    exact ⟨.frameHole norm hocc hfn hlo hhi hk hfree har, fit⟩
  | @cont n m act prog dep kb e w c us L nPc nI cty grp literal hw hocc hfn hnm hC
      hlen hquot hidx hds hdsw hsc hnI hact hhead hm _ ih =>
    obtain ⟨norm, fit⟩ := head_move stage hw given.2
    have kept : Q c := by
      have head := head_fits fit
      rwa [hfn] at head
    have args : ∀ x ∈ w.getAppArgs.take nPc, Fits Q x := fun x hx =>
      args_fit fit x (List.mem_of_mem_take hx)
    exact ⟨.cont literal norm hocc hfn hnm ((container_same move kept).trans hC) hlen hquot hidx
      hds hdsw hsc (inst_move move kept args hnI).1 hact hhead hm
      (ih ⟨stack_fits given.1, args, hhead ▸ kept⟩).1, fit⟩
  | @frame n m act prog us ds grp ctors hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm _ ih =>
    obtain ⟨frames, args, kept⟩ := given
    have names : ∀ c ∈ grp.map (·.1), Q c := by
      rw [hgrp]
      exact List.forall_mem_cons.mpr ⟨kept, mates_kept move kept⟩
    have name : ∀ p ∈ grp, Q p.1 := fun p hp => names _ (List.mem_map_of_mem hp)
    have types : ∀ p ∈ grp, Fits Q p.2 := fun p hp =>
      have ⟨_, inst⟩ := hinst p hp
      (inst_move move (name p hp) args inst).2
    have walk := (ih ⟨?_, args, ?_, groupCtors_fit move names hctors⟩).1
    · refine ⟨.frame hne hhd ?_ hnd (fun p hp => ?_) (fun p hp => ?_) ?_
        ((groupCtors_same move names).trans hctors)
        (fun p hp => key_move lit stage view move (name p hp) args (hkty p hp)) hm walk, trivial⟩
      · exact hhdC.imp fun _ read => (container_same move kept).trans read
      · exact (hinst p hp).imp fun _ inst => (inst_move move (name p hp) args inst).1
      · rw [block_same move kept]
        exact hblk p hp
      · rw [mates_same move kept]
        exact hgrp
    · intro h hh
      rcases List.mem_append.mp hh with hh | hh
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hh)
        exact ⟨name p hp, args⟩
      · exact frames h hh
    · intro x hx
      obtain ⟨i, inside, rfl⟩ := List.mem_mapIdx.mp hx
      exact types _ (List.getElem_mem inside)
  | ctorsNil => exact ⟨.ctorsNil, trivial⟩
  | ctorsCons hnd hcrest hty hrow hm₁ _ hu4 hres hidx hm₂ _ iht ihr =>
    obtain ⟨frames, args, vars, types⟩ := given
    obtain ⟨type, rest⟩ := List.forall_mem_cons.mp types
    have crest := crest_fits args vars type.levels hcrest
    obtain ⟨tele, fields, result⟩ := iht ⟨frames, crest⟩
    have row := And.elim (rows _ hrow)
      (row_fits move.names move.params frames args fields result)
    exact ⟨.ctorsCons hnd hcrest (infer_move lit stage view hty crest).1 (row_same ▸ row)
      hm₁ tele hu4 hres hidx hm₂
      (ihr ⟨frames, args, vars, rest⟩).1, trivial⟩
  | teleNil => exact ⟨.teleNil, ⟨List.forall_mem_nil _, given.2⟩⟩
  | teleCons hm₁ _ hm₃ _ iha ihb =>
    obtain ⟨frames, dom, body⟩ := given
    obtain ⟨field, nd⟩ := iha ⟨frames, dom⟩
    obtain ⟨tele, nds, res⟩ := ihb ⟨frames, body.inst (x := .fvar _ _) dom⟩
    exact ⟨.teleCons hm₁ field hm₃ tele, List.forall_mem_cons.mpr ⟨nd, nds⟩, res⟩

/-! ## The root frame's fields -/

theorem sort_fits {x : ConLeche.Expr} (h : Fits Q x) : Fits Q x.fvarTypeD := by
  cases x <;> exact h

theorem fields_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    {isProp large : Bool} {u : ConLeche.Level} {nP : Nat} {fvs idx : List ConLeche.Expr}
    (fits : ∀ x ∈ fvs, Fits Q x) (read : FieldsAt s Γ ps v isProp large u nP fvs idx) :
    FieldsAt s' Δ ps v' isProp large u nP fvs idx := by
  intro k fv at_
  obtain ⟨w, typed, ok⟩ := read k fv at_
  exact ⟨w, (infer_move lit stage view typed (sort_fits (fits fv (List.mem_of_getElem? at_)))).1, ok⟩

theorem ctor_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    {c : ConLeche.ConstantVal × Nat} {nf : ConLeche.Expr} (fits : Fits Q nf)
    (read : AbsCtorAt s Γ ps v ctx c nf) : AbsCtorAt s' Δ ps v' (over ctx f) c nf := by
  obtain ⟨levels, xs, rest, opened, fields⟩ := read
  exact ⟨levels, xs, rest, opened, fields_move lit stage view (fits.openPis opened).1 fields⟩

theorem tele_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    (move : CtxMoves Q ctx f)
    (rows : ∀ e : ConLeche.NestCtorNf, P e → (∀ x ∈ e.ds, Fits Q x) → Fits Q e.ty → P' e)
    {holes : List ConLeche.Expr} {c : ConLeche.ConstantVal × Nat} (vars : ∀ x ∈ holes, Fits Q x)
    (type : Fits Q c.1.type) (read : RootTeleAt s Γ ps v P ctx holes c) :
    RootTeleAt s' Δ ps v' P' (over ctx f) holes c := by
  obtain ⟨crest, m, ks, nds, cur, run, walk, ctor⟩ := read
  obtain ⟨walk, fields, result⟩ := walk_move lit stage view move rows walk
    ⟨fun _ h => (nomatch h), crest_fits move.params vars type.levels run⟩
  exact ⟨crest, m, ks, nds, cur, run, walk, ctor_move lit stage view (close_fits fields result) ctor⟩

/-- The lookups of a block's context move with the source environment. -/
theorem ctx_moves {src dst : ConLeche.Env} {sh : ConLeche.BlockShape} {params : List ConLeche.Expr}
    (source : ViewMoves Q src dst)
    (group : ∀ i cv caps, Q i → src.find? i = some (.indInfo cv caps) →
      ∀ c ∈ caps.all ++ caps.ctors, Q c)
    (formers : ∀ cv ∈ sh.formers, Fits Q cv.type ∧ Q cv.name) (args : ∀ x ∈ params, Fits Q x) :
    CtxMoves Q (sh.nestCtx params src.find?) dst.find? where
  find := source.find
  type := source.type
  group := group
  names := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact (formers _ (List.mem_map_of_mem hm)).2
  params := args

end Walk

variable {Q : ConLeche.Name → Prop} {Γ Δ : Context} {ps : List ConLeche.Name}
  {s s' : Environment} {v v' src dst : ConLeche.Env} {sh : ConLeche.BlockShape}
  {params holes : List ConLeche.Expr} {P P' : ConLeche.NestCtorNf → Prop}

/-- **The root frame of the walk at the selected stage, view and source.** -/
theorem root_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    (source : ViewMoves Q src dst)
    (group : ∀ i cv caps, Q i → src.find? i = some (.indInfo cv caps) →
      ∀ c ∈ caps.all ++ caps.ctors, Q c)
    (rows : ∀ e : ConLeche.NestCtorNf, P e → (∀ x ∈ e.ds, Fits Q x) → Fits Q e.ty → P' e)
    (formers : ∀ cv ∈ sh.formers, Fits Q cv.type ∧ Q cv.name)
    (ctors : ∀ cs ∈ sh.memberCtors, ∀ c ∈ cs, Fits Q c.1.type ∧ Q c.1.name)
    (args : ∀ x ∈ params, Fits Q x) (vars : ∀ x ∈ holes, Fits Q x)
    (h : RootCertAt s Γ ps v P sh (sh.nestCtx params src.find?) params holes) :
    RootCertAt s' Δ ps v' P' sh (sh.nestCtx params dst.find?) params holes :=
  have move := Walk.ctx_moves source group formers args
  { head := h.head
    holesRead := h.holesRead
    uniform := h.uniform
    walk := fun cs hcs =>
      have ⟨n, fuel, walk⟩ := h.walk cs hcs
      ⟨n, fuel, (Walk.walk_move lit stage view move rows walk
        ⟨fun _ h => (nomatch h), args, vars, fun c hc => (ctors cs hcs c hc).1⟩).1⟩
    fields := fun cs hcs c hc =>
      Walk.tele_move lit stage view move rows vars (ctors cs hcs c hc).1 (h.fields cs hcs c hc) }

/-- **The walk of an outside class at the selected stage, view and source.** -/
theorem seed_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    (source : ViewMoves Q src dst)
    (group : ∀ i cv caps, Q i → src.find? i = some (.indInfo cv caps) →
      ∀ c ∈ caps.all ++ caps.ctors, Q c)
    (rows : ∀ e : ConLeche.NestCtorNf, P e → (∀ x ∈ e.ds, Fits Q x) → Fits Q e.ty → P' e)
    (formers : ∀ cv ∈ sh.formers, Fits Q cv.type ∧ Q cv.name) (args : ∀ x ∈ params, Fits Q x)
    {seed : ConLeche.NestKey × Nat} (name : Q seed.1.cname) (key : ∀ x ∈ seed.1.ds, Fits Q x)
    (h : SeedCertAt s Γ ps v P (sh.nestCtx params src.find?) seed) :
    SeedCertAt s' Δ ps v' P' (sh.nestCtx params dst.find?) seed := by
  have move := Walk.ctx_moves source group formers args
  obtain ⟨nI, cty, n, grp, inst, arity, walk, head, fuel⟩ := h
  exact ⟨nI, cty, n, grp, (Walk.inst_move move name key inst).1, arity,
    (Walk.walk_move lit stage view move rows walk
      ⟨fun _ h => (nomatch h), key, head ▸ name⟩).1, head, fuel⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.root_move
#print axioms VLean.EndToEnd.Selection.Nested.seed_move
