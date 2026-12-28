import Proof.EndToEnd.Selection.Nested.Classes

/-! The positivity fields of the certificate at the selected history. The
holes carry the types of the formers at the block's parameters, and a seed is
the class of a retained major, so both only use retained names. A declared
site is literal in the source view exactly when it is in the selected one,
since the heads that it reads occur in the constructor types of the block. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck
open Core.Families.Nested (SourceGroup PublicBlock)
open Core.Admission

/-! ## Holes, seeds and sites -/

namespace Walk

variable {Q : ConLeche.Name → Prop} {ctx : ConLeche.NestCtx}
  {f : ConLeche.Name → Option ConLeche.ConstantInfo} {holes : List ConLeche.Expr}

private theorem mapM_all {α β : Type} {g : α → Option β} {P : β → Prop} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y, g x = some y → P y) →
      xs.mapM g = some ys → ∀ y ∈ ys, P y
  | [], _, _, run => by
    cases run
    exact fun _ h => nomatch h
  | x :: xs, _, all, run => by
    rw [List.mapM_cons] at run
    obtain ⟨z, first, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨zs, more, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp all
    exact List.forall_mem_cons.mpr ⟨here z first, mapM_all rest more⟩

/-- A member hole carries the type of its former at the parameters. -/
theorem holes_fit (params : ∀ x ∈ ctx.params, Fits Q x) (formers : ∀ cv ∈ ctx.formers, Fits Q cv.type)
    (read : ConLeche.nestHoles ctx = some holes) : ∀ x ∈ holes, Fits Q x := by
  refine mapM_all (fun m _ y eq => ?_) read
  split at eq
  · next cv at_ =>
    obtain ⟨t, inst, rfl⟩ := Option.map_eq_some_iff.mp eq
    change Fits Q t
    exact pis_fit params (formers cv (List.mem_of_getElem? at_)) inst
  · cases eq

/-- The seed of a retained class is a retained key. -/
theorem seed_fits {Ms : List ConLeche.TargetMajor} (params : ∀ x ∈ ctx.params, Fits Q x)
    (vars : ∀ x ∈ holes, Fits Q x) (majors : ∀ M ∈ Ms, Q M.ind ∧ ∀ x ∈ M.ds, Fits Q x) :
    ∀ seed ∈ ConLeche.classSeeds ctx holes Ms, Q seed.1.cname ∧ ∀ x ∈ seed.1.ds, Fits Q x := by
  intro seed mem
  obtain ⟨M, hM, eq⟩ := List.mem_filterMap.mp mem
  split at eq
  · cases eq
    obtain ⟨name, args⟩ := majors M hM
    refine ⟨name, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine replace_fits (fun i x eq => ?_) (abstract_fits (fun c vs x eq => ?_) (args y hy))
    · unfold ConLeche.nestKeyMap at eq
      split at eq
      · exact params x (List.mem_of_getElem? eq)
      · exact vars x (List.mem_of_getElem? eq)
    · unfold ConLeche.nestCanonSub at eq
      split at eq
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp eq
        trivial
      · cases eq
  · cases eq

/-- A site is literal over both lookups or over neither. -/
theorem site_same (find : ∀ c, Q c → f c = ctx.find? c) {fuel d : Nat} {e : ConLeche.Expr}
    (h : Fits Q e) : literalSite (over ctx f) fuel d e = literalSite ctx fuel d e := by
  induction fuel generalizing d e with
  | zero => rfl
  | succ fuel ih =>
    have head {t : ConLeche.Expr} {c : ConLeche.Name} {us : List ConLeche.Level} (ht : Fits Q t)
        (eq : t.getAppFn = .const c us) : f c = ctx.find? c := by
      have kept := head_fits ht
      rw [eq] at kept
      exact find c kept
    unfold literalSite
    refine if_congr Iff.rfl rfl ?_
    split
    · exact congrArg _ (ih (h.2.inst (x := .fvar _ _) h.1))
    · split
      · next eq => simp only [head h.2.1 eq]
      · rfl
    · split
      · rfl
      · next eq => simp only [head h eq]
      · rfl

/-- The declared sites stay literal over the moved lookups. -/
theorem sites_move {sh : ConLeche.BlockShape} (find : ∀ c, Q c → f c = ctx.find? c)
    (params : ∀ x ∈ ctx.params, Fits Q x) (vars : ∀ x ∈ holes, Fits Q x)
    (ctors : ∀ cs ∈ sh.memberCtors, ∀ c ∈ cs, Fits Q c.1.type)
    (read : RootSites sh ctx holes) : RootSites sh (over ctx f) holes := by
  intro cs hcs c hc
  obtain ⟨crest, fields, rest, fuel, run, opened, sites⟩ := read cs hcs c hc
  refine ⟨crest, fields, rest, fuel, run, opened, fun i field at_ => ?_⟩
  have fits := ((crest_fits params vars (ctors cs hcs c hc).levels run).openPis opened).1
  exact (site_same find (fits field (List.mem_of_getElem? at_)).fvarType).trans (sites i field at_)

end Walk

/-! ## The fields -/

variable {Q : ConLeche.Name → Prop} {Γ Δ after : Context} {p : PublicBlock}
  {groups groups' : List SourceGroup} {h h' : Reserved.History} {ann : Nat → Option Nat}
  {src : Core.Families.Nested.PublicCheck.Sources Γ groups}
  {dst : Core.Families.Nested.PublicCheck.Sources Δ groups'} {w : RelaxedWitness}

section
variable (move : Moves Q src dst p)
  (cert : RelaxedCertificate (Reserved.roles h) ann groups Γ p src w after)
include move cert

theorem Moves.holes : ∀ x ∈ w.holes, Fits Q x :=
  Walk.holes_fit (ctx := relaxedCtx src p w) (move.params cert)
    (fun _ mem => (move.block.formers _ mem).1) cert.root.holesRead

/-- **The root frame at the selected history.** -/
theorem Moves.root :
    RootCertAt Δ.1 (formerBundle (Reserved.roles h') dst p).stage
      (formerBundle (Reserved.roles h') dst p).formals (formerBundle (Reserved.roles h') dst p).view
      (RelaxedRows (Reserved.roles h') dst p w) (shape p w.sort) (relaxedCtx dst p w)
      w.params w.holes :=
  root_move move.lit (move.stage.formers (h := h) (h' := h') move.free)
    (move.view.formers move.block) move.view move.group (move.rows cert) move.block.formers
    move.block.ctors (move.params cert) (move.holes cert) cert.root

/-- **The seeds of the outside classes at the selected history.** -/
theorem Moves.seeds :
    ∀ seed ∈ ConLeche.classSeeds (relaxedCtx dst p w) w.holes w.classes,
      SeedCertAt Δ.1 (formerBundle (Reserved.roles h') dst p).stage
        (formerBundle (Reserved.roles h') dst p).formals
        (formerBundle (Reserved.roles h') dst p).view
        (RelaxedRows (Reserved.roles h') dst p w) (relaxedCtx dst p w) seed := by
  intro seed mem
  have old : seed ∈ ConLeche.classSeeds (relaxedCtx src p w) w.holes w.classes := mem
  obtain ⟨name, key⟩ := Walk.seed_fits (ctx := relaxedCtx src p w) (move.params cert)
    (move.holes cert) (fun _ hM => have fits := move.major_mem cert hM; ⟨fits.1, fits.2.1⟩) seed old
  exact seed_move move.lit (move.stage.formers (h := h) (h' := h') move.free)
    (move.view.formers move.block) move.view move.group (move.rows cert) move.block.formers
    (move.params cert) name key (cert.seeds seed old)

/-- **The declared sites are literal at the selected history.** -/
theorem Moves.rootSites : RootSites (shape p w.sort) (relaxedCtx dst p w) w.holes :=
  Walk.sites_move (ctx := relaxedCtx src p w) move.view.find (move.params cert) (move.holes cert)
    (fun cs hcs c hc => (move.block.ctors cs hcs c hc).1) cert.rootSites

end
end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.Moves.holes
#print axioms VLean.EndToEnd.Selection.Nested.Moves.root
#print axioms VLean.EndToEnd.Selection.Nested.Moves.seeds
#print axioms VLean.EndToEnd.Selection.Nested.Moves.rootSites
