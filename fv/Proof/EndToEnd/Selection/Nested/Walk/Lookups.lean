import Proof.EndToEnd.Selection.Nested.Walk.Terms
import Proof.EndToEnd.Selection.Nested.Generator

/-! The lookups of the positivity walk in two sources. The walk reads a
container, its constructors and its recorded block. The names it reads are
retained, so the two sources give the same readings, and the types that are
read fit. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested.Walk
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q : ConLeche.Name → Prop} {ctx : ConLeche.NestCtx}
  {f : ConLeche.Name → Option ConLeche.ConstantInfo} {c : ConLeche.Name}

/-- The same block over another lookup. -/
abbrev over (ctx : ConLeche.NestCtx) (f : ConLeche.Name → Option ConLeche.ConstantInfo) :
    ConLeche.NestCtx := { ctx with find? := f }

/-- Reading a hole back does not consult the source. -/
theorem image_same (prog : List ConLeche.NestHole) :
    ConLeche.nestHoleImg (over ctx f) prog = ConLeche.nestHoleImg ctx prog := by
  induction prog with
  | nil => rfl
  | cons h prog ih =>
    funext i
    simp only [ConLeche.nestHoleImg, ih]
    rfl

theorem row_same {prog : List ConLeche.NestHole} {hi : Nat} {us : List ConLeche.Level}
    {ds nds : List ConLeche.Expr} {cv : ConLeche.ConstantVal} {cur : ConLeche.Expr} :
    ConLeche.nestCtorNf (over ctx f) prog hi us ds cv nds cur =
      ConLeche.nestCtorNf ctx prog hi us ds cv nds cur := by
  unfold ConLeche.nestCtorNf
  rw [image_same]

/-- What the walk needs of the lookups of a context and of its block. -/
structure CtxMoves (Q : ConLeche.Name → Prop) (ctx : ConLeche.NestCtx)
    (f : ConLeche.Name → Option ConLeche.ConstantInfo) : Prop where
  find : ∀ c, Q c → f c = ctx.find? c
  type : ∀ c ci, Q c → ctx.find? c = some ci → Fits Q ci.toConstantVal.type
  group : ∀ c cv caps, Q c → ctx.find? c = some (.indInfo cv caps) →
    ∀ n ∈ caps.all ++ caps.ctors, Q n
  names : ∀ n ∈ ctx.names, Q n
  params : ∀ x ∈ ctx.params, Fits Q x

theorem entry_type {ci : ConLeche.ConstantInfo} {r : ConLeche.ConstantVal × Nat × Nat}
    (h : ConLeche.nestCtorEntry c ci = some r) : ci.toConstantVal = r.1 := by
  unfold ConLeche.nestCtorEntry at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
    · cases h
  · cases h

theorem filterMap_same {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..),
      filterMap_same fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem container_same (move : CtxMoves Q ctx f) (kept : Q c) :
    ConLeche.nestContainer (over ctx f) c = ConLeche.nestContainer ctx c := by
  unfold ConLeche.nestContainer
  dsimp only
  rw [move.find c kept]
  split
  · next cv caps stored =>
    rw [filterMap_same fun n hn => congrArg (Option.bind · (ConLeche.nestCtorEntry c))
      (move.find n (move.group c cv caps kept stored n (List.mem_append_right _ hn)))]
  · rfl

/-- The constructors read for a retained container have types that fit. -/
theorem container_fits (move : CtxMoves Q ctx f) (kept : Q c) {np : Nat}
    {cs : List (ConLeche.ConstantVal × Nat)} (read : ConLeche.nestContainer ctx c = some (np, cs)) :
    ∀ k ∈ cs, Fits Q k.1.type := by
  unfold ConLeche.nestContainer at read
  dsimp only at read
  split at read
  · next cv caps stored =>
    intro k hk
    have entry : ∃ r ∈ caps.ctors.filterMap (fun n =>
        (ctx.find? n).bind (ConLeche.nestCtorEntry c)), (r.1, r.2.2) = k := by
      split at read
      · cases read
        cases hk
      · cases read
        exact List.mem_map.mp hk
    obtain ⟨r, mem, rfl⟩ := entry
    obtain ⟨n, listed, eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨ci, found, eq⟩ := Option.bind_eq_some_iff.mp eq
    exact entry_type eq ▸ move.type n ci
      (move.group c cv caps kept stored n (List.mem_append_right _ listed)) found
  · cases read

theorem groupCtors_same (move : CtxMoves Q ctx f) {np : Nat} {cs : List ConLeche.Name}
    (kept : ∀ c ∈ cs, Q c) :
    ConLeche.groupCtors (over ctx f) np cs = ConLeche.groupCtors ctx np cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp kept
    simp only [ConLeche.groupCtors, container_same move here, ih rest]

theorem groupCtors_fit (move : CtxMoves Q ctx f) {np : Nat} {cs : List ConLeche.Name}
    (kept : ∀ c ∈ cs, Q c) {out : List (ConLeche.ConstantVal × Nat)}
    (read : ConLeche.groupCtors ctx np cs = some out) : ∀ k ∈ out, Fits Q k.1.type := by
  induction cs generalizing out with
  | nil => cases read; exact fun _ h => nomatch h
  | cons c cs ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp kept
    simp only [ConLeche.groupCtors] at read
    split at read
    · next np' L first =>
      split at read
      · obtain ⟨more, tail, rfl⟩ := Option.map_eq_some_iff.mp read
        intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact container_fits move here first k hk
        · exact ih rest tail k hk
      · cases read
    · cases read

theorem block_same (move : CtxMoves Q ctx f) (kept : Q c) :
    ConLeche.nestBlockOf (over ctx f) c = ConLeche.nestBlockOf ctx c := by
  unfold ConLeche.nestBlockOf
  dsimp only
  rw [move.find c kept]

theorem mates_same (move : CtxMoves Q ctx f) (kept : Q c) :
    ConLeche.nestFrameMates (over ctx f) c = ConLeche.nestFrameMates ctx c := by
  unfold ConLeche.nestFrameMates
  rw [block_same move kept]

/-- The other families of the block of a retained container are retained. -/
theorem mates_kept (move : CtxMoves Q ctx f) (kept : Q c) :
    ∀ n ∈ ConLeche.nestFrameMates ctx c, Q n := by
  intro n hn
  have hn := List.mem_eraseDups.mp (List.mem_filter.mp hn).1
  unfold ConLeche.nestBlockOf at hn
  split at hn
  · next cv caps stored =>
    exact move.group c cv caps kept stored n (List.mem_append_left _ hn)
  · cases hn

/-- The literal reading of a retained container at a key that fits. -/
theorem inst_move (move : CtxMoves Q ctx f) {hi nI : Nat} {key : ConLeche.NestKey}
    {cty : ConLeche.Expr} (kept : Q key.cname) (args : ∀ x ∈ key.ds, Fits Q x)
    (read : InstLit ctx hi key nI cty) :
    InstLit (over ctx f) hi key nI cty ∧ Fits Q cty := by
  obtain ⟨cv, caps, u, stored, arity, headed, params, inst, rest⟩ := read
  exact ⟨⟨cv, caps, u, (move.find _ kept).trans stored, arity, headed, params, inst, rest⟩,
    pis_fit args (move.type _ _ kept stored).levels inst⟩

variable {Γ Δ : Context} {v v' : ConLeche.Env} {ps : List ConLeche.Name} {s s' : Environment}

theorem key_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    (move : CtxMoves Q ctx f) {d : Nat} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (kept : Q c) (args : ∀ x ∈ ds, Fits Q x) (read : KeyAt s Γ ps v ctx d c us ds) :
    KeyAt s' Δ ps v' (over ctx f) d c us ds := by
  obtain ⟨cv, caps, stored, arity, headed, spine⟩ := read
  exact ⟨cv, caps, (move.find c kept).trans stored, arity, headed,
    spine_move lit stage view spine (move.type c _ kept stored).levels args⟩

end VLean.EndToEnd.Selection.Nested.Walk
