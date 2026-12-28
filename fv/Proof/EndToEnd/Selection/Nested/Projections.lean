import Proof.EndToEnd.Selection.Nested.Infer

/-! Replay the resolution of rule binders and projection tables at a smaller
view. `Fits` ignores the owner of a projection, but resolution looks it up.
A typed term has no projections of its own, and those of a generated table
body are owned by a member of the block. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q : ConLeche.Name → Prop} {Γ : Context} {v v' vc : ConLeche.Env}
  {ps : List ConLeche.Name} {d : Nat} {e t x : ConLeche.Expr} {s s' : Environment}

/-! ## The names resolution reads -/

/-- Every name that `ResolvesAt` looks up is selected, projection owners
included. Resolution rejects free variables, so they carry no condition. -/
def Reads (Q : ConLeche.Name → Prop) : ConLeche.Expr → Prop
  | .const c _ => Q c
  | .lit (.natVal _) => Q ConLeche.natName
  | .lit (.strVal _) => Q ConLeche.stringName
  | .proj c _ t => Q c ∧ Reads Q t
  | .app a b | .lam a b | .forallE a b => Reads Q a ∧ Reads Q b
  | .letE t v b => Reads Q t ∧ Reads Q v ∧ Reads Q b
  | .bvar _ | .sort _ | .fvar _ _ => True

theorem Reads.of_inst {k : Nat} (h : Reads Q (e.instantiate1 x k)) : Reads Q e := by
  induction e generalizing k <;> simp only [ConLeche.Expr.instantiate1] at h
  case bvar | fvar | sort => trivial
  case const | lit => exact h
  case app hf ha => exact ⟨hf h.1, ha h.2⟩
  case lam ha hb => exact ⟨ha h.1, hb h.2⟩
  case forallE ha hb => exact ⟨ha h.1, hb h.2⟩
  case letE ht hx hb => exact ⟨ht h.1, hx h.2.1, hb h.2.2⟩
  case proj ih => exact ⟨h.1, ih h.2⟩

theorem Reads.lift {n k : Nat} (h : Reads Q e) : Reads Q (e.liftLooseBVars n k) := by
  induction e generalizing k <;> simp only [ConLeche.Expr.liftLooseBVars]
  case bvar => split <;> trivial
  case fvar | sort => trivial
  case const | lit => exact h
  case app hf ha => exact ⟨hf h.1, ha h.2⟩
  case lam ha hb => exact ⟨ha h.1, hb h.2⟩
  case forallE ha hb => exact ⟨ha h.1, hb h.2⟩
  case letE ht hx hb => exact ⟨ht h.1, hx h.2.1, hb h.2.2⟩
  case proj ih => exact ⟨h.1, ih h.2⟩

theorem Reads.instLift {xs : List ConLeche.Expr} {k : Nat} (h : Reads Q e)
    (args : ∀ x ∈ xs, Reads Q x) : Reads Q (e.instantiateLift xs k) := by
  induction e generalizing k <;> simp only [ConLeche.Expr.instantiateLift]
  case bvar =>
    split
    · trivial
    · split
      · exact (args _ (List.getElem_mem _)).lift
      · trivial
  case fvar | sort => trivial
  case const | lit => exact h
  case app hf ha => exact ⟨hf h.1, ha h.2⟩
  case lam ha hb => exact ⟨ha h.1, hb h.2⟩
  case forallE ha hb => exact ⟨ha h.1, hb h.2⟩
  case letE ht hx hb => exact ⟨ht h.1, hx h.2.1, hb h.2.2⟩
  case proj ih => exact ⟨h.1, ih h.2⟩

/-- No rule types a projection, so in a typed term `Fits` covers every
name that resolution reads. -/
theorem Fits.reads (fits : Fits Q e) (typed : InferAt s Γ ps v d e t) : Reads Q e := by
  induction typed with
  | sort | fvar => trivial
  | const | nat | string => exact fits
  | app _ _ _ _ _ _ _ _ _ _ _ fn arg => exact ⟨fn fits.1, arg fits.2⟩
  | pi d dom _ _ _ _ _ _ _ _ _ domain range =>
    exact ⟨domain fits.1, (range (fits.2.inst (x := .fvar d dom) fits.1)).of_inst⟩
  | lam d dom _ _ _ _ _ _ _ domain range =>
    exact ⟨domain fits.1, (range (fits.2.inst (x := .fvar d dom) fits.1)).of_inst⟩
  | letE _ _ _ _ _ _ _ _ _ _ _ _ _ annot value body =>
    exact ⟨annot fits.1, value fits.2.1, (body (fits.2.2.inst fits.2.1)).of_inst⟩

theorem resolves_move (lit : LiteralMoves Q s s') (view : ViewMoves Q v v')
    (reads : Reads Q e) (res : ResolvesAt s v e) : ResolvesAt s' v' e := by
  induction res with
  | sort => exact .sort _
  | bvar => exact .bvar _
  | const c us ci stored => exact .const c us ci ((view.find c reads).trans stored)
  | app _ _ fn arg => exact .app (fn reads.1) (arg reads.2)
  | pi _ _ domain body => exact .pi (domain reads.1) (body reads.2)
  | lam _ _ domain body => exact .lam (domain reads.1) (body reads.2)
  | letE _ _ _ type value body =>
    exact .letE (type reads.1) (value reads.2.1) (body reads.2.2)
  | proj c i _ ci stored _ body =>
    exact .proj c i _ ci ((view.find c reads.1).trans stored) (body reads.2)
  | nat x i q ty address stored support =>
    obtain ⟨-, address, stored, support⟩ := lit.nat i ty q reads address stored support
    exact .nat x i q ty address stored support
  | string x i q ty address stored support =>
    obtain ⟨-, address, stored, support⟩ := lit.string i ty q reads address stored support
    exact .string x i q ty address stored support

/-! ## Rule binders -/

private theorem Reads.lams {n : Nat} {bs : List ConLeche.Expr} {body : ConLeche.Expr}
    (h : Reads Q e) (get : e.stripLams n = some (bs, body)) : ∀ b ∈ bs, Reads Q b := by
  induction n generalizing e bs with
  | zero => cases get; exact fun _ mem => nomatch mem
  | succ n ih =>
    cases e with
    | lam dom rest =>
      simp only [ConLeche.Expr.stripLams, Option.map_eq_some_iff] at get
      obtain ⟨⟨tail, _⟩, get, eq⟩ := get
      cases eq
      exact List.forall_mem_cons.mpr ⟨h.1, ih h.2 get⟩
    | _ => exact nomatch get

/-- The binders of a typed rule resolve at the selected view. -/
theorem rule_binders_move {g ty body : ConLeche.Expr} {n : Nat} {bs : List ConLeche.Expr}
    (lit : LiteralMoves Q s s') (view : ViewMoves Q v v') (fits : Fits Q g)
    (typed : InferAt s Γ ps vc 0 g ty) (get : g.stripLams n = some (bs, body))
    (res : ∀ b ∈ bs, ResolvesAt s v b) : ∀ b ∈ bs, ResolvesAt s' v' b :=
  fun b mem => resolves_move lit view ((fits.reads typed).lams get b mem) (res b mem)

/-! ## Projection tables -/

private theorem Reads.pis {n : Nat} {bs : List ConLeche.Expr} {body : ConLeche.Expr}
    (h : Reads Q e) (get : e.stripPis n = some (bs, body)) : Reads Q body := by
  induction n generalizing e bs with
  | zero => cases get; exact h
  | succ n ih =>
    cases e with
    | forallE dom rest =>
      simp only [ConLeche.Expr.stripPis, Option.map_eq_some_iff] at get
      obtain ⟨⟨_, _⟩, get, eq⟩ := get
      cases eq
      exact ih h.2 get
    | _ => exact nomatch get

private theorem bodies_go {T : ConLeche.Name} (owner : Q T) {n i : Nat}
    {xs bodies : List ConLeche.Expr} (h : Reads Q e) (args : ∀ x ∈ xs, Reads Q x)
    (get : ConLeche.structProjBodiesGo T xs n i e = some bodies) : ∀ b ∈ bodies, Reads Q b := by
  induction n generalizing e xs i bodies with
  | zero => cases get; exact fun _ mem => nomatch mem
  | succ n ih =>
    cases e with
    | forallE dom rest =>
      simp only [ConLeche.structProjBodiesGo, Option.map_eq_some_iff] at get
      obtain ⟨tail, get, rfl⟩ := get
      exact List.forall_mem_cons.mpr ⟨h.1.instLift args,
        ih h.2 (List.forall_mem_cons.mpr ⟨show Reads Q (.proj T i (.bvar 0)) from ⟨owner, trivial⟩, args⟩)
          get⟩
    | _ => exact nomatch get

private theorem bodies_read {T : ConLeche.Name} (owner : Q T) {np nf : Nat}
    {bodies : Array ConLeche.Expr} (h : Reads Q e)
    (get : ConLeche.structProjBodies T np nf e = some bodies) :
    ∀ b ∈ bodies.toList, Reads Q b := by
  unfold ConLeche.structProjBodies at get
  split at get
  · next strip =>
    obtain ⟨list, run, rfl⟩ := Option.map_eq_some_iff.mp get
    refine bodies_go owner (h.pis strip) (fun x mem => ?_) run
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
    trivial
  · exact nomatch get

private theorem structCtor_mem {m : ConLeche.MemberShape} {c : ConLeche.ConstantVal × Nat}
    (get : m.structCtor? = some c) : c ∈ m.ctors := by
  unfold ConLeche.MemberShape.structCtor? at get
  split at get
  · next one =>
    split at get
    · cases get; rw [one]; exact List.mem_singleton_self _
    · exact nomatch get
  · exact nomatch get

/-- Every table is generated from the constructor of a member. -/
private theorem table_source {sh : ConLeche.BlockShape} {ms : List ConLeche.MemberShape}
    {ts : List ConLeche.ProjTable} (read : ConLeche.blockTables sh ms = some ts) :
    ∀ t ∈ ts, ∃ m ∈ ms, ∃ c ∈ m.ctors, t.structName = m.declared.name ∧
      ConLeche.structProjBodies m.declared.name sh.nP c.2 c.1.type = some t.bodies := by
  induction ms generalizing ts with
  | nil => cases read; exact fun _ mem => nomatch mem
  | cons m ms ih =>
    unfold ConLeche.blockTables at read
    split at read
    · next c hc =>
      obtain ⟨bodies, get, more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨rest, tail, rfl⟩ := Option.map_eq_some_iff.mp more
      refine List.forall_mem_cons.mpr
        ⟨⟨m, List.mem_cons_self, c, structCtor_mem hc, rfl, get⟩, fun t mem => ?_⟩
      obtain ⟨m', hm, found⟩ := ih tail t mem
      exact ⟨m', List.mem_cons_of_mem _ hm, found⟩
    · intro t mem
      obtain ⟨m', hm, found⟩ := ih read t mem
      exact ⟨m', List.mem_cons_of_mem _ hm, found⟩

/-- The projection tables of a block hold at the selected view. -/
theorem projections_move {sh : ConLeche.BlockShape} {ts : List ConLeche.ProjTable}
    (lit : LiteralMoves Q s s') (view : ViewMoves Q v v')
    (read : ConLeche.blockTables sh sh.members = some ts)
    (formers : ∀ m ∈ sh.members, Q m.declared.name)
    (ctors : ∀ m ∈ sh.members, ∀ c ∈ m.ctors, Fits Q c.1.type ∧
      ∃ u, InferAt s Γ ps vc 0 c.1.type (.sort u))
    (tables : ∀ t ∈ ts, ProjectionAt s v t) : ∀ t ∈ ts, ProjectionAt s' v' t := by
  intro t mem
  obtain ⟨m, hm, c, hc, name, get⟩ := table_source read t mem
  obtain ⟨fits, _, typed⟩ := ctors m hm c hc
  have old := tables t mem
  refine ⟨old.bodies, fun b hb => ?_, ?_⟩
  · obtain ⟨closed, levels, bound, res⟩ := old.scopes b hb
    exact ⟨closed, levels, bound,
      resolves_move lit view (bodies_read (formers m hm) (fits.reads typed) get b hb) res⟩
  · rw [view.find _ (name ▸ formers m hm)]
    exact old.former

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.resolves_move
#print axioms VLean.EndToEnd.Selection.Nested.rule_binders_move
#print axioms VLean.EndToEnd.Selection.Nested.projections_move
