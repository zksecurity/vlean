import Proof.K.Nested.Formation.Containers
import Proof.K.Nested.SealMembers.Reads
import Proof.K.Nested.Walk.Premises

/-! The three declaration lookups of `Walk.Outside` at the walk bundle of a
public block: `NpViewInd` (bus 241), `NpFCtor` (bus 245) and `NpContainerRes`
(bus 286). The constructor table of the walk is that of `certificateBlock`:
the constructors of the source list, then those of the block. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.WalkView
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness
open Judgment.Application (Store)
open Judgment.Normal (Active)
open Infer (Bundle Unit)
open Select (name)
open RootWalk (walkBundle certificateBlock constructorTable)

local notation "c" => Swirl.Expr.cur
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- The fields `family`, `ctor` and `container` of `Walk.Outside`. -/
structure Lookups (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (ctx : ConLeche.NestCtx)
    (table : ConLeche.Name → ConLeche.ConstantVal × Nat) : Prop where
  /-- `NpViewInd`, bus 241, at the source view. -/
  family : ∀ {i u ty np ni all ctors : F},
    Unit events 241 [block, first, 0, i, u, ty, np, ni, all, ctors] →
    ∃ (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps),
      ctx.find? (name d i) = some (.indInfo cv caps) ∧ cv.levelParams.length = u.val ∧
      cv.levelParams.Nodup ∧ cv.type = encode cv.levelParams (Substitution.readTerm d traces ty) ∧
      Core.exprLpb (Substitution.readTerm d traces ty) ≤ u.val ∧
      caps.all = Walk.readNames B d traces all
  /-- `NpFCtor`, bus 245. -/
  ctor : ∀ {i u ty np nf : F}, Unit events 245 [block, first, i, u, ty, np, nf] →
    (table (name d i)).1.name = name d i ∧ (table (name d i)).2 = nf.val ∧
      (table (name d i)).1.levelParams.length = u.val ∧ (table (name d i)).1.levelParams.Nodup ∧
      (table (name d i)).1.type =
        encode (table (name d i)).1.levelParams (Substitution.readTerm d traces ty) ∧
      Core.exprLpb (Substitution.readTerm d traces ty) ≤ u.val
  /-- `NpContainerRes`, bus 286. -/
  container : ∀ {i np cs : F}, Unit events 286 [block, first, i, np, cs] →
    ConLeche.nestContainer ctx (name d i) = some (np.val, Walk.readCtors table B d traces cs)

/-- The statements are those of `Walk.Outside`, word for word. -/
theorem Lookups.of_outside {events : List Event} {d : Decoders} {traces : List (Option Trace)}
    {block first : F} {B : Bundle} {ctx : ConLeche.NestCtx}
    {table : ConLeche.Name → ConLeche.ConstantVal × Nat} {P : ConLeche.NestCtorNf → Prop}
    (outside : Walk.Outside events d traces block first B ctx table P) :
    Lookups events d traces block first B ctx table :=
  ⟨outside.family, outside.ctor, outside.container⟩

/-- The constructor table of the walk, as a total function. -/
noncomputable abbrev walkTable (roles : Roles) {before : Context} {groups : List SourceGroup}
    (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) :
    ConLeche.Name → ConLeche.ConstantVal × Nat :=
  fun n => ((certificateBlock roles src p w).table n).getD default

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {block first : F}
  {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}

/-! ## The constructor table -/

/-- A stored constructor of the source list is the entry of the table. -/
theorem table_of_source {n : ConLeche.Name} {cv : ConLeche.ConstantVal} {np nf : Nat}
    {parent : ConLeche.Name} (found : src.environment.find? n = some (.ctorInfo cv np nf parent)) :
    walkTable roles src p w n = (cv, nf) := by
  change (constructorTable src p w.sort n).getD default = _
  rw [constructorTable, found]
  rfl

/-- A constructor of the block is the entry of the table. -/
theorem table_of_block (scope : Typing.BlockScope before p) {t j : Nat} {m : Core.Families.Member}
    {x : Constructor} (member : p.original.members[t]? = some m) (ctor : m.ctors[j]? = some x) :
    walkTable roles src p w (indexNames.constant x.index) =
      (encodeConstant (formals p.original.numUniverses) x.toConstant, x.numFields) := by
  have own := RootWalk.own_of_scope (roles := roles) (src := src) (w := w) scope _
    (List.mem_map_of_mem (List.mem_of_getElem? member)) _
    (List.mem_map_of_mem (List.mem_of_getElem? ctor))
  exact congrArg (·.getD default) own

/-- The kept constructors of a container are the table entries of their names. -/
theorem table_of_lists {C : ConLeche.Name} {ns : List ConLeche.Name}
    {xs : List (ConLeche.ConstantVal × Nat × Nat)}
    (lists : RootWalk.Lists src.environment.find? C ns xs) :
    xs.map (fun e => (e.1, e.2.2)) = ns.map (walkTable roles src p w) := by
  induction lists with
  | nil => rfl
  | @cons n x _ _ sent _ ih =>
    obtain ⟨ci, found, entry⟩ := Option.bind_eq_some_iff.mp sent
    refine congrArg₂ List.cons ?_ ih
    cases ci with
    | ctorInfo cv np nf parent =>
      rw [RootWalk.nestCtorEntry_ctor] at entry
      split at entry
      · obtain rfl := Option.some.inj entry
        exact (table_of_source found).symm
      · cases entry
    | _ => cases entry

/-! ## The three lookups -/

/-- `NpViewInd` reads a family of the source list. -/
theorem family_of_request (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces) (same : Arrays.withLevels d traces = d)
    {roots : Digest → SourceGroup} {ctors : Nat → List Constant}
    (views : Tables.ViewInputs key params pvs traces events d block first src p w roots ctors)
    (former : Select.Materialized events d traces block first src)
    {i u ty np ni all cs : F}
    (sent : Unit events 241 [block, first, 0, i, u, ty, np, ni, all, cs]) :
    ∃ (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps),
      src.environment.find? (name d i) = some (.indInfo cv caps) ∧ cv.levelParams.length = u.val ∧
      cv.levelParams.Nodup ∧ cv.type = encode cv.levelParams (Substitution.readTerm d traces ty) ∧
      Core.exprLpb (Substitution.readTerm d traces ty) ≤ u.val ∧
      caps.all = Walk.readNames (walkBundle roles src p) d traces all := by
  obtain ⟨_, g, m, entry, npEq, niEq, allEq, csEq⟩ :=
    View.viewInd_of_request store views.checked views.history views.source views.data reader sent
  have found := View.find_viewRecord (View.source_names_nodup src)
    (former sent g m entry npEq niEq allEq csEq)
  obtain ⟨valid, slot, arity, type⟩ := entry
  have closed := valid.2.1.2.2
  rw [arity, type] at closed
  change m.former.index = d.slot i at slot
  change g.numUniverses = u.val at arity
  change m.former.type = readExpr d traces ty at type
  change src.environment.find? (indexNames.constant m.former.index) = _ at found
  rw [slot] at found
  simp only [Substitution.readTerm, same]
  refine ⟨_, _, found, ?_, Typing.formals_nodup _, ?_, closed, ?_⟩
  · exact (Typing.formals_length _).trans arity
  · exact congrArg (encode (formals g.numUniverses)) type
  · rw [Walk.readNames, Replace.readNames, same, allEq, List.map_map]
    rfl

/-- `NpFCtor` reads a constructor of the source list or of the block. -/
theorem ctor_of_request (store : Store key params pvs heights traces events d)
    (same : Arrays.withLevels d traces = d)
    {roots : Digest → SourceGroup} {ctors : Nat → List Constant}
    (views : Tables.ViewInputs key params pvs traces events d block first src p w roots ctors)
    (tables : View.BlockTables events d traces block first p w) (scope : Typing.BlockScope before p)
    (selected : ∀ {i u ty np nf : F}, Unit events 245 [block, first, i, u, ty, np, nf] →
      ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
        (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries)
    {i u ty np nf : F} (sent : Unit events 245 [block, first, i, u, ty, np, nf]) :
    let x := walkTable roles src p w (name d i)
    x.1.name = name d i ∧ x.2 = nf.val ∧ x.1.levelParams.length = u.val ∧ x.1.levelParams.Nodup ∧
      x.1.type = encode x.1.levelParams (Substitution.readTerm d traces ty) ∧
      Core.exprLpb (Substitution.readTerm d traces ty) ≤ u.val := by
  have complete := selected sent
  obtain ⟨row, among, r, live, msg⟩ :=
    View.viewProvider store.batch views.checked (rows := View.bus245) (by simp [View.buses]) (by decide) sent
  simp only [View.bus245, List.mem_cons, List.not_mem_nil, or_false] at among
  simp only [Substitution.readTerm, same]
  rcases among with rfl | rfl
  all_goals
    simp only [View.srcCtorFCtor, View.blkCtorFCtor, View.srcCtor, View.blkCtor, View.member,
      List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
  · have source : Active params events View.srcCtor r := ⟨live.live, live.zero, live.send, live.bound⟩
    obtain ⟨g, m, ctor, j, entry, _, _⟩ :=
      View.srcCtor_of_live store source views.history views.source views.data views.owner
    have found := View.find_sourceRecord (complete g m ctor j entry)
    obtain ⟨valid, slot, arity, type⟩ := entry
    have closed := valid.2.1.2.2
    rw [arity, type] at closed
    rw [slot] at found
    change ctor.index = _ at slot
    change g.numUniverses = _ at arity
    change ctor.type = _ at type
    rw [show name d (cell r.cur 126) = indexNames.constant (d.slot (cell r.cur 126)) from rfl,
      table_of_source (roles := roles) (p := p) (w := w) found]
    exact ⟨congrArg indexNames.constant slot, rfl, (Typing.formals_length _).trans arity,
      Typing.formals_nodup _, congrArg (encode (formals g.numUniverses)) type, closed⟩
  · have header := tables.header (live.request (bus := 222)
      (message := [c 83, c 90, c 135, c 132, c 117, c 102, c 99, c 120, c 105, c 126, c 108, c 114, c 123,
        c 129, c 138, c 168, c 93, c 141]) (by decide))
    obtain ⟨m, x, member, ctor, slot, fields, type⟩ := tables.constructors (live.request (bus := 227)
      (message := [c 83, c 90, c 175, c 96, c 144, c 111, c 178, c 187]) (by decide))
    have arity := header.1
    have closed := SealMembers.ctor_bound scope.bounds member ctor
    simp only [total] at arity slot fields type
    rw [arity, type] at closed
    rw [show name d (cell r.cur 144) = indexNames.constant x.index from
        congrArg indexNames.constant slot.symm,
      table_of_block scope member ctor]
    exact ⟨rfl, fields, (Typing.formals_length _).trans arity, Typing.formals_nodup _,
      congrArg (encode (formals p.original.numUniverses)) type, closed⟩

/-- `NpContainerRes` lists the table entries of the kept constructors. -/
theorem container_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : RootWalk.HelperChecks key) (layout : RootWalk.checkInventory key = true)
    (slots : SlotEquality events d)
    (view : RootWalk.Views events d traces block first (walkBundle roles src p) src.environment.find?)
    {i np cs : F} (sent : Unit events 286 [block, first, i, np, cs]) :
    ConLeche.nestContainer (certificateBlock roles src p w).ctx (name d i) =
      some (np.val, Walk.readCtors (walkTable roles src p w) (walkBundle roles src p) d traces cs) := by
  simp only [RootWalk.checkInventory, Bool.and_eq_true] at layout
  obtain ⟨xs, target, recorded⟩ :=
    RootWalk.npContainerRes_of_request (K := certificateBlock roles src p w) store checks
      (by simp only [layout]) (by simp only [layout]) (by simp only [layout]) slots view sent
  rw [target, table_of_lists (roles := roles) (p := p) (w := w) recorded]
  rfl

end VLean.K.Nested.Formation.WalkView
