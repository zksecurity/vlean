import Proof.EndToEnd.Context.Dependencies
import Proof.EndToEnd.Context.Index
import Proof.EndToEnd.Context.Visit
import Proof.EndToEnd.Encoding

/-! The structured consumer encoder resolves and schedules exactly the
context it is given. A successful `resolveClaim` returns a permutation of
`claim.context` in which every declaration is reachable from the target type
along the resolver's dependency edges and follows the declarations that own
its dependencies. No unrelated declaration can enter the joint-model goal. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

open private Entry Entry.decl Entry.deps Entry.mk Owners Visit Visit.seen Visit.order Visit.mk
  visit declNames declDeps exprDeps indexContext checkDeclaration resolveClaim encodeDeclaration
  from Proof.EndToEnd.Encoder

/-- A context declaration is reachable when a chain of the resolver's
dependency edges leads to it from the target type. An edge goes from a name
in the target type's dependencies, or in a reachable declaration's, to the
context declaration that declares it. -/
inductive Reachable (claim : Claim) : Declaration → Prop
  | root {d : Declaration} {n : Name} (mem : d ∈ claim.context)
      (dep : n ∈ exprDeps [] claim.target.type) (owns : n ∈ declNames d) : Reachable claim d
  | step {d d' : Declaration} {n : Name} (source : Reachable claim d) (mem : d' ∈ claim.context)
      (dep : n ∈ declDeps d) (owns : n ∈ declNames d') : Reachable claim d'

theorem Reachable.mem {claim : Claim} {d : Declaration} (h : Reachable claim d) :
    d ∈ claim.context := by
  cases h <;> assumption

theorem Reachable.declares {claim : Claim} {d : Declaration} (h : Reachable claim d) :
    ∃ n, n ∈ declNames d := by
  cases h with
  | root _ _ owns => exact ⟨_, owns⟩
  | step _ _ _ owns => exact ⟨_, owns⟩

/-- A name the target type refers to reaches its declaring declaration. -/
theorem Reachable.of_refers {claim : Claim} {d : Declaration} {n : Name}
    (mem : d ∈ claim.context) (dep : Refers claim.target.type n) (owns : n ∈ declNames d) :
    Reachable claim d :=
  .root mem (mem_exprDeps.mpr (Or.inr dep)) owns

/-- A dependency edge out of a reachable declaration reaches its declaring declaration. -/
theorem Reachable.of_dependsOn {claim : Claim} {d d' : Declaration} {n : Name}
    (source : Reachable claim d) (mem : d' ∈ claim.context) (dep : DependsOn d n)
    (owns : n ∈ declNames d') : Reachable claim d' :=
  .step source mem (mem_declDeps.mpr dep) owns

/-- What a successful resolution establishes about the schedule `order`. -/
structure Resolved (claim : Claim) (order : List Declaration) : Prop where
  /-- The schedule lists the submitted context, no more and no less. -/
  perm : order.Perm claim.context
  /-- Every scheduled declaration is reachable from the target type. -/
  reachable : ∀ d ∈ order, Reachable claim d
  /-- Every dependency of a scheduled declaration is declared strictly earlier. -/
  earlier : ∀ (pre : List Declaration) (d : Declaration) (post : List Declaration),
    order = pre ++ d :: post → ∀ n ∈ declDeps d, ∃ d' ∈ pre, n ∈ declNames d'
  /-- Every dependency of the target type is declared in the schedule. -/
  roots : ∀ n ∈ exprDeps [] claim.target.type, ∃ d ∈ order, n ∈ declNames d
  /-- No name is declared twice, within or across context declarations. -/
  names : (claim.context.flatMap declNames).Nodup
  /-- No context declaration takes the anonymous name, the target's or `sorryAx`. -/
  fresh : ∀ d ∈ claim.context, ∀ n ∈ declNames d,
    n ≠ .anonymous ∧ n ≠ claim.target.name ∧ n ≠ sorryAxName
  /-- Every constant a context declaration contributes to the joint-model goal
  carries a name that declaration declares. -/
  declares : ∀ d ∈ claim.context, ∀ c ∈ d.constants, c.name ∈ declNames d

private theorem perm_range {ids : List Nat} {n : Nat} (nodup : ids.Nodup)
    (bound : ∀ id ∈ ids, id < n) (length : ids.length = n) : ids.Perm (List.range n) :=
  (List.subperm_of_subset nodup fun id mem => List.mem_range.mpr (bound id mem)).perm_of_length_le
    (by rw [List.length_range, length])

private theorem Indexed.declAt_eq {target : Name} {context : List Declaration} {owners : Owners}
    {entries : Array Entry} (indexed : Indexed target context owners entries) {id : Nat}
    {d : Declaration} (hit : context[id]? = some d) : declAt entries id = d := by
  have entry : entries[id]? = some (Entry.mk d (declDeps d)) := by
    rw [indexed.entry id, hit]
    rfl
  rw [Encoder.declAt_eq entry]

private theorem Indexed.map_declAt_range {target : Name} {context : List Declaration}
    {owners : Owners} {entries : Array Entry} (indexed : Indexed target context owners entries) :
    (List.range entries.size).map (declAt entries) = context := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, indexed.size]
  · intro i h₁ h₂
    rw [List.getElem_map, List.getElem_range]
    exact indexed.declAt_eq (List.getElem?_eq_getElem h₂)

private theorem forM_eq_some {α : Type} (f : α → Option Unit) :
    ∀ (l : List α), l.forM f = some () → ∀ a ∈ l, f a = some ()
  | [], _, _, mem => nomatch mem
  | _ :: l, h, a, mem => by
    rw [List.forM] at h
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp h
    cases mem with
    | head => exact first
    | tail _ mem => exact forM_eq_some f l rest a mem

private theorem name_atLps (c : ConstantInfo) (ps : List Name) : (c.atLps ps).name = c.name := by
  cases c <;> rfl

private theorem quotSound_name : (quotPin .sound).name = quotSoundName := by decide

/-- A checked quotient record is its slot's pin, names included. -/
private theorem checkDeclaration_quot {claim : Claim} {owners : Owners} {entries : Array Entry}
    {k : QuotKind} {cv : ConstantVal}
    (h : checkDeclaration claim owners entries (.quotDecl k cv) = some ()) :
    cv = (quotPin k).toConstantVal := by
  unfold checkDeclaration at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, pinned, _⟩ := Option.bind_eq_some_iff.mp h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ((Option.guard_eq_some' _).mp pinned)).2

/-- The constants the joint-model goal reads off a checked declaration carry
names the declaration declares. A quotient record contributes its slot's pin,
whose name the check ties to the record's. -/
private theorem checkDeclaration_declares {claim : Claim} {owners : Owners}
    {entries : Array Entry} {d : Declaration}
    (h : checkDeclaration claim owners entries d = some ()) :
    ∀ c ∈ d.constants, c.name ∈ declNames d := by
  intro c mem
  cases d with
  | axiomDecl cv =>
    simp only [Declaration.constants] at mem
    split at mem
    · next sound =>
      obtain rfl := List.mem_singleton.mp mem
      exact List.mem_singleton.mpr (((name_atLps _ _).trans quotSound_name).trans sound.symm)
    · split at mem
      · exact nomatch mem
      · obtain rfl := List.mem_singleton.mp mem
        exact List.mem_singleton.mpr rfl
  | defnDecl cv v hint =>
    simp only [Declaration.constants] at mem
    split at mem <;> obtain rfl := List.mem_singleton.mp mem <;> exact List.mem_singleton.mpr rfl
  | thmDecl cv v =>
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_singleton.mpr rfl
  | opaqueDecl cv v =>
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_singleton.mpr rfl
  | quotDecl k cv =>
    obtain rfl := List.mem_singleton.mp mem
    refine List.mem_singleton.mpr ((name_atLps _ _).trans ?_)
    rw [checkDeclaration_quot h]
    rfl
  | indDecl cs np => exact List.mem_map.mpr ⟨c, mem, rfl⟩

/-- A successful resolution returns the submitted context as a schedule.
Each declaration appears once, is reachable from the target type, and
follows the owners of all its dependencies. -/
theorem resolveClaim_resolved {claim : Claim} {order : List Declaration}
    (h : resolveClaim claim = some order) : Resolved claim order := by
  unfold resolveClaim at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨owners, entries⟩, index, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨done, walked, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, sized, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, checked, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl : (Visit.order done).reverse = order := Option.some.inj h
  have indexed := indexContext_indexed index
  have size : (Visit.seen done).size = entries.size := by
    simpa using (Option.guard_eq_some' _).mp sized
  let R : Nat → Prop := fun id => ∀ d, claim.context[id]? = some d → Reachable claim d
  have closed : ∀ id e, R id → entries[id]? = some e → ∀ n ∈ Entry.deps e,
      ∀ id', owners[n]? = some id' → R id' := by
    intro id e rid entry n dep id' owner d' at'
    obtain ⟨d, at_, rfl⟩ := indexed.entry_eq entry
    obtain ⟨d'', at'', owns⟩ := (indexed.lookup n id').mp owner
    obtain rfl : d'' = d' := Option.some.inj (at''.symm.trans at')
    exact .step (rid d at_) (List.mem_of_getElem? at') dep owns
  have rootReach : ∀ n ∈ exprDeps [] claim.target.type, ∀ id, owners[n]? = some id → R id := by
    intro n dep id owner d at_
    obtain ⟨d', at', owns⟩ := (indexed.lookup n id).mp owner
    obtain rfl : d' = d := Option.some.inj (at'.symm.trans at_)
    exact .root (List.mem_of_getElem? at_) dep owns
  obtain ⟨ids, grown, rooted⟩ :=
    foldlM_visit_grows closed walked (tracks_empty entries) trivial rootReach
  have tracks : Tracks entries ids done := by simpa using grown.tracks
  have scheduled : Scheduled owners entries ids := by simpa using grown.scheduled
  have located : ∀ id ∈ ids, ∃ d, claim.context[id]? = some d ∧ declAt entries id = d := by
    intro id mem
    have bound : id < claim.context.length := indexed.size ▸ tracks.bound id mem
    exact ⟨_, List.getElem?_eq_getElem bound, indexed.declAt_eq (List.getElem?_eq_getElem bound)⟩
  have perm : (Visit.order done).reverse.Perm claim.context := by
    rw [tracks.order]
    refine (List.reverse_perm _).trans ?_
    rw [← indexed.map_declAt_range]
    exact (perm_range tracks.nodup tracks.bound (tracks.size.symm.trans size)).map _
  refine ⟨perm, ?_, ?_, ?_, indexed.names_nodup, indexed.fresh, ?_⟩
  · intro d mem
    rw [List.mem_reverse, tracks.order] at mem
    obtain ⟨id, hid, rfl⟩ := List.mem_map.mp mem
    obtain ⟨d, at_, eq⟩ := located id hid
    rw [eq]
    exact grown.reached id hid d at_
  · intro pre d post split n dep
    rw [tracks.order, ← List.map_reverse] at split
    obtain ⟨a, rest, idsSplit, rfl, tail⟩ := List.map_eq_append_iff.mp split
    obtain ⟨id, b, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp tail
    have idsEq : ids = b.reverse ++ id :: a.reverse := by
      have := congrArg List.reverse idsSplit
      simpa using this
    obtain ⟨d, at_, eq⟩ := located id (by rw [idsEq]; simp)
    have entry : entries[id]? = some (Entry.mk d (declDeps d)) := by
      rw [indexed.entry id, at_]
      rfl
    rw [eq] at dep
    rw [idsEq] at scheduled
    obtain ⟨id', mem', owner'⟩ := scheduled.owned entry n dep
    obtain ⟨d', at', owns'⟩ := (indexed.lookup n id').mp owner'
    exact ⟨d', List.mem_map.mpr ⟨id', List.mem_reverse.mp mem', indexed.declAt_eq at'⟩, owns'⟩
  · intro n dep
    obtain ⟨id, hid, owner⟩ := rooted n dep
    obtain ⟨d, at_, owns⟩ := (indexed.lookup n id).mp owner
    refine ⟨d, ?_, owns⟩
    rw [List.mem_reverse, tracks.order]
    exact List.mem_map.mpr ⟨id, by simpa using hid, indexed.declAt_eq at_⟩
  · intro d mem
    exact checkDeclaration_declares
      (forM_eq_some _ _ checked d (List.mem_reverse.mp (perm.mem_iff.mpr mem)))

namespace Resolved

variable {claim : Claim} {order : List Declaration}

theorem mem_iff (resolved : Resolved claim order) {d : Declaration} :
    d ∈ order ↔ d ∈ claim.context :=
  resolved.perm.mem_iff

/-- The submitted context is exactly the set of declarations reachable from
the target type. -/
theorem context_iff (resolved : Resolved claim order) {d : Declaration} :
    d ∈ claim.context ↔ Reachable claim d :=
  ⟨fun mem => resolved.reachable d (resolved.mem_iff.mpr mem), Reachable.mem⟩

/-- The context is closed under dependency edges. -/
theorem closed (resolved : Resolved claim order) {d : Declaration} (mem : d ∈ claim.context)
    {n : Name} (dep : n ∈ declDeps d) : ∃ d' ∈ claim.context, n ∈ declNames d' := by
  obtain ⟨pre, post, split⟩ := List.append_of_mem (resolved.mem_iff.mpr mem)
  obtain ⟨d', before, owns⟩ := resolved.earlier pre d post split n dep
  exact ⟨d', resolved.mem_iff.mp (split ▸ List.mem_append_left _ before), owns⟩

/-- The target type refers neither to the target itself nor to `sorryAx`. -/
theorem root_fresh (resolved : Resolved claim order) {n : Name}
    (dep : n ∈ exprDeps [] claim.target.type) :
    n ≠ .anonymous ∧ n ≠ claim.target.name ∧ n ≠ sorryAxName := by
  obtain ⟨d, mem, owns⟩ := resolved.roots n dep
  exact resolved.fresh d (resolved.mem_iff.mp mem) n owns

/-- No context declaration depends on the target or on `sorryAx`. -/
theorem dep_fresh (resolved : Resolved claim order) {d : Declaration} (mem : d ∈ claim.context)
    {n : Name} (dep : n ∈ declDeps d) :
    n ≠ .anonymous ∧ n ≠ claim.target.name ∧ n ≠ sorryAxName := by
  obtain ⟨d', mem', owns⟩ := resolved.closed mem dep
  exact resolved.fresh d' mem' n owns

/-- A name has at most one declaring context declaration. -/
theorem owner_unique (resolved : Resolved claim order) {d d' : Declaration} {n : Name}
    (mem : d ∈ claim.context) (mem' : d' ∈ claim.context) (owns : n ∈ declNames d)
    (owns' : n ∈ declNames d') : d = d' := by
  by_contra distinct
  have : Std.Symm (Function.onFun List.Disjoint declNames) :=
    ⟨fun _ _ disjoint => List.Disjoint.symm disjoint⟩
  exact (List.nodup_flatMap.mp resolved.names).2.forall mem mem' distinct owns owns'

/-- No declaration is submitted twice. -/
theorem context_nodup (resolved : Resolved claim order) : claim.context.Nodup := by
  refine (List.nodup_flatMap.mp resolved.names).2.imp_of_mem ?_
  intro d d' mem _ disjoint same
  obtain ⟨n, owns⟩ := (resolved.context_iff.mp mem).declares
  exact disjoint owns (same ▸ owns)

theorem nodup (resolved : Resolved claim order) : order.Nodup :=
  resolved.perm.nodup_iff.mpr resolved.context_nodup

/-- Every scheduled declaration is used. The target type or a later
scheduled declaration depends on one of its names. -/
theorem used (resolved : Resolved claim order) {d : Declaration} (mem : d ∈ order) :
    (∃ n ∈ exprDeps [] claim.target.type, n ∈ declNames d) ∨
      ∃ pre user post n, order = pre ++ user :: post ∧ d ∈ pre ∧
        n ∈ declDeps user ∧ n ∈ declNames d := by
  cases resolved.reachable d mem with
  | root _ dep owns => exact Or.inl ⟨_, dep, owns⟩
  | @step user _ n source mem' dep owns =>
    obtain ⟨pre, post, split⟩ := List.append_of_mem (resolved.mem_iff.mpr source.mem)
    obtain ⟨d', before, owns'⟩ := resolved.earlier pre user post split n dep
    have same : d' = d := resolved.owner_unique
      (resolved.mem_iff.mp (split ▸ List.mem_append_left _ before)) mem' owns' owns
    exact Or.inr ⟨pre, user, post, n, split, same ▸ before, dep, owns⟩

/-- Every dependency of a scheduled declaration has an earlier position. -/
theorem earlier_index (resolved : Resolved claim order) {i : Nat} {d : Declaration}
    (at_ : order[i]? = some d) {n : Name} (dep : n ∈ declDeps d) :
    ∃ j d', j < i ∧ order[j]? = some d' ∧ n ∈ declNames d' := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have split : order = order.take i ++ order[i] :: order.drop (i + 1) := by simp
  obtain ⟨d', before, owns⟩ := resolved.earlier _ _ _ split n dep
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp before
  have lt : j < i := by
    rw [List.length_take] at hj
    omega
  exact ⟨j, _, lt, by rw [List.getElem_take]; exact List.getElem?_eq_getElem _, owns⟩

/-- A name a scheduled declaration depends on, read off its syntax, is
declared strictly earlier. -/
theorem dependsOn_earlier (resolved : Resolved claim order) {pre post : List Declaration}
    {d : Declaration} (split : order = pre ++ d :: post) {n : Name} (dep : DependsOn d n) :
    ∃ d' ∈ pre, n ∈ declNames d' :=
  resolved.earlier pre d post split n (mem_declDeps.mpr dep)

/-- A name the target type refers to is declared in the schedule. -/
theorem refers_declared (resolved : Resolved claim order) {n : Name}
    (dep : Refers claim.target.type n) : ∃ d ∈ order, n ∈ declNames d :=
  resolved.roots n (mem_exprDeps.mpr (Or.inr dep))

/-- The joint-model goal ranges over the target header and the constants of
declarations reachable from the target type, and nothing else. -/
theorem goal_iff (resolved : Resolved claim order) (c : ConstantInfo) :
    c ∈ ConstantInfo.thmInfo claim.target :: constantsOf claim.context ↔
      c = .thmInfo claim.target ∨ ∃ d, Reachable claim d ∧ c ∈ d.constants := by
  rw [List.mem_cons, constantsOf, List.mem_flatMap]
  exact or_congr_right (exists_congr fun d => and_congr_left fun _ => resolved.context_iff)

/-- Every context constant of the joint-model goal is declared, under its own
name, by a declaration reachable from the target type. -/
theorem constant_reachable (resolved : Resolved claim order) {c : ConstantInfo}
    (mem : c ∈ constantsOf claim.context) :
    ∃ d, Reachable claim d ∧ c ∈ d.constants ∧ c.name ∈ declNames d := by
  obtain ⟨d, mem, has⟩ := List.mem_flatMap.mp mem
  exact ⟨d, resolved.context_iff.mp mem, has, resolved.declares d mem c has⟩

/-- No context constant of the joint-model goal takes the target's name. -/
theorem constant_fresh (resolved : Resolved claim order) {c : ConstantInfo}
    (mem : c ∈ constantsOf claim.context) : c.name ≠ claim.target.name := by
  obtain ⟨d, mem, has⟩ := List.mem_flatMap.mp mem
  exact (resolved.fresh d mem c.name (resolved.declares d mem c has)).2.1

/-- The context contributes at most one constant under each name. -/
theorem constant_unique (resolved : Resolved claim order) {c c' : ConstantInfo}
    (mem : c ∈ constantsOf claim.context) (mem' : c' ∈ constantsOf claim.context)
    (same : c.name = c'.name) : c = c' := by
  obtain ⟨d, hd, has⟩ := List.mem_flatMap.mp mem
  obtain ⟨d', hd', has'⟩ := List.mem_flatMap.mp mem'
  have owns := resolved.declares d hd c has
  obtain rfl : d = d' :=
    resolved.owner_unique hd hd' owns (same ▸ resolved.declares d' hd' c' has')
  have nodup : (declNames d).Nodup := (List.nodup_flatMap.mp resolved.names).1 d hd
  cases d with
  | indDecl cs np => exact List.inj_on_of_nodup_map nodup has has' same
  | axiomDecl cv =>
    simp only [Declaration.constants] at has has'
    split at has <;> split at has' <;> simp_all
  | defnDecl cv v hint =>
    simp only [Declaration.constants] at has has'
    split at has <;> split at has' <;> simp_all
  | thmDecl cv v => exact (List.mem_singleton.mp has).trans (List.mem_singleton.mp has').symm
  | opaqueDecl cv v => exact (List.mem_singleton.mp has).trans (List.mem_singleton.mp has').symm
  | quotDecl k cv => exact (List.mem_singleton.mp has).trans (List.mem_singleton.mp has').symm

/-- The joint-model goal holds at most one constant under each name, the
target header included. -/
theorem goal_unique (resolved : Resolved claim order) {c c' : ConstantInfo}
    (mem : c ∈ ConstantInfo.thmInfo claim.target :: constantsOf claim.context)
    (mem' : c' ∈ ConstantInfo.thmInfo claim.target :: constantsOf claim.context)
    (same : c.name = c'.name) : c = c' := by
  rcases List.mem_cons.mp mem with rfl | mem <;> rcases List.mem_cons.mp mem' with rfl | mem'
  · rfl
  · exact absurd same.symm (resolved.constant_fresh mem')
  · exact absurd same (resolved.constant_fresh mem)
  · exact resolved.constant_unique mem mem' same

/-- A joint model of the claim is a model of the target header together with
the constants of the declarations its type reaches. -/
theorem hasModel_iff (resolved : Resolved claim order) (V : Type _) [SetTheory V] :
    HasModel V claim ↔ ∃ model, IsModel V model fun c =>
      c = .thmInfo claim.target ∨ ∃ d, Reachable claim d ∧ c ∈ d.constants := by
  unfold HasModel IsModel
  exact exists_congr fun model => forall_congr' fun c => imp_congr_left (resolved.goal_iff c)

end Resolved

/-- A successful claim program encodes, in dependency order, exactly the
submitted context, all of it reachable from the target type. -/
theorem claimProgram_resolved {claim : Claim} {a i : Ref} {schedule : Schedule}
    (h : claimProgram claim = some ((a, i), schedule)) :
    ∃ (order : List Declaration) (addresses : Addresses) (beforeTarget : Schedule),
      Resolved claim order ∧
      resolveClaim claim = some order ∧
      (order.foldlM encodeDeclaration []).run {} = some (addresses, beforeTarget) ∧
      (theoremHashes addresses claim.target).run beforeTarget = some ((a, i), schedule) := by
  obtain ⟨order, addresses, before, resolved, built, target⟩ := claimProgram_resolvedBuild h
  exact ⟨order, addresses, before, resolveClaim_resolved resolved, resolved, built, target⟩

/-- Every context declaration of an encoded claim is reachable from its target type. -/
theorem claimProgram_context_iff {claim : Claim} {a i : Ref} {schedule : Schedule}
    (h : claimProgram claim = some ((a, i), schedule)) {d : Declaration} :
    d ∈ claim.context ↔ Reachable claim d := by
  obtain ⟨_, _, _, resolved, _⟩ := claimProgram_resolved h
  exact resolved.context_iff

/-- The joint-model goal of an encoded claim contains no constant from an
unrelated declaration. -/
theorem claimProgram_hasModel_iff {claim : Claim} {a i : Ref} {schedule : Schedule}
    (h : claimProgram claim = some ((a, i), schedule)) (V : Type _) [SetTheory V] :
    HasModel V claim ↔ ∃ model, IsModel V model fun c =>
      c = .thmInfo claim.target ∨ ∃ d, Reachable claim d ∧ c ∈ d.constants := by
  obtain ⟨_, _, _, resolved, _⟩ := claimProgram_resolved h
  exact resolved.hasModel_iff V

/-- The schedule executed for an encoded claim covers exactly its context. -/
theorem ClaimExecution.resolved {log : J0.Log} {claim : Claim} {a i : Ref} {schedule : Schedule}
    {digests : Array Digest} {address info : Digest}
    (run : ClaimExecution log claim a i schedule digests address info) :
    ∃ (order : List Declaration) (addresses : Addresses) (beforeTarget : Schedule),
      Resolved claim order ∧
      resolveClaim claim = some order ∧
      (order.foldlM encodeDeclaration []).run {} = some (addresses, beforeTarget) ∧
      (theoremHashes addresses claim.target).run beforeTarget = some ((a, i), schedule) :=
  claimProgram_resolved run.program

theorem ClaimExecution.context_iff {log : J0.Log} {claim : Claim} {a i : Ref}
    {schedule : Schedule} {digests : Array Digest} {address info : Digest}
    (run : ClaimExecution log claim a i schedule digests address info) {d : Declaration} :
    d ∈ claim.context ↔ Reachable claim d :=
  claimProgram_context_iff run.program

theorem ClaimExecution.hasModel_iff {log : J0.Log} {claim : Claim} {a i : Ref}
    {schedule : Schedule} {digests : Array Digest} {address info : Digest}
    (run : ClaimExecution log claim a i schedule digests address info)
    (V : Type _) [SetTheory V] :
    HasModel V claim ↔ ∃ model, IsModel V model fun c =>
      c = .thmInfo claim.target ∨ ∃ d, Reachable claim d ∧ c ∈ d.constants :=
  claimProgram_hasModel_iff run.program V

/-- The resolver rejects a context with a declaration the target type does
not reach. -/
theorem resolveClaim_eq_none_of_unreachable {claim : Claim} {d : Declaration}
    (mem : d ∈ claim.context) (unreachable : ¬ Reachable claim d) : resolveClaim claim = none := by
  cases h : resolveClaim claim with
  | none => rfl
  | some order => exact absurd ((resolveClaim_resolved h).context_iff.mp mem) unreachable

theorem claimProgram_eq_none_of_unreachable {claim : Claim} {d : Declaration}
    (mem : d ∈ claim.context) (unreachable : ¬ Reachable claim d) : claimProgram claim = none := by
  unfold claimProgram
  rw [resolveClaim_eq_none_of_unreachable mem unreachable]
  rfl

/-- The consumer encoder returns no address for such a claim, without an
oracle query. -/
theorem encode_eq_none_of_unreachable {claim : Claim} {d : Declaration}
    (mem : d ∈ claim.context) (unreachable : ¬ Reachable claim d) : encode claim = pure none := by
  unfold encode
  rw [claimProgram_eq_none_of_unreachable mem unreachable]

#print axioms resolveClaim_resolved
#print axioms Resolved.context_iff
#print axioms Resolved.used
#print axioms Resolved.constant_reachable
#print axioms Resolved.goal_unique
#print axioms Resolved.hasModel_iff
#print axioms claimProgram_resolved
#print axioms claimProgram_hasModel_iff
#print axioms ClaimExecution.resolved
#print axioms ClaimExecution.hasModel_iff
#print axioms encode_eq_none_of_unreachable

end VLean.EndToEnd.Encoder
