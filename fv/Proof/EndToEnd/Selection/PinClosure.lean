import Proof.EndToEnd.Context

/-! The consumer pins the declarations behind the reserved names to the
checked-in kernel exports. When a resolved claim submits a pinned name, the
resolver walks the exports from that name along its own dependency edges and
matches every export it reaches with the submitted owner. The lemmas read this
off the successful execution, so the export table is never evaluated. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

open private Entry Entry.decl Entry.deps Entry.mk Owners Visit Visit.seen Visit.order Visit.mk
  visit declNames declDeps indexContext lookupDecl matchesDeclaration checkPins resolveClaim
  arithmeticPins interfacePins annotationPins
  from Proof.EndToEnd.Encoder

/-- The checked-in kernel exports, in the order in which the resolver indexes them. -/
def canonicalDeclarations : List Declaration :=
  (TermAdmission.ArithmeticCertificateData.declarations ++
    TermAdmission.StringCertificateData.declarations ++ Annotations.declarations).toList

/-- An export is reachable from a name when a chain of the resolver's
dependency edges leads to it from the export that declares the name. -/
inductive CanonicalReachable (n : Name) : Declaration → Prop
  | root {expected : Declaration} (mem : expected ∈ canonicalDeclarations)
      (owns : n ∈ declNames expected) : CanonicalReachable n expected
  | step {expected expected' : Declaration} {m : Name} (source : CanonicalReachable n expected)
      (mem : expected' ∈ canonicalDeclarations) (dep : m ∈ declDeps expected)
      (owns : m ∈ declNames expected') : CanonicalReachable n expected'

theorem CanonicalReachable.mem {n : Name} {expected : Declaration}
    (h : CanonicalReachable n expected) : expected ∈ canonicalDeclarations := by
  cases h <;> assumption

theorem CanonicalReachable.declares {n : Name} {expected : Declaration}
    (h : CanonicalReachable n expected) : ∃ m, m ∈ declNames expected := by
  cases h with
  | root _ owns => exact ⟨_, owns⟩
  | step _ _ _ owns => exact ⟨_, owns⟩

/-- Reachability composes along a name that a reached export depends on. -/
theorem CanonicalReachable.trans {n m : Name} {expected expected' : Declaration}
    (h : CanonicalReachable n expected) (dep : m ∈ declDeps expected)
    (h' : CanonicalReachable m expected') : CanonicalReachable n expected' := by
  induction h' with
  | root mem owns => exact .step h mem dep owns
  | step _ mem dep' owns ih => exact .step ih mem dep' owns

/-- The names that select a slice of the exports. -/
def pinNames : List Name := arithmeticPins ++ interfacePins ++ annotationPins

theorem interfacePins_subset {n : Name} (pin : n ∈ interfacePins) : n ∈ pinNames :=
  List.mem_append_left _ (List.mem_append_right _ pin)

/-- The part of the exports that the resolver matched with the context. -/
structure PinSlice (context slice : List Declaration) : Prop where
  /-- No name is declared twice in the exports. -/
  names : (canonicalDeclarations.flatMap declNames).Nodup
  /-- The slice consists of the exports that the submitted pins reach. -/
  reachable : ∀ expected ∈ slice, ∃ n ∈ pinNames, (∃ d ∈ context, n ∈ declNames d) ∧
    CanonicalReachable n expected
  /-- Each submitted pin is declared in the slice. -/
  roots : ∀ n ∈ pinNames, (∃ d ∈ context, n ∈ declNames d) →
    ∃ expected ∈ slice, n ∈ declNames expected
  /-- Every dependency in the slice is declared strictly earlier in it. -/
  earlier : ∀ (pre : List Declaration) (expected : Declaration) (post : List Declaration),
    slice = pre ++ expected :: post → ∀ n ∈ declDeps expected, ∃ e ∈ pre, n ∈ declNames e
  /-- One context declaration matches the export and declares the same names. -/
  matched : ∀ expected ∈ slice, ∃ actual ∈ context,
    (declNames actual).Perm (declNames expected) ∧ matchesDeclaration actual expected = true

private theorem matchesConstant_name {actual expected : ConstantVal}
    (h : matchesConstant actual expected = true) : actual.name = expected.name := by
  have same := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rw [same]
  rfl

private theorem matchesFamily_names {actual expected : List ConstantInfo}
    (nodup : (expected.map (·.name)).Nodup) (h : matchesFamily actual expected = true) :
    (actual.map (·.name)).Perm (expected.map (·.name)) := by
  unfold matchesFamily at h
  obtain ⟨h, pins⟩ := Bool.and_eq_true_iff.mp h
  have length : actual.length = expected.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  refine ((List.subperm_of_subset nodup ?_).perm_of_length_le (by simp [length])).symm
  intro n mem
  obtain ⟨pin, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨c, found, _⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp pins pin inside)
  have same : c.name = pin.name := by simpa using List.find?_some found
  exact List.mem_map.mpr ⟨c, List.mem_of_find?_eq_some found, same⟩

/-- Matching declarations declare the same names. -/
theorem matchesDeclaration_names {actual expected : Declaration}
    (nodup : (declNames expected).Nodup) (h : matchesDeclaration actual expected = true) :
    (declNames actual).Perm (declNames expected) := by
  unfold matchesDeclaration at h
  split at h
  · exact matchesFamily_names nodup (Bool.and_eq_true_iff.mp h).2
  · exact .of_eq (congrArg (fun n => [n]) (matchesConstant_name h))
  · exact .of_eq (congrArg (fun n => [n]) (matchesConstant_name h))
  · exact .of_eq (congrArg (fun n => [n])
      (matchesConstant_name (Bool.and_eq_true_iff.mp h).1))
  · exact .of_eq (congrArg (fun n => [n])
      (matchesConstant_name (Bool.and_eq_true_iff.mp h).1))
  · have same := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    exact .of_eq (congrArg (fun cv : ConstantVal => [cv.name]) same)
  · cases h

private theorem forIn_checked {f : Declaration → PUnit → Option (ForInStep PUnit)}
    (yields : ∀ a r, f a ⟨⟩ = some r → r = .yield ⟨⟩) :
    ∀ (l : List Declaration) (out : PUnit), forIn l ⟨⟩ f = some out →
      ∀ a ∈ l, ∃ r, f a ⟨⟩ = some r
  | [], _, _, _, mem => nomatch mem
  | a :: l, out, h, b, mem => by
    rw [List.forIn_cons] at h
    obtain ⟨r, first, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := yields a r first
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, first⟩
    · exact forIn_checked yields l out rest b mem

/-- The lookups and matches of a successful pin check. -/
private theorem checkPins_run {owners : Owners} {entries : Array Entry} {names : List Name}
    (h : checkPins owners entries names = some ())
    (used : (names.filter owners.contains).isEmpty = false) :
    ∃ pins records closure, indexContext canonicalDeclarations .anonymous = some (pins, records) ∧
      (names.filter owners.contains).foldlM (visit pins records (records.size + 1) [])
        (Visit.mk ∅ []) = some closure ∧
      ∀ expected ∈ Visit.order closure, ∃ n found, (declNames expected).head? = some n ∧
        lookupDecl owners entries n = some found ∧ matchesDeclaration found expected = true := by
  unfold checkPins at h
  dsimp only at h
  rw [ite_eq_right (by simp [used])] at h
  obtain ⟨⟨pins, records⟩, index, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨closure, walked, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨pins, records, closure, index, walked, ?_⟩
  obtain ⟨out, loop, _⟩ := Option.bind_eq_some_iff.mp h
  intro expected mem
  obtain ⟨_, body⟩ := forIn_checked (fun a r run => by
    obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
    exact (Option.some.inj run).symm) _ out loop expected mem
  obtain ⟨n, first, body⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨found, looked, body⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_, guarded, _⟩ := Option.bind_eq_some_iff.mp body
  exact ⟨n, found, first, looked, (Option.guard_eq_some' _).mp guarded⟩

/-- A looked up declaration is submitted. -/
private theorem Indexed.lookupDecl_mem {target : Name} {context : List Declaration}
    {owners : Owners} {entries : Array Entry} (indexed : Indexed target context owners entries)
    {n : Name} {d : Declaration} (h : lookupDecl owners entries n = some d) : d ∈ context := by
  unfold lookupDecl at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, entry, out⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d', at_, rfl⟩ := indexed.entry_eq entry
  obtain rfl : d' = d := Option.some.inj out
  exact List.mem_of_getElem? at_

/-- The schedule of a traversal of an index: it lists indexed declarations,
owns the roots, and puts the owner of each dependency strictly earlier. -/
private theorem walk_schedule {target : Name} {context : List Declaration} {owners : Owners}
    {entries : Array Entry} (indexed : Indexed target context owners entries)
    {P : Declaration → Prop} {roots : List Name} {fuel : Nat} {done : Visit}
    (walked : roots.foldlM (visit owners entries fuel []) (Visit.mk ∅ []) = some done)
    (start : ∀ n ∈ roots, ∀ d ∈ context, n ∈ declNames d → P d)
    (next : ∀ d, P d → ∀ n ∈ declDeps d, ∀ d' ∈ context, n ∈ declNames d' → P d') :
    (∀ d ∈ (Visit.order done).reverse, d ∈ context ∧ P d) ∧
      (∀ n ∈ roots, ∃ d ∈ (Visit.order done).reverse, n ∈ declNames d) ∧
      ∀ (pre : List Declaration) (d : Declaration) (post : List Declaration),
        (Visit.order done).reverse = pre ++ d :: post →
          ∀ n ∈ declDeps d, ∃ d' ∈ pre, n ∈ declNames d' := by
  have at_eq {id : Nat} {d : Declaration} (hit : context[id]? = some d) :
      declAt entries id = d := by
    have entry : entries[id]? = some (Entry.mk d (declDeps d)) := by
      rw [indexed.entry id, hit]
      rfl
    rw [declAt_eq entry]
  let R : Nat → Prop := fun id => ∀ d, context[id]? = some d → P d
  have closed : ∀ id e, R id → entries[id]? = some e → ∀ n ∈ Entry.deps e,
      ∀ id', owners[n]? = some id' → R id' := by
    intro id e rid entry n dep id' owner d' at'
    obtain ⟨d, at_, rfl⟩ := indexed.entry_eq entry
    obtain ⟨d'', at'', owns⟩ := (indexed.lookup n id').mp owner
    obtain rfl : d'' = d' := Option.some.inj (at''.symm.trans at')
    exact next d (rid d at_) n dep _ (List.mem_of_getElem? at') owns
  have rootReach : ∀ n ∈ roots, ∀ id, owners[n]? = some id → R id := by
    intro n dep id owner d at_
    obtain ⟨d', at', owns⟩ := (indexed.lookup n id).mp owner
    obtain rfl : d' = d := Option.some.inj (at'.symm.trans at_)
    exact start n dep _ (List.mem_of_getElem? at_) owns
  obtain ⟨ids, grown, rooted⟩ :=
    foldlM_visit_grows closed walked (tracks_empty entries) trivial rootReach
  have tracks : Tracks entries ids done := by simpa using grown.tracks
  have scheduled : Scheduled owners entries ids := by simpa using grown.scheduled
  have located : ∀ id ∈ ids, ∃ d, context[id]? = some d ∧ declAt entries id = d := by
    intro id mem
    have bound : id < context.length := indexed.size ▸ tracks.bound id mem
    exact ⟨_, List.getElem?_eq_getElem bound, at_eq (List.getElem?_eq_getElem bound)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro d mem
    rw [List.mem_reverse, tracks.order] at mem
    obtain ⟨id, hid, rfl⟩ := List.mem_map.mp mem
    obtain ⟨d, at_, eq⟩ := located id hid
    rw [eq]
    exact ⟨List.mem_of_getElem? at_, grown.reached id hid d at_⟩
  · intro n dep
    obtain ⟨id, hid, owner⟩ := rooted n dep
    obtain ⟨d, at_, owns⟩ := (indexed.lookup n id).mp owner
    refine ⟨d, ?_, owns⟩
    rw [List.mem_reverse, tracks.order]
    exact List.mem_map.mpr ⟨id, by simpa using hid, at_eq at_⟩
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
    exact ⟨d', List.mem_map.mpr ⟨id', List.mem_reverse.mp mem', at_eq at'⟩, owns'⟩

/-- A resolved claim that submits a pinned name matches a slice of the
exports. The slice is the same for all pins that the claim submits. -/
theorem resolveClaim_pinSlice {claim : Claim} {order : List Declaration}
    (resolved : resolveClaim claim = some order) {n : Name} (pin : n ∈ pinNames)
    {d : Declaration} (mem : d ∈ claim.context) (owns : n ∈ declNames d) :
    ∃ slice, PinSlice claim.context slice := by
  unfold resolveClaim at resolved
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨⟨owners, entries⟩, index, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, checked, _⟩ := Option.bind_eq_some_iff.mp h
  have indexed := indexContext_indexed index
  have required {m : Name} : m ∈ pinNames.filter owners.contains ↔
      m ∈ pinNames ∧ ∃ d ∈ claim.context, m ∈ declNames d := by
    rw [List.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
    constructor
    · rintro ⟨id, owner⟩
      obtain ⟨d, at_, owns⟩ := (indexed.lookup m id).mp owner
      exact ⟨d, List.mem_of_getElem? at_, owns⟩
    · rintro ⟨d, mem, owns⟩
      obtain ⟨id, at_⟩ := List.mem_iff_getElem?.mp mem
      exact ⟨id, (indexed.lookup m id).mpr ⟨d, at_, owns⟩⟩
  have used : (pinNames.filter owners.contains).isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨n, required.mpr ⟨pin, d, mem, owns⟩⟩
  obtain ⟨pins, records, closure, pinIndex, walked, found⟩ := checkPins_run checked used
  have canonical := indexContext_indexed pinIndex
  obtain ⟨inside, rooted, earlier⟩ := walk_schedule canonical
    (P := fun expected => ∃ n ∈ pinNames, (∃ d ∈ claim.context, n ∈ declNames d) ∧
      CanonicalReachable n expected) walked
    (fun m hm e he owns => ⟨m, (required.mp hm).1, (required.mp hm).2, .root he owns⟩)
    (fun _ ⟨m, hm, used, source⟩ _ dep e' he owns => ⟨m, hm, used, .step source he dep owns⟩)
  refine ⟨_, canonical.names_nodup, fun e he => (inside e he).2,
    fun m hm declared => rooted m (required.mpr ⟨hm, declared⟩), earlier, fun e he => ?_⟩
  obtain ⟨m, actual, _, looked, matched⟩ := found e (List.mem_reverse.mp he)
  exact ⟨actual, indexed.lookupDecl_mem looked,
    matchesDeclaration_names (canonical.nodup e (inside e he).1) matched, matched⟩

/-- A declared name has one owner in the exports. -/
theorem canonical_owner_unique (names : (canonicalDeclarations.flatMap declNames).Nodup)
    {e e' : Declaration} {n : Name} (mem : e ∈ canonicalDeclarations)
    (mem' : e' ∈ canonicalDeclarations) (owns : n ∈ declNames e) (owns' : n ∈ declNames e') :
    e = e' := by
  by_contra distinct
  have : Std.Symm (Function.onFun List.Disjoint declNames) :=
    ⟨fun _ _ disjoint => List.Disjoint.symm disjoint⟩
  exact (List.nodup_flatMap.mp names).2.forall mem mem' distinct owns owns'

namespace PinSlice

variable {context slice : List Declaration}

theorem mem_canonical (pins : PinSlice context slice) {e : Declaration} (mem : e ∈ slice) :
    e ∈ canonicalDeclarations :=
  let ⟨_, _, _, reached⟩ := pins.reachable e mem
  reached.mem

/-- The slice contains the owners of its dependencies. -/
theorem closed (pins : PinSlice context slice) {e : Declaration} (mem : e ∈ slice) {n : Name}
    (dep : n ∈ declDeps e) : ∃ e' ∈ slice, n ∈ declNames e' := by
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  obtain ⟨e', before, owns⟩ := pins.earlier pre e post split n dep
  exact ⟨e', split ▸ List.mem_append_left _ before, owns⟩

/-- The slice contains every export that a submitted pin reaches. -/
theorem mem_of_reachable (pins : PinSlice context slice) {n : Name} (pin : n ∈ pinNames)
    (declared : ∃ d ∈ context, n ∈ declNames d) {e : Declaration}
    (reached : CanonicalReachable n e) : e ∈ slice := by
  induction reached with
  | root mem owns =>
    obtain ⟨e', mem', owns'⟩ := pins.roots n pin declared
    exact canonical_owner_unique pins.names (pins.mem_canonical mem') mem owns' owns ▸ mem'
  | step _ mem dep owns ih =>
    obtain ⟨e', mem', owns'⟩ := pins.closed ih dep
    exact canonical_owner_unique pins.names (pins.mem_canonical mem') mem owns' owns ▸ mem'

/-- The slice is the set of exports that the submitted pins reach. -/
theorem mem_iff (pins : PinSlice context slice) {e : Declaration} :
    e ∈ slice ↔ ∃ n ∈ pinNames, (∃ d ∈ context, n ∈ declNames d) ∧ CanonicalReachable n e :=
  ⟨pins.reachable e, fun ⟨_, pin, declared, reached⟩ => pins.mem_of_reachable pin declared reached⟩

end PinSlice

/-- The export behind a submitted pin and everything that it reaches is
matched by the context, one submitted declaration for each export. -/
theorem resolveClaim_pin_closure {claim : Claim} {order : List Declaration}
    (resolved : resolveClaim claim = some order) {n : Name} (pin : n ∈ pinNames)
    {d : Declaration} (mem : d ∈ claim.context) (owns : n ∈ declNames d) :
    (∃! expected, expected ∈ canonicalDeclarations ∧ n ∈ declNames expected) ∧
      (∀ expected, CanonicalReachable n expected →
        ∃! actual, actual ∈ claim.context ∧
          (declNames actual).Perm (declNames expected) ∧
          matchesDeclaration actual expected = true) ∧
      ∀ expected, CanonicalReachable n expected → ∀ m ∈ declDeps expected,
        ∃! expected', CanonicalReachable n expected' ∧ m ∈ declNames expected' := by
  obtain ⟨slice, pins⟩ := resolveClaim_pinSlice resolved pin mem owns
  have declared : ∃ d ∈ claim.context, n ∈ declNames d := ⟨d, mem, owns⟩
  refine ⟨?_, fun expected reached => ?_, fun expected reached m dep => ?_⟩
  · obtain ⟨e, inside, owner⟩ := pins.roots n pin declared
    exact ⟨e, ⟨pins.mem_canonical inside, owner⟩, fun e' ⟨mem', owner'⟩ =>
      canonical_owner_unique pins.names mem' (pins.mem_canonical inside) owner' owner⟩
  · obtain ⟨actual, submitted, names, matched⟩ :=
      pins.matched expected (pins.mem_of_reachable pin declared reached)
    obtain ⟨m, hm⟩ := reached.declares
    exact ⟨actual, ⟨submitted, names, matched⟩, fun other ⟨mem', names', _⟩ =>
      (resolveClaim_resolved resolved).owner_unique mem' submitted
        (names'.mem_iff.mpr hm) (names.mem_iff.mpr hm)⟩
  · obtain ⟨e, inside, owner⟩ := pins.closed (pins.mem_of_reachable pin declared reached) dep
    exact ⟨e, ⟨.step reached (pins.mem_canonical inside) dep owner, owner⟩,
      fun e' ⟨reached', owner'⟩ =>
        canonical_owner_unique pins.names reached'.mem (pins.mem_canonical inside) owner' owner⟩

/-- Each name that a reached export declares belongs to a submitted
declaration that matches the export. -/
theorem resolveClaim_pin_matches {claim : Claim} {order : List Declaration}
    (resolved : resolveClaim claim = some order) {n : Name} (pin : n ∈ pinNames)
    {d : Declaration} (mem : d ∈ claim.context) (owns : n ∈ declNames d)
    {expected : Declaration} (reached : CanonicalReachable n expected) {m : Name}
    (declares : m ∈ declNames expected) :
    ∃ actual ∈ claim.context, m ∈ declNames actual ∧
      matchesDeclaration actual expected = true := by
  obtain ⟨actual, ⟨submitted, names, matched⟩, _⟩ :=
    (resolveClaim_pin_closure resolved pin mem owns).2.1 expected reached
  exact ⟨actual, submitted, names.mem_iff.mpr declares, matched⟩

/-- The interface pins: `String`, `String.ofList`, `Char`, `Char.ofNat`,
`List.nil` and `List.cons`. The export that declares a submitted one matches
its submitted owner `d`, and so does every export that it reaches. -/
theorem resolveClaim_interface_closure {claim : Claim} {order : List Declaration}
    (resolved : resolveClaim claim = some order) {n : Name} (pin : n ∈ interfacePins)
    {d : Declaration} (mem : d ∈ claim.context) (owns : n ∈ declNames d) :
    ∃ expected, CanonicalReachable n expected ∧ n ∈ declNames expected ∧
      matchesDeclaration d expected = true ∧
      ∀ expected', CanonicalReachable n expected' → ∀ m ∈ declNames expected',
        ∃ actual ∈ claim.context, m ∈ declNames actual ∧
          matchesDeclaration actual expected' = true := by
  have pin := interfacePins_subset pin
  obtain ⟨expected, ⟨inside, owner⟩, _⟩ := (resolveClaim_pin_closure resolved pin mem owns).1
  have reached : CanonicalReachable n expected := .root inside owner
  obtain ⟨actual, submitted, owns', matched⟩ :=
    resolveClaim_pin_matches resolved pin mem owns reached owner
  obtain rfl := (resolveClaim_resolved resolved).owner_unique mem submitted owns owns'
  exact ⟨expected, reached, owner, matched, fun _ reached' _ declares =>
    resolveClaim_pin_matches resolved pin mem owns reached' declares⟩

end VLean.EndToEnd.Encoder
