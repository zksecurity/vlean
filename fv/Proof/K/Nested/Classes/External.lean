import Proof.K.Nested.Classes.Steps
import Proof.K.Nested.View

/-! Discharging part of the external lookups: the view family gives the lookups of source
inductives and their absence, unique entries at each index determine the class columns, and
the certificate's opened parameters are never the store's sentinel. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness (level)
open Judgment.Application (Store)
open Shift (readTerm readTerms)
open Tables (blockNames)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups}

/-- The opened parameters are free variables, so none of them is `bvar 0`. -/
theorem openers_of_opened {n i : Nat} {e body : ConLeche.Expr} {vs : List ConLeche.Expr}
    (opened : ConLeche.openPisAtFvars n e i = some (vs, body)) : ∀ x ∈ vs, x ≠ .bvar 0 := by
  induction n generalizing e i vs body with
  | zero =>
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at opened
    simp [← opened.1]
  | succ n ih =>
    cases e <;> simp only [ConLeche.openPisAtFvars, reduceCtorEq] at opened
    split at opened
    · rename_i found
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj opened)
      intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · simp
      · exact ih found x tail
    · cases opened

/-- The inputs of the view family's interpretation used by these rules at this certificate
key. Only the former records reconstructed from the actual requests must be in the finite
source list. -/
structure SourceInputs (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (b first : F) (src : Sources before groups) (roots : J0.Digest → SourceGroup)
    (ctors : Nat → List Constant) : Prop where
  checked : View.checkInventory key = true
  history : View.Prefix key params pvs traces events d before first.val
  tables : View.SourceTables events d before roots groups ctors
  data : View.SourceData events d before
  negative : View.NegativeReads d events before first.val src.entries
  observed : View.SourceObservations before d events
  materialized : ∀ {i u ty np ni all cs},
    ((241, [b, first, 0, i, u, ty, np, ni, all, cs]), (1 : F)) ∈ events →
    ∀ g m, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty) (.former g m) →
      g.numParams = np.val → m.numIndices = ni.val →
      Arrays.readArray d traces all = g.members.map (fun x => .const x.former.index []) →
      Arrays.readArray d traces cs = m.ctors.map (fun x => .const x.index []) →
      (SourceEntry.former g m).record ∈ src.environment.consts

/-- The view family's theorems give the first two source lookups. The container and
constructor lookups are those of the walk family. -/
theorem sourceReads_of_view (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces) {roots : J0.Digest → SourceGroup}
    {ctors : Nat → List Constant}
    (inputs : SourceInputs key params pvs traces events d b first src roots ctors)
    (container : ∀ {i np cs}, ((286, [b, first, i, np, cs]), (1 : F)) ∈ events →
      ∃ ctors, ConLeche.targetCtorsOf (ConLeche.mkFEnv src.environment)
          (indexNames.constant (d.slot i)) = some (np.val, ctors) ∧
        readTerms indexNames d traces cs = ctors.map fun x => .const x.1.name [])
    (ctorEntry : ∀ {i slot np nf}, ((284, [b, first, i, slot, 1, np, nf]), (1 : F)) ∈ events →
      ∃ ci cv, src.environment.find? (indexNames.constant (d.slot slot)) = some ci ∧
        ConLeche.nestCtorEntry (indexNames.constant (d.slot i)) ci = some (cv, np.val, nf.val)) :
    SourceReads events d traces b first src.environment where
  ind sent := by
    have decoded := (View.viewInd_of_request store inputs.checked inputs.history inputs.tables
      inputs.data reader sent).2
    obtain ⟨caps, found, np, _⟩ := View.sourceInd_lookup decoded (inputs.materialized sent)
    obtain ⟨g, m, ⟨valid, _, arity, type⟩, _⟩ := decoded
    exact ⟨caps, found, np, arity ▸ type ▸ valid.2.1.2.2⟩
  notInd := fun {i} sent cv caps found => by
    obtain ⟨entry, mem, record⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have name := List.find?_some found
    have other := View.viewNot_of_request store inputs.checked (groups := groups) inputs.negative
      inputs.observed sent entry mem
    have slot : entry.index = d.slot i := by
      rw [beq_iff_eq, ← record] at name
      cases entry <;> exact indexNames_injective name
    cases entry with
    | former g m => exact other slot rfl (src.valid _ mem)
    | _ => simp [SourceEntry.record] at record
  container := container
  ctorEntry := ctorEntry

/-- At this key the header, and each class, constructor and slot index, has one entry. The
header family provides each of these registers once. -/
structure EntriesUnique (events : List Event) (b first : F) : Prop where
  header : ∀ {pre post pre' post' : List F} {nc nc'}, pre.length = 8 → pre'.length = 8 →
    ((222, [b, first] ++ pre ++ nc :: post), (1 : F)) ∈ events →
    ((222, [b, first] ++ pre' ++ nc' :: post'), (1 : F)) ∈ events → nc = nc'
  classes : ∀ {cls ind lvls ds np ni member nc ty ind' lvls' ds' np' ni' member' nc' ty'},
    ((232, [b, first, cls, ind, lvls, ds, np, ni, member, nc, ty]), (1 : F)) ∈ events →
    ((232, [b, first, cls, ind', lvls', ds', np', ni', member', nc', ty']), (1 : F)) ∈ events →
    ind = ind' ∧ lvls = lvls' ∧ ds = ds' ∧ np = np' ∧ ni = ni' ∧ member = member' ∧ nc = nc'
  ctors : ∀ {cls j slot nf slot' nf'}, ((233, [b, first, cls, j, slot, nf]), (1 : F)) ∈ events →
    ((233, [b, first, cls, j, slot', nf']), (1 : F)) ∈ events → slot = slot' ∧ nf = nf'
  slots : ∀ {s motive ind lvls ds cls ctor nIhs motive' ind' lvls' ds' cls' ctor' nIhs'},
    ((230, [b, first, s, motive, ind, lvls, ds, cls, ctor, nIhs]), (1 : F)) ∈ events →
    ((230, [b, first, s, motive', ind', lvls', ds', cls', ctor', nIhs']), (1 : F)) ∈ events →
    cls = cls'

/-- What remains about the header family once its entries are unique: each entry describes
the block or the recorded prefix layout at its own index. -/
structure LayoutReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  counts : ∀ {q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec},
    ((222, [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec]), (1 : F)) ∈ events →
    p.original.numParams = np.val ∧ p.original.members.length = nm.val ∧
    p.recPrefix = rp.val ∧ p.recursors.length = nr.val ∧ w.read.recCls.length = nr.val ∧
    w.read.slots.length = ns.val ∧
    w.sort = level (blockNames p.original.large) (Levels.read traces sort)
  arrays : ∀ {params holes tHoles phs chs idLv shLv recLv elim names recs apps},
    ((223, [b, first, params, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names, recs, apps]), (1 : F)) ∈ events →
    readTerms (blockNames p.original.large) d traces params = w.params ∧
    (Arrays.readLevels traces shLv).map (level (blockNames p.original.large)) =
      (formals p.original.numUniverses).map .param
  members : ∀ {i slot ni nc ty typer},
    ((226, [b, first, i, slot, ni, nc, ty, typer]), (1 : F)) ∈ events →
    ∃ m, p.original.members[i.val]? = some m ∧ m.former.index = d.slot slot ∧
      m.numIndices = ni.val ∧ m.ctors.length = nc.val
  constructors : ∀ {i j slot nf ty typer},
    ((227, [b, first, i, j, slot, nf, ty, typer]), (1 : F)) ∈ events →
    ∃ m ctor, p.original.members[i.val]? = some m ∧ m.ctors[j.val]? = some ctor ∧
      ctor.index = d.slot slot ∧ ctor.numFields = nf.val
  recursors : ∀ {i slot ni tgt nr ty cls gty},
    ((228, [b, first, i, slot, ni, tgt, nr, ty, cls, gty]), (1 : F)) ∈ events →
    ∃ r, p.recursors[i.val]? = some r ∧ r.numIndices = ni.val ∧
      readTerm (blockNames p.original.large) d traces ty =
        encode (recursorFormals p.original) r.constant.type ∧
      w.read.recCls[i.val]? = some cls.val
  slots : ∀ {s motive ind lvls ds cls ctor nIhs},
    ((230, [b, first, s, motive, ind, lvls, ds, cls, ctor, nIhs]), (1 : F)) ∈ events →
    SlotEntry d traces (blockNames p.original.large) w.read.slots (fun _ => cls.val)
      s motive ind lvls ds cls ctor nIhs
  ihs : ∀ {s l field cls}, ((231, [b, first, s, l, field, cls]), (1 : F)) ∈ events →
    ∃ c C ihs, w.read.slots[s.val]? = some (.minor c C ihs) ∧
      ihs[l.val]? = some (field.val, cls.val)

private theorem lookup {A B : Type} [Nonempty B] (R : A → B → Prop)
    (functional : ∀ a x y, R a x → R a y → x = y) : ∃ f : A → B, ∀ a x, R a x → f a = x :=
  ⟨fun a => Classical.epsilon (R a), fun a x h =>
    functional a _ _ (Classical.epsilon_spec (p := R a) ⟨x, h⟩) h⟩

/-- Unique entries determine the class columns and the slots' class column. -/
theorem headerReads_of_unique (unique : EntriesUnique events b first)
    (layout : LayoutReads events d traces b first p w) :
    ∃ rows slotClass, HeaderReads events d traces b first p w rows slotClass := by
  obtain ⟨count, counted⟩ := lookup
    (fun (_ : Unit) (nc : F) => ∃ pre post : List F, pre.length = 8 ∧
      ((222, [b, first] ++ pre ++ nc :: post), (1 : F)) ∈ events)
    (by rintro _ x y ⟨_, _, hx, sx⟩ ⟨_, _, hy, sy⟩; exact unique.header hx hy sx sy)
  obtain ⟨entry, entered⟩ := lookup
    (fun (cls : F) (x : F × F × F × F × F × F × F) => ∃ ty,
      ((232, [b, first, cls, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
        x.2.2.2.2.2.2, ty]), (1 : F)) ∈ events)
    (by
      rintro _ ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ ⟨_, hx⟩ ⟨_, hy⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := unique.classes hx hy
      rfl)
  obtain ⟨ctor, listed⟩ := lookup
    (fun (x : F × F) (y : F × F) => ((233, [b, first, x.1, x.2, y.1, y.2]), (1 : F)) ∈ events)
    (by
      rintro _ ⟨_, _⟩ ⟨_, _⟩ hx hy
      obtain ⟨rfl, rfl⟩ := unique.ctors hx hy
      rfl)
  obtain ⟨slot, slotted⟩ := lookup
    (fun (s : F) (cls : F) => ∃ motive ind lvls ds ctor nIhs,
      ((230, [b, first, s, motive, ind, lvls, ds, cls, ctor, nIhs]), (1 : F)) ∈ events)
    (by rintro _ x y ⟨_, _, _, _, _, _, hx⟩ ⟨_, _, _, _, _, _, hy⟩; exact unique.slots hx hy)
  let index (n : Nat) : F := Fin.ofNat 2013265921 n
  have indexed (x : F) : index x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  refine ⟨{ count := (count ()).val
            ind := fun i => d.slot (entry (index i)).1
            lvls := fun i => Arrays.readLevels traces (entry (index i)).2.1
            ds := fun i => Arrays.readArray d traces (entry (index i)).2.2.1
            numParams := fun i => (entry (index i)).2.2.2.1.val
            numIndices := fun i => (entry (index i)).2.2.2.2.1.val
            member := fun i => (entry (index i)).2.2.2.2.2.1.val
            numCtors := fun i => (entry (index i)).2.2.2.2.2.2.val
            ctor := fun i j => (d.slot (ctor (index i, index j)).1, (ctor (index i, index j)).2.val) },
    fun s => (slot (index s)).val, ?_⟩
  exact {
    counts := by
      intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := layout.counts sent
      exact ⟨h1, h2, h3, h4, h5, h6, congrArg Fin.val (counted () nc
        ⟨[q, nu, np, l, nm, nr, na, ns], [nmin, nrt, nt, rp, sort, isProp, rec], rfl, sent⟩), h7⟩
    arrays := layout.arrays
    members := layout.members
    constructors := layout.constructors
    recursors := layout.recursors
    slots := by
      intro s motive ind lvls ds cls x nIhs sent
      rcases layout.slots sent with ⟨on, _, found⟩ | other
      · refine .inl ⟨on, ?_, found⟩
        simp only [indexed]
        exact congrArg Fin.val (slotted s cls ⟨_, _, _, _, _, _, sent⟩)
      · exact .inr other
    ihs := layout.ihs
    classes := by
      intro cls ind lvls ds np ni member nc ty sent
      have found := entered cls (ind, lvls, ds, np, ni, member, nc) ⟨ty, sent⟩
      simp only [indexed, found, and_self]
    ctors := by
      intro cls j x nf sent
      simp only [indexed, listed (cls, j) (x, nf) sent] }

end VLean.K.Nested.Classes
