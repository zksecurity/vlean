import Proof.K.Nested.Tables.Walk
import Proof.K.Nested.View

/-! The resolution lookups are discharged by the view family's theorems. The
table and body lookups follow from uniqueness of the entries at their indices. -/

set_option autoImplicit false
namespace VLean.K.Nested.Tables
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Shift (readTerm)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {p : PublicBlock} {w : RelaxedWitness} {b first : F}

/-- The inputs of the view family's interpretation at this certificate key:
the declaration history before the block, its source tables, the literal pins
and distinct names in the block's views. -/
structure ViewInputs (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (b first : F) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness)
    (roots : J0.Digest → SourceGroup) (ctors : Nat → List Constant) : Prop where
  checked : View.checkInventory key = true
  owner : Slot.checkOwner key = true
  history : View.Prefix key params pvs traces events d before first.val
  source : View.SourceTables events d before roots groups ctors
  data : View.SourceData events d before
  definitions : View.DefinitionReads key params pvs traces events d before first.val
  selection : View.SourceSelection events d b first src
  unique : ∀ s ∈ [1,2,3], ((View.introView src p w s).consts.map (·.name)).Nodup
  nat : Judgment.LiteralTyping.ReadsNatPin params d before.1 events
  natCtors : Judgment.LiteralTyping.ReadsNatCtorPins params d before.1 events
  strings : Judgment.LiteralTyping.ReadsStringPins params d before.1 events
  types : Judgment.LiteralTyping.ReadsSlotType before.1 d traces events

theorem resolveReads (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    {roots : J0.Digest → SourceGroup} {ctors : Nat → List Constant}
    (inputs : ViewInputs key params pvs traces events d b first src p w roots ctors)
    (block : View.BlockTables events d traces b first p w) {level : Nat} (bound : level < 4) :
    ResolveReads events d b first before.1 (View.introView src p w level) level where
  viewAny sent le := by
    obtain ⟨_, found⟩ := View.viewAny_of_request store inputs.checked inputs.history inputs.source
      inputs.data inputs.definitions inputs.owner reader inputs.selection block inputs.unique sent
    obtain ⟨ci, stored, _⟩ := View.viewType_later le bound found
    exact ⟨ci, stored⟩
  natSlot sent := by
    obtain ⟨⟨ty, rank, _, stored⟩, literal⟩ := View.lit_of_request store inputs.checked inputs.history
      inputs.nat inputs.natCtors inputs.strings inputs.types sent
    rcases literal with ⟨_, address, support⟩ | ⟨code, _⟩
    · exact ⟨ty, rank, address, stored, support⟩
    · exact ((by decide : (0 : F) ≠ 1) code).elim
  stringSlot sent := by
    obtain ⟨⟨ty, rank, _, stored⟩, literal⟩ := View.lit_of_request store inputs.checked inputs.history
      inputs.nat inputs.natCtors inputs.strings inputs.types sent
    rcases literal with ⟨code, _⟩ | ⟨_, address, support⟩
    · exact ((by decide : (1 : F) ≠ 0) code).elim
    · exact ⟨ty, rank, address, stored, support⟩

/-- At this key the header, and each table and body index, has one entry. The
header family provides each of these registers once. -/
structure EntriesUnique (events : List Event) (b first : F) : Prop where
  header : ∀ {pre post pre' post' : List F} {nt nt'}, pre.length = 11 → pre'.length = 11 →
    ((222, [b, first] ++ pre ++ nt :: post), (1 : F)) ∈ events →
    ((222, [b, first] ++ pre' ++ nt' :: post'), (1 : F)) ∈ events → nt = nt'
  table : ∀ {tb member ctor nf member' ctor' nf'},
    ((236, [b, first, tb, member, ctor, nf]), (1 : F)) ∈ events →
    ((236, [b, first, tb, member', ctor', nf']), (1 : F)) ∈ events →
    member = member' ∧ ctor = ctor' ∧ nf = nf'
  body : ∀ {tb i body body'}, ((237, [b, first, tb, i, body]), (1 : F)) ∈ events →
    ((237, [b, first, tb, i, body']), (1 : F)) ∈ events → body = body'

private theorem lookup {A B : Type} [Nonempty B] (R : A → B → Prop)
    (functional : ∀ a x y, R a x → R a y → x = y) : ∃ f : A → B, ∀ a x, R a x → f a = x :=
  ⟨fun a => Classical.epsilon (R a), fun a x h =>
    functional a _ _ (Classical.epsilon_spec (p := R a) ⟨x, h⟩) h⟩

/-- Unique entries determine the recorded tables. What remains about the
header family is the member count and the meaning of the constructor's type at
the certificate's levels. -/
theorem tableReads_of_unique (unique : EntriesUnique events b first)
    (members : ∀ {q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec},
      ((222, [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec]), (1 : F)) ∈ events →
      p.original.members.length = nm.val)
    (types : ∀ {i j id nf ty typer m ctor},
      ((227, [b, first, i, j, id, nf, ty, typer]), (1 : F)) ∈ events →
      p.original.members[i.val]? = some m → m.ctors[j.val]? = some ctor →
      readTerm (blockNames p.original.large) d traces typer =
        encode (formals p.original.numUniverses) ctor.type) :
    ∃ rows, TableReads events d traces b first p rows := by
  obtain ⟨count, counted⟩ := lookup
    (fun (_ : Unit) (nt : F) => ∃ pre post : List F, pre.length = 11 ∧
      ((222, [b, first] ++ pre ++ nt :: post), (1 : F)) ∈ events)
    (by rintro _ x y ⟨_, _, hx, sx⟩ ⟨_, _, hy, sy⟩; exact unique.header hx hy sx sy)
  obtain ⟨table, tabled⟩ := lookup
    (fun (tb : F) (x : F × F × F) => ((236, [b, first, tb, x.1, x.2.1, x.2.2]), (1 : F)) ∈ events)
    (by
      rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ hx hy
      obtain ⟨rfl, rfl, rfl⟩ := unique.table hx hy
      rfl)
  obtain ⟨body, stored⟩ := lookup
    (fun (x : F × F) (e : F) => ((237, [b, first, x.1, x.2, e]), (1 : F)) ∈ events)
    (fun _ _ _ hx hy => unique.body hx hy)
  let index (n : Nat) : F := Fin.ofNat 2013265921 n
  have indexed (x : F) : index x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  refine ⟨⟨(count ()).val, fun tb => (table (index tb)).1.val, fun tb => d.slot (table (index tb)).2.1,
    fun tb => (table (index tb)).2.2.val, fun tb i => readExpr d traces (body (index tb, index i))⟩, ?_⟩
  exact {
    counts := by
      intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      exact ⟨members sent, congrArg Fin.val (counted () nt
        ⟨[q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt], [rp, sort, isProp, rec], rfl, sent⟩)⟩
    constructorType := types
    entries := by
      intro tb member ctor nf sent
      simp only [indexed, tabled tb (member, ctor, nf) sent, and_self]
    bodies := by
      intro tb i e sent
      simp only [indexed, stored (tb, i) e sent] }

end VLean.K.Nested.Tables
