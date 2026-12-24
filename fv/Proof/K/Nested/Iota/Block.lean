import Proof.K.Nested.Iota.Rules
import Proof.K.Nested.Iota.Install
import Proof.K.Nested.Header
import Proof.K.Nested.Tables.External
import Proof.K.Nested.View

/-! The block entries read by the `iota` rules, from the header tables and the
view family.

`BlockReads` is proved here for the public block recovered from the header
row at the same key. Its constructor entries are those of the environment
that the block installs. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Compare (UnitRequest)
open Header (Row Recovers)
open Admission.Reserved (History annotations)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups} {w : RelaxedWitness}
  {roots : J0.Digest → SourceGroup} {ctors : Nat → List Constant}

/-- The premises on one certificate key besides the header rows: the inputs of
the view family, the declaration names of the annotations, and the scopes of
the block, which the certificate states in its clauses `fresh` and `bounds`.
None of them mentions a rule equation. -/
structure Inputs (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (b first : F) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness)
    (roots : J0.Digest → SourceGroup) (ctors : Nat → List Constant) (names : History) : Prop where
  view : Tables.ViewInputs key params pvs traces events d b first src p w roots ctors
  /-- The selected sources contain every source constructor that is read. -/
  selected : ∀ {i u ty np nf : F}, UnitRequest events 245 [b, first, i, u, ty, np, nf] →
    ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
      (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries
  pins : View.AnnotationPins params traces events d names first.val
  scope : Typing.BlockScope before p
  recursors : ∀ r ∈ p.recursors,
    Core.exprLpb r.constant.type ≤ p.original.numUniverses + p.original.large.toNat

/-- The names of a block give its own universe parameters after the motive's. -/
theorem blockNames_own (large : Bool) (i : Nat) :
    (Tables.blockNames large).levelParam (large.toNat + i) = indexNames.levelParam i := by
  cases large <;> simp [Tables.blockNames]

theorem blockReads_of_header (store : Store key params pvs heights traces events d)
    (checked : Header.checkInventory key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) {j : Nat} {r : Frame} {T : Header.Tables}
    (row : Row key params pvs traces events Header.hdr j r)
    (tables : Recovers key params pvs traces events r T)
    (labels : Nat → ConLeche.Name) (isK : Nat → Bool) {names : History}
    (gtys : w.gtys = T.recs.map fun x => encode
      (recursorFormals (T.publicBlock d traces r labels isK).original) (readExpr d traces x.gty))
    (inputs : Inputs key params pvs traces events d (cell r.cur 56) (cell r.cur 80) src
      (T.publicBlock d traces r labels isK) w roots ctors names)
    (s : ConLeche.Level) (projections : List ConLeche.ProjTable) :
    BlockReads events d traces (Tables.blockNames (T.publicBlock d traces r labels isK).original.large)
      (cell r.cur 56) (cell r.cur 80) (shape (T.publicBlock d traces r labels isK) s)
      (T.publicBlock d traces r labels isK).recPrefix
      (T.publicBlock d traces r labels isK).original.large.toNat
      (installed src (T.publicBlock d traces r labels isK) s projections).find? (annotations names) := by
  have rep := Header.publicBlock_represents labels isK store checked get reader row tables gtys
  have entries := Header.publicBlock_recursors labels isK store checked get reader row tables
  have prefix_ := Header.publicBlock_recPrefix labels isK store checked get reader row tables
  have block := Header.blockTables store.batch checked row tables rep
  have facts := inputs.view
  have bounded := inputs.recursors
  have scope := inputs.scope
  have selected := @inputs.selected
  have pins := inputs.pins
  clear inputs
  generalize T.publicBlock d traces r labels isK = p at *
  have size : p.original.members.length = T.members.length := by
    simpa using congrArg List.length rep.members
  have at_ {i : Nat} {x : Header.RecData} (found : T.recs[i]? = some x) :
      (shape p s).recs[i]? = some
        { cvR := encodeConstant (recursorFormals p.original) (x.record d traces labels).constant
          rP := p.recPrefix, mI := p.recPrefix + x.numIndices.val, tgt := min i p.original.members.length
          rules := (x.record d traces labels).rules.map fun rule =>
            { ctor := indexNames.constant rule.ctor, nfields := rule.numFields, fire := .plain
              rhs := encode (recursorFormals p.original) rule.rhs }
          isK := false } := by
    simp only [shape, entries, List.getElem?_map, List.getElem?_zipIdx, found, Option.map_some, Nat.zero_add]
    rfl
  constructor
  · intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
    have read := Header.header_read store.batch checked row sent rfl
    simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, _, _, _, large, count, _, _, _, _, _, _, _, rp, _⟩ := read
    refine ⟨large ▸ rep.large.symm, ?_, rp ▸ prefix_.symm⟩
    rw [count, ← tables.members_length, ← size]
    simp [shape, ConLeche.BlockShape.k]
  · intro i slot ni tgt nr type cls gty sent
    obtain ⟨x, found, _, rfl, rfl, count, rfl, _⟩ := tables.rec_read store.batch checked row sent
    refine ⟨_, at_ found, rfl, rfl, ?_, by simpa [Header.RecData.record] using count, ?_⟩
    · change min _ _ = _
      rw [(Header.rec_facts store checked get reader row tables found).target, size, tables.members_length]
    · have listed : x.record d traces labels ∈ p.recursors :=
        entries ▸ List.mem_map_of_mem (List.mem_of_getElem? found)
      exact (Typing.term_recursorFormals p.original (bounded _ listed)).symm
  · intro i n ctor nf rhs gen sent
    obtain ⟨x, y, found, rule, rfl, rfl, _⟩ := tables.rule_read store.batch checked row sent
    refine ⟨_, { ctor := indexNames.constant (d.slot y.ctor), nfields := y.numFields.val, fire := .plain
                 rhs := encode (recursorFormals p.original) (readExpr d traces y.rhs) }, at_ found, ?_, rfl, rfl⟩
    simp only [Header.RecData.record, List.getElem?_map, rule, Option.map_some]
    rfl
  · intro slot arity type np nf sent
    obtain ⟨cv, parent, found, len, encoded⟩ := View.fCtor_of_request store facts.checked facts.history
      facts.source facts.data facts.owner block (installed_stores scope s projections)
      (installed_keeps scope s projections) (selected sent) sent
    obtain ⟨formal, defined⟩ := installed_ctor scope found
    refine ⟨cv, parent, found, len ▸ formal, encoded, ?_⟩
    rw [encoded, formal] at defined
    have bound := Typing.bounded_of_defined (Typing.formals_named _) defined
    rwa [Typing.formals_length, len] at bound
  · intro slot arity sent
    exact View.annRole_of_request store.batch facts.checked facts.owner pins sent

end VLean.K.Nested.Iota
