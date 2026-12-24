import Proof.K.Nested.Classes.External
import Proof.K.Nested.Classes.Satisfiable
import Proof.K.Derivation

/-! Interpretation of the `classes` providers in the nested public certificate.

A unit NpClasses request in a checked production K batch gives the certificate's class
fields: con-leche's pre-pass reads the recorded layout off the recursors' types, every
class's canonical key is closed over the parameters and resolves literally to its recorded
major, an outside class's parameters are typed and fit its stored former at the former
view, and every member has exactly one class. The entries of the header family, the source
and walk lookups and the head and comparison judgments below the inference rules enter as
`Reads`; none of them states a class resolution, a pin or a class count. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Shift (readTerm readTerms)
open Tables (blockNames)

/-- The conclusions of the eighteen buses at one certificate key. -/
structure Results (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) {before : Context} {groups : List SourceGroup} (roles : Roles)
    (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) (rows : ClassRows)
    (slotClass : Nat → Nat) : Prop where
  slots : ∀ {n mp dep e s : F}, ((334, [b, first, n, mp, dep, e, s]), (1 : F)) ∈ events →
    SlotsMeaning (ConLeche.classNPcOf (shape p w.sort) (ConLeche.mkFEnv src.environment))
      p.original.numParams slotClass w.read.slots n.val (positions d traces mp) dep.val
      (readTerm (blockNames p.original.large) d traces e) s.val
  minor : ∀ {mp dep dom s : F}, ((335, [b, first, mp, dep, dom, s]), (1 : F)) ∈ events →
    MinorMeaning p.original.numParams (positions d traces mp) dep.val
      (readTerm (blockNames p.original.large) d traces dom) w.read.slots s.val
  ihs : ∀ {mp dep fvs q s l : F}, ((336, [b, first, mp, dep, fvs, q, s, l]), (1 : F)) ∈ events →
    IhsMeaning p.original.numParams (positions d traces mp) dep.val
      (readTerms (blockNames p.original.large) d traces fvs) w.read.slots q.val s.val l.val
  find : ∀ {xs v j idx : F}, ((337, [xs, v, j, idx]), (1 : F)) ∈ events →
    FindMeaning (positions d traces xs) v.val j.val idx.val
  recursor : ∀ {i : F}, ((338, [b, first, i]), (1 : F)) ∈ events →
    ∃ rc cls, (shape p w.sort).recs[i.val]? = some rc ∧ w.read.recCls[i.val]? = some cls ∧
      recursorClass p.original.numParams (motivePositions w.read.slots w.read.slots.length) rc =
        some cls
  recursors : ∀ {i : F}, ((339, [b, first, i]), (1 : F)) ∈ events →
    i.val ≤ (shape p w.sort).recs.length ∧ ((shape p w.sort).recs.drop i.val).mapM
      (recursorClass p.original.numParams (motivePositions w.read.slots w.read.slots.length)) =
        some (w.read.recCls.drop i.val)
  read : ((340, [b, first]), (1 : F)) ∈ events →
    ReadMeaning p w.sort src.environment w.read slotClass
  numParams : ∀ {i n : F}, ((341, [b, first, i, n]), (1 : F)) ∈ events →
    n.val = ConLeche.classNPcOf (shape p w.sort) (ConLeche.mkFEnv src.environment)
      (indexNames.constant (d.slot i))
  scope : ∀ {cls : F}, ((342, [b, first, cls]), (1 : F)) ∈ events →
    KeyMeaning p w slotClass cls.val
  major : ∀ {cls : F}, ((343, [b, first, cls]), (1 : F)) ∈ events →
    MajorMeaning p w src.environment rows slotClass cls.val
  ctors : ∀ {cls j : F}, ((344, [b, first, cls, j]), (1 : F)) ∈ events →
    CtorsMeaning rows src.environment (shape p w.sort) cls.val j.val
  pins : ∀ {cls : F}, ((345, [b, first, cls]), (1 : F)) ∈ events →
    PinsAt before.1 (formerBundle roles src p) (ConLeche.mkFEnv src.environment)
      p.original.numParams
      (rows.major p.original.large src.environment (shape p w.sort) w.params cls.val)
  pinsDs : ∀ {cls j : F}, ((346, [b, first, cls, j]), (1 : F)) ∈ events →
    PinsDsMeaning roles src p rows cls.val j.val
  scan : ∀ {t cls hits : F}, ((347, [b, first, t, cls, hits]), (1 : F)) ∈ events →
    cls.val ≤ rows.count ∧ hits.val = memberHits rows t.val cls.val
  step : ∀ {cls : F}, ((348, [b, first, cls]), (1 : F)) ∈ events →
    ∀ i, cls.val ≤ i → i < rows.count → ClassMeaning roles src p w rows slotClass i
  done : ((349, [b, first]), (1 : F)) ∈ events →
    ClassesMeaning roles src p w
        (rows.majors p.original.large src.environment (shape p w.sort) w.params) ∧
      ∀ i < rows.count, CtorsMeaning rows src.environment (shape p w.sort) i 0
  scanAll : ∀ {t : F}, ((350, [b, first, t]), (1 : F)) ∈ events →
    ∀ i, t.val ≤ i → i < p.original.members.length → memberHits rows i 0 = 1
  motives : ∀ {s mp : F}, ((351, [b, first, s, mp]), (1 : F)) ∈ events →
    positions d traces mp = motivePositions w.read.slots s.val

theorem results_of_store {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : ClassRows}
    {slotClass : Nat → Nat} {before : Context} {groups : List SourceGroup}
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (injective : Function.Injective d.slot) (openers : ∀ x ∈ w.params, x ≠ .bvar 0)
    (roles : Roles) (src : Sources before groups)
    (reads : Reads events d traces b first roles src p w rows slotClass) :
    Results events (Arrays.withLevels d traces) traces b first roles src p w rows slotClass where
  slots := npCRSlots_of_request store rfl checked helpers injective w.sort reads.header
    reads.source reads.block
  minor := npCRMinor_of_request store rfl checked helpers reads.header
  ihs := npCRIh_of_request store checked helpers reads.header
  find := npFindN_of_request store checked helpers.infer.get
  recursor := npCRRec_of_request store checked helpers w.sort reads.header
  recursors := npCRRecAll_of_request store checked helpers w.sort reads.header
  read := npCRead_of_request store rfl checked helpers injective w.sort reads.header
    reads.source reads.block
  numParams := npNPc_of_request store checked helpers injective w.sort reads.header
    reads.source reads.block
  scope := npKeyOk_of_request store checked helpers openers reads.header
  major := npMajor_of_request store checked helpers injective openers reads.header reads.source
    reads.block
  ctors := npClsCtors_of_request store rfl checked helpers w.sort reads.header reads.source
  pins := npPins_of_request store checked helpers roles src reads.header reads.source reads.infers
  pinsDs := npPinsDs_of_request store checked helpers roles src reads.header reads.infers
  scan := npMemScan_of_request store checked reads.header
  step := npClassesStep_of_request store checked helpers injective openers roles src reads
  done := npClasses_of_request store checked helpers injective openers roles src reads
  scanAll := npMemScanAll_of_request store checked reads.header
  motives := npMotPos_of_request store checked reads.header

variable {key : OracleCircuit} {params : Array F} {events : List Event} {d : Decoders}
  {perm : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
  {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
  {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : ClassRows}
  {slotClass : Nat → Nat} {before : Context} {groups : List SourceGroup}

/-- All eighteen interpretations on a checked production batch, with the levels and arrays
read from its stores. -/
theorem results_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (injective : Function.Injective d.slot) (openers : ∀ x ∈ w.params, x ≠ .bvar 0)
    (roles : Roles) (src : Sources before groups)
    (reads : Reads events d witness.traces b first roles src p w rows slotClass) :
    Results events (Arrays.withLevels d witness.traces) witness.traces b first roles src p w rows
      slotClass :=
  let exprBatch := batch.expressionBatch keyChecks stores
  let store : Store key params witness.publicValues witness.heights witness.traces events
      (Arrays.withLevels d witness.traces) :=
    ⟨exprBatch, expressions, arrays, Arrays.agrees exprBatch helpers.infer.levels arrays d⟩
  results_of_store store checked helpers injective openers roles src reads

/-- The certificate's `classRead`, `classScopes`, `classCount`, `classes` and
`memberClasses` fields, for a witness which records the majors of the class entries. The
parameters are those opened from a former's type, as the certificate's `opened` field says. -/
theorem certificateClasses_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (injective : Function.Injective d.slot) (roles : Roles) (src : Sources before groups)
    {former body : ConLeche.Expr}
    (opened : ConLeche.openPisAtFvars (shape p w.sort).nP former 0 = some (w.params, body))
    (reads : Reads events d witness.traces b first roles src p w rows slotClass)
    (recorded : w.classes =
      rows.majors p.original.large src.environment (shape p w.sort) w.params)
    (sent : ((349, [b, first]), (1 : F)) ∈ events) : ClassesMeaning roles src p w w.classes := by
  rw [recorded]
  exact ((results_of_checked_batch keyChecks batch stores expressions arrays checked helpers
    injective (openers_of_opened opened) roles src reads).done sent).1

end VLean.K.Nested.Classes
