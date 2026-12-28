import Proof.K.Nested.RootWalk
import Proof.K.Nested.Formation.Installed
import Proof.K.Nested.Formation.MinorSlots
import Proof.K.Nested.Formation.Syntax

/-! The seal releases the root and the seed scan on the same pair of indices.
Use both walks at the witness of these tables, then collect the formation,
generation and installation results into the certificate used by admission. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Admission.Reserved (History annotations)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables} {hist : History}
  {block first : F} {ctors : Nat → List Constant} {arity : Nat → Nat}

abbrev Traversal (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (roles : Roles) (src : Sources before groups)
    (p : PublicBlock) (w : RelaxedWitness) :=
  RootWalk.Meaning events d traces block first (RootWalk.walkBundle roles src p)
    (RootWalk.certificateBlock roles src p w)

theorem seedReads (walk : Traversal events d traces block first roles src p w)
    (root : Gates.Sent events 300 [block, first]) :
    Gates.SeedReads events block first roles src p w := by
  intro i M sent atClass _
  have cert := walk.root root
  obtain ⟨N, found, result⟩ := walk.seed cert.params cert.holes sent
  obtain rfl : N = M := Option.some.inj (found.symm.trans atClass)
  exact result

theorem gateClauses (inv : Checks key) (ranks : View.checkDataRanks key = true)
    (set : Compare.Setting key params pvs heights traces events d)
    (tests : Occur.SlotTests params events d)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (certified : Gates.Sent events 408 [cell r.cur 56, cell r.cur 80])
    (released : Gates.Released events r) (labels : Nat → ConLeche.Name) (isK : Nat → Bool)
    (rep : HeaderRest.Represents d traces r H T (H.publicBlock d traces r labels isK) w)
    (sources : Gates.SourceReads events d before groups ctors arity (cell r.cur 56) (cell r.cur 80)) :
    let p := H.publicBlock d traces r labels isK
    Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w →
    Traversal events d traces (cell r.cur 56) (cell r.cur 80) roles src p w →
    Gates.Clauses roles src p w := by
  intro p formed walk
  have header := HeaderRest.base_check inv.tables.header
  have checks : Gates.Checks key := ⟨inv.gates, header, ranks, inv.members.helpers.tail,
    inv.members.helpers.spine, inv.never⟩
  have classes := Gates.ClassReads.of_entries header row set.store.batch inv.gates certified
    formed.entries
  exact Gates.clauses_of_released set.store checks inv.tables.get inv.tables.levels set.readLevels
    row base released labels isK (ctors := ctors) (arity := arity)
    ⟨Occur.indMemberReads_of_tests set.store inv.members.indMember tests, sources, classes,
      seedReads walk released.root, formed.flags, witnessReads rep set.readLevel⟩

/-- Conditions on the index and name assignment of the new constants in the
preceding context. Bounds on their terms are independent of this assignment. -/
structure Labeling (before : Context) (p : PublicBlock) : Prop where
  distinct : (p.constants.map (·.index)).Nodup
  fresh : ∀ c ∈ p.constants,
    before.1.slotPrivate c.index = false ∧ ∀ u t q, ¬before.1.constType c.index u t q
  names : (p.constants.map (·.name)).Nodup
  originalNames : ∀ m ∈ p.original.members,
    m.recursor.name = m.former.name.str "rec" ∧ m.isK = false
  auxNames : ∀ (i : Nat) a first, p.auxiliary[i]? = some a → p.original.members.head? = some first →
    a.constant.name = first.former.name.str ("rec_" ++ toString (i+1))

theorem scope_of_header (inv : Checks key) (set : Compare.Setting key params pvs heights traces events d)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (labels : Nat → ConLeche.Name) (isK : Nat → Bool)
    (named : Labeling before (H.publicBlock d traces r labels isK)) :
    Typing.BlockScope before (H.publicBlock d traces r labels isK) :=
  ⟨named.distinct, fun c h => (named.fresh c h).2,
    Syntax.formation_syntax set.store inv.tables set.readLevels labels isK row base⟩

theorem closeCertificate (inv : Checks key) (ranks : View.checkDataRanks key = true)
    (set : Compare.Setting key params pvs heights traces events d)
    (tests : Occur.SlotTests params events d)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (certified : Gates.Sent events 408 [cell r.cur 56, cell r.cur 80])
    (released : Gates.Released events r) (labels : Nat → ConLeche.Name) (isK : Nat → Bool)
    (rep : HeaderRest.Represents d traces r H T (H.publicBlock d traces r labels isK) w)
    (sources : Gates.SourceReads events d before groups ctors arity (cell r.cur 56) (cell r.cur 80)) :
    let p := H.publicBlock d traces r labels isK
    Labeling before p →
    Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w →
    Traversal events d traces (cell r.cur 56) (cell r.cur 80) roles src p w →
    Installed hist src p w →
    RelaxedCertificate roles (annotations hist) groups before p src w (p.published before roles) := by
  intro p named formed walk installed
  have data := Header.publicBlock_represents labels isK set.store
    (HeaderRest.base_check inv.tables.header) inv.tables.get set.readLevels row base rep.gtys
  have sizes := counts set.store.batch inv.tables.header row tables data rep formed released
  have gates := gateClauses inv ranks set tests row base certified released labels isK rep sources
    formed walk
  have root := RootWalk.Meaning.root_certificate walk released.root
  exact {
    originals := gates.originals
    nested := gates.nested
    fresh := ⟨named.distinct, named.fresh⟩
    names := named.names
    originalNames := named.originalNames
    auxNames := named.auxNames
    bounds := Syntax.bounds_of_header set.store inv.tables set.readLevels labels isK row base
    formerTelescopes := formed.members.formerTelescopes
    recursiveFlag := formed.members.recursiveFlag
    ctorHeads := formed.members.ctorHeads
    originalMajors := formed.members.originalMajors
    auxRules := gates.auxRules
    ruleKeys := formed.recursors.ruleKeys
    formersTyped := formed.members.formersTyped
    formersSort := formed.members.formersSort
    parameters := gates.parameters
    opened := formed.members.opened
    indices := formed.members.indices
    ctors := formed.members.ctors
    classRead := formed.classes.classRead
    classScopes := formed.classes.classScopes
    classCount := formed.classes.classCount
    classes := formed.classes.classes
    memberClasses := formed.classes.memberClasses
    rootSites := root.2
    root := root.1
    seeds := gates.seeds
    generated := formed.generated
    nestedClass := gates.nestedClass
    largeAllowed := gates.largeAllowed
    agree := formed.agree
    slots := sizes.slots
    kinds := sizes.kinds
    minors := sizes.minors
    records := sizes.records
    generatedLengths := sizes.generatedLengths
    streamTyped := formed.recursors.streamTyped
    generatedTypes := formed.recursors.generatedTypes
    generatedRules := formed.recursors.generatedRules
    recursorK := formed.recursors.recursorK
    ruleShapes := formed.recursors.ruleShapes
    majorsFire := formed.recursors.majorsFire
    ruleBinders := formed.recursors.ruleBinders
    streamTypes := formed.recursors.streamTypes
    streamRules := formed.recursors.streamRules
    tables := installed.tables
    projections := installed.projections
    iota := installed.iota
    publication := rfl }

end VLean.K.Nested.Formation
