/-
Store observations and bus messages for declaration admission and inductive families.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
Rust sources in crates/vlean-circuit/src include air.rs (range, lt, le, provide,
provide_once), rule.rs (build, premise_when, optional, defeq_optional), store.rs
(expression_air, level_air, array_air, slot_air), axiom.rs (set), judgment.rs
and boundary.rs. Rust field maps come from vlean-cert/src/schema.rs loading
docs/rule-fields.json. lib.rs installs the 16-bit and 12-bit RangeAir tables
from vlean-spike/src/kernel/airs.rs. Hash tags and the quotient pins come from crates/vlean-hash/src.
AdmissionStore states Store.Valid separately for later results about validated
store tables and faithful decoders. No row constructor takes that hypothesis.
Raw rows retain child IDs and scope attributes. Decode and the store observations
must describe the same rows, with constant and projection slots decoded by Cell.val.
Store.successor witnesses the actual next valid row or the end of its ordered table. The digest type represents an eight-limb value.
Tagged hashes, compression and reserved pins are supplied by the interpretation.
An interpretation of tagged must start by compressing the zero digest with the
tag and zero-padded scalar header, then fold compress over the payload in order.
Trailing zero scalars do not distinguish headers. emptyAxioms denotes the hash
of the empty axiom set. No injectivity of tagged or compress is assumed.

Each row consumes trace membership in individual messages and offers all of its
enabled outputs together. An enabled free provider can serve multiple lookups.
A fixed provider contributes its boolean enable bit. A global trace interpretation must balance
multiplicities, check ordered neighbors, instantiate the hash observations and
validate the other AIRs, including the direct constructor and interface folds.
A complete trace must bind every enabled lookup to its bus, payload and count.
Fixed-only buses balance exact counts under the trace-size bound. Treating
individual reads as propositions does not itself enforce the multiset equation.
In particular ExprHash membership relies on the hash AIRs for closedness under
free variables, and FamilyName membership relies on a sorted (block,name) table.
In particular, lookup membership is simultaneous. Requiring a finite derivation
through every unranked lookup would lose staged declarations that read their seal.
For bit flags the complementary lookup gate (1 - flag) = 1 is written flag = 0.
Ranks on the wire identify providers and stage boundaries. The external typing
judgments erase derivation height and retain their usual decoded arities. A full
soundness theorem must connect ranked membership to derivations at the cited ranks.
Batch imports and the independent hashing rules are outside these definitions.

Inputs supplies Check, Infer, Red and DefEq. Its substitution fields default to
Inst, Abs, LInst and LInstS from Spec.Rules.Substitution, including their
projection constructors. Keeping the fields explicit preserves the statements
for arbitrary interpretations of the lookup buses. Other decoded structural and
level premises use Spec.Rules directly. The validated store and the address match count and
earlier-inner observations have the meanings given in InductiveStructural.

Dedicated AIR inventory at lib.rs KernelCircuit::{with_groups,airs}. Number
ranges below denote every installed variant in that range. Group tables preserve
the individual row selectors. The following producer and consumer paths are
external to the catalog admission statements unless a Lean item is named.

* store.rs level-store, expression-array-store and level-array-store provide
  Level, ExprArray and LevelArray to row field validation and structural reads.
  expression-{0..3} provide Expr and ExprPrivate, with LiteralCommit on arity 1.
  ExprPrivate is read by family-ctor, nested-copy-{type,ctor}, nested-visit-step,
  nested-template-snoc, nested-publish-{ctor,rule}, slot-store, parent expression
  rows and iota. slot-store provides Slot,
  SlotPrivate, NatOp, PublicSlotName and Declaration{Import,Export}Occurrence.
  Slot readers are all Rule::build rows with a Slot field (including admission,
  quotient, projection, iota, guards and nested checks), plus block-index-{nil,snoc},
  defeq-{eta,string}, direct-{start,nullary,unary,field}, expression-{2,3},
  import-opening-{0..10}, interface-expression-{3,8}, interface-member-{0..2},
  interface-rec-rule, open-expression-{3,8}, string-expand and string-list-{nil,cons}.
  SlotPrivate readers are adm-{empty,direct,direct-prop,family}, ctor-parent,
  direct-{nullary,unary,field}, expression-{2,3}, family-ctor, nested-copy-{type,ctor},
  nested-publish-{type,aux,ctor}, nested-scan-original, nested-site-{clear,replace,short},
  nested-visit-step, normal-partial-rec, red-iota and red-iota-{eta,k,string,succ},
  and stuck-{rec,rec-one,rec-opaque}. NatOp and occurrence messages support
  primitive reduction and boundary rows. public-slot-names only consumes
  PublicSlotName. AdmissionStore states selected invariants of these tables.
* axiom.rs axiom-set-store provides AxiomSet to declarations and seals.
  Readers include all Rule::build AxiomSet fields, expression rows, import
  openings, direct steps, empty/direct/quotient admission, ctor-field,
  axiom-set-prefix, axiom-singleton and axiom-union. axiom-set-prefix provides AxiomPrefix and AxiomMember to the
  prefix, set and subset rows. axiom-subset provides AxiomSubset to itself and axiom-union.
  axiom-singleton provides AxiomSingleton to adm-axiom. axiom-union provides
  AxiomUnion to point admission, adm-family, family-ctor, nested-spec-{ctor-step,
  member} and nested-publish-{type,aux,ctor,rule}, and to block/term stores.
* names.rs name-component and name-chunk provide NameChunks and NamePrefix
  for component recursion and slot validation. nested-name-component and
  nested-name-chunk provide NestedNameChunks and NestedNameChild.
  nested-selected-member and nested-selected-block provide NestedSelectedSpec
  and NestedSelectedBlock. nested-copy-ctor reads all three final facts.
* hash_air.rs digest-expression-{0,2..8} provide ExprHash. No FVAR form exists.
  literal-hash provides ExprHash for NAT/STR, LiteralValid, NatWords, NatBounded,
  NatDigit and StringScalar. literal-chunk provides LiteralChunks, NatDigit and
  StringScalar to the literal hash and arithmetic/string helpers. ExprHash is
  read by point, quotient, empty, direct and family admission, family-ctor,
  template-absent-step, nested-expand-{new,reuse}, nested-recursor-rule and
  nested-publish-{type,aux,ctor,rule}, and by the direct constructor fold.
  Import openings, iota, block, interface and open-expression hashes also
  read ExprHash.
  digest-level-{0..4} supply LevelHash. digest-level-list supplies LevelChain
  and LevelsHash to list folding, expression hashing and direct constructor steps.
  block-index-{nil,snoc} supply BlockIndex to block hashing. block-digest-self
  and block-digest-{0,2..10} supply BlockHash and BlockAxioms to adm-family,
  family-ctor and nested-spec-{ctor-nil,ctor-step}. block-spec-prefix supplies
  BlockSpecPrefix to block-type and its own fold. The four catalog claims
  digest, ldigest, ladigest and bldigest consume the corresponding digest only.
* interface.rs interface-expression-{0,2..10} supply InterfaceExpr to
  interface members, rules and child hashes. interface-member-{0,1,2}
  supply InterfaceItem, and role 2 also supplies InterfaceRecFold.
  interface-rec-rule extends InterfaceRecFold. interface-step extends
  InterfaceFold using InterfaceItem. The root row *is* transcribed as
  inductive_interfaces in InductiveFamily. Its InterfaceFold seeds the
  step row and its InterfaceRoot is read by all public member publications.
* rule.rs abstraction-scope supplies AbstractionScope to abs rows and itself.
  Its decoded nil/snoc judgments are in Spec.Rules.Substitution. admission-span
  is transcribed in Admission. rule/inductive.rs direct-start supplies
  DirectPrefix. direct-nullary, direct-unary and direct-field supply DirectPrefix,
  InterfaceRule, InterfaceFields, RecItem, NestedStageSlot, CtorData, Address,
  ExportCore, Admitted, ConstType and InterfaceCoordinate. direct-ctor-name
  supplies CtorName to those steps. family-member-name supplies FamilyName to
  adm-family, family-ctor and nested-publish-{type,aux,ctor}. All six dedicated
  admission AIRs are stated in AdmissionDirect. The catalog-only files therefore
  cover only part of the production of direct constructor facts.
* boundary.rs imports supplies ImportCore to import-opening-{0..10}. These rows
  provide VerifiedImport and Imported to imports and slot-store, Address, and
  optionally rank-zero ConstType. Kind 1 can supply ConstValue, kinds 4/5
  supply IndData/CtorData and kind 6 supplies RecData and optionally RecK.
  recursor-rule-chain provides RecChain and RecItem. Imported ConstType can
  serve quotients, nested-copy, nested-visit-step and nested-recursor-type.
  IndData serves nested-site, nested-scan, nested-ctors-seal and nested-recursor
  checks. CtorData and RecItem serve nested-recursor-rule. Address is read by
  quotients, block-type, ctor-parent, nested-recursor-rule and nested-publish-
  {ctor,rule}. Imported ConstType can also serve constant inference, delta,
  projections, literal typing, Nat constructors and reduction, delta-nat
  (guard.rs primitive_value), and string equality and expansion. RecData, RecK and RecItem feed iota
  and guards. IndData and CtorData feed equality, structure eta, projections
  and guards. Address also feeds constant, projection, block, interface and
  open-expression hashing, iota, guards and natural/string pins. These
  imported producers remain outside the Lean row definitions.
  exports provides BatchMode to adm-family-block, adm-nested-block, slot-store
  and judgment openings. export-leaf and export-node provide ExportTree to
  exports and tree parents. powers-of-two provides Power to export-node.
* judgment.rs open-expression-{0..10} provide OpenExprHash for open expression
  children and judgment commitments. judgment-import-{1..5} provide
  JudgmentImport and respectively Check, Infer, Red, DefEq and Leq at the
  boundary. judgment-export-{1..5} provide JudgmentExport. The former can
  supply ranked typing/equality/level reads wherever batch configuration allows.
* range16 and range12 supply Range and Range12 to range checks. poseidon2
  supplies Compress to tagged hashes and compression steps in all commitment
  families. These primitive AIRs and global bus balance are external.
-/
import Spec.Rules.InductiveStructural
import Spec.Rules.LevelOrder

set_option autoImplicit false

namespace VLean.AdmissionRules

open VLean.Core

abbrev Cell := Fin 2013265921
abbrev Digest := Vector Cell 8

def Ranged (x : Cell) : Prop := x.val < 2 ^ 28
def Lt28 (a b : Cell) : Prop := Ranged (b - a - 1)
def Le28 (a b : Cell) : Prop := Ranged (b - a)
def IsBit (x : Cell) : Prop := x = 0 ∨ x = 1
def bit (p : Prop) [Decidable p] : Cell := if p then 1 else 0
def bitOr (a b : Cell) : Cell := a + b - a * b

inductive Table where
  | expr | level | exprArray | levelArray | slot | axiomSet

inductive OrderedTable where
  | span | interfaces

inductive HashTag where
  | addrAxiom | addrBlock | addrDef | addrMember | addrOpaque | addrThm | blockInterface | core | indSpec | infoAxiom | infoCtor | infoDef | infoInd | infoOpaque | infoRec | infoThm | memberInterfaces | nameStr | recRule

-- store.rs expression_air. Tags 0..10 select bvar(index), fvar(depth,type),
-- sort(level), const(slot,levels), app(fn,arg), lam(domain,body), pi(domain,body),
-- let(type,value,body), proj(owner,index,target), natural literal or string literal.
structure ExprRow where
  kind : Cell
  x : Cell
  y : Cell
  z : Cell
  lbr : Cell
  fvb : Cell
  lpb : Cell
  axioms : Cell

structure LevelRow where
  kind : Cell
  x : Cell
  y : Cell
  lpb : Cell
  zero : Cell
  positive : Cell

structure ExprArrayRow where
  snoc : Cell
  prev : Cell
  entry : Cell
  len : Cell
  lbr : Cell
  fvb : Cell

structure LevelArrayRow where
  snoc : Cell
  prev : Cell
  entry : Cell
  len : Cell
  lpb : Cell

-- store.rs slot_air. Kinds 0..3 select axiom, definition, theorem and opaque.
-- Kinds 4..6 select inductive, constructor and recursor. Kinds 7..10 are Quot,
-- Quot.mk, Quot.lift and Quot.ind.
structure SlotRow where
  kind : Cell
  u : Cell
  ty : Cell
  value : Cell
  hasValue : Cell
  axioms : Cell
  rank : Cell
  name : Digest
  address : Digest

structure AxiomSetRow where
  len : Cell
  openFlag : Cell
  digest : Digest

structure Store where
  stored : Table → Cell → Prop
  successor : OrderedTable → Cell → Cell → Cell → Prop
  term : Cell → Expr
  decodeLevel : Cell → Level
  terms : Cell → List Expr
  universes : Cell → List Level
  privateSlot : Cell → Bool
  annotationCount : Nat → Nat → Nat
  earlierInner : Expr → Expr → Prop
  tagged : HashTag → List Cell → List Digest → Digest
  compress : Digest → Digest → Digest
  expr : Cell → ExprRow
  level : Cell → LevelRow
  exprArray : Cell → ExprArrayRow
  levelArray : Cell → LevelArrayRow
  slot : Cell → SlotRow
  axiomSet : Cell → AxiomSetRow
  emptyAxioms : Digest
  eqAddress : Digest
  eqType : Digest
  quot0Address : Digest
  quot0Core : Digest
  quot0Name : Digest
  quot0Type : Digest
  quot1Address : Digest
  quot1Core : Digest
  quot1Name : Digest
  quot1Type : Digest
  quot2Address : Digest
  quot2Core : Digest
  quot2Name : Digest
  quot2Type : Digest
  quot3Address : Digest
  quot3Core : Digest
  quot3Name : Digest
  quot3Type : Digest

def Store.allStored (s : Store) (table : Table) (ids : List Cell) : Prop :=
  ∀ id ∈ ids, s.stored table id

structure NestedBlockContext where
  block : Cell
  shadows : Cell
  templates : Cell
  publicCtors : Cell
  levels : Cell
  np : Cell
  shadowCtors : Cell
  sourceCtors : Cell
  ctorRecipes : Cell

structure RestoreContext where
  aliases : Cell
  targets : Cell
  auxTypes : Cell
  restoreTemplates : Cell
  auxCtors : Cell
  ctorSources : Cell
  restoreRecipes : Cell
  shifted : Cell

-- The Rust map message concatenates the block and restore contexts. Its producers and consumers
-- put templates and ctorRecipes into both positions. Keep the two wire positions
-- independently addressable when interpreting an arbitrary lookup.
structure MapsContext where
  blockContext : NestedBlockContext
  restore : RestoreContext
  shadowRecs : Cell
  publicRecs : Cell
  u : Cell
  count : Cell
  nminors : Cell
  isRec : Cell
  large : Cell
  privateRank : Cell
  hidden : Cell

structure NestedSealContext where
  maps : MapsContext
  first : Cell
  axioms : Cell
  root : Digest
  rank : Cell

structure FamilyContext where
  block : Cell
  recEntries : Cell
  params : Cell
  shifted : Cell
  pre : Cell
  motives : Cell
  ind : Cell
  recursor : Cell
  i : Cell
  offset : Cell
  ctors : Cell
  minors : Cell
  rhses : Cell
  indConst : Cell
  motive : Cell
  recApplied : Cell
  recConst : Cell
  level : Cell
  large : Cell
  axioms : Cell
  ready : Cell
  rank : Cell
  indexCount : Cell
  root : Digest

structure FamilyGroupContext where
  block : Cell
  recEntries : Cell
  params : Cell
  shifted : Cell
  pre : Cell
  motives : Cell
  minors : Cell
  level : Cell
  large : Cell
  axioms : Cell
  first : Cell
  ready : Cell
  rank : Cell
  isPrivate : Cell
  root : Digest

-- Contexts flatten recursively in field declaration order along the bus wires. A Digest occupies eight wires.
inductive Fact where
  | address (slot : Cell) (address : Digest)
  | admissionSpan (staged owner first last : Cell)
  | admitted (slot rank : Cell)
  | annotation (expr stripped : Cell)
  | apps (head args result : Cell)
  | arrayOccurs (array block hit : Cell)
  | arrayReverse (array reversed : Cell)
  | axiomSingleton (setId : Cell) (address : Digest)
  | axiomUnion (result first second third : Cell)
  | batchMode (mode : Cell)
  | blockAxioms (block expr setId : Cell)
  | blockDone (block first last sealKind : Cell)
  | blockHash (block expr : Cell) (digest : Digest)
  | blockSpecPrefix (u np count endIndex : Cell) (root : Digest)
  | blockType (root : Digest) (u params count index slot : Cell)
  | check (term typeId rank : Cell)
  | closeLam (body locals result : Cell)
  | closePi (body locals result : Cell)
  | concat (left right result : Cell)
  | constType (slot universes typeId rank : Cell)
  | constValue (slot value rank : Cell)
  | contains (array target hit : Cell)
  | ctorData (slot params fields rank : Cell)
  | ctorField (ind ctor domain rank : Cell)
  | ctorOf (ctor parent index : Cell)
  | defEq (left right mode rank : Cell)
  | directBlock (ind recursor ctors levels recConst major prop last first : Cell) (root : Digest)
  | directPrefix
      (ind recursor ctors levels recConst major prop k ctorPrefix rulePrefix result : Cell)
      (recursive : Cell)
      (spec rules : Digest)
  | directRuleCheck (recursor entry rhs count fields rank : Cell)
  | exportCore (slot : Cell) (core : Digest)
  | exprHash (expr : Cell) (digest : Digest)
  | exprPrivate (expr isPrivate : Cell)
  | familyChain (context : FamilyContext) (j memberAxioms recursive erasable nullary : Cell) (spec rules : Digest)
  | familyContext (context : FamilyContext)
  | familyFields (block fields domains resultIndices level erasable rank : Cell)
  | familyGroup (context : FamilyGroupContext) (recursive : Cell)
  | familyGroupChain (context : FamilyGroupContext) (i offset accumulated recursive erasable : Cell) (spec : Digest)
  | familyHyps
      (block recEntries params shifted pre motives minDepth fields domains hyps calls : Cell)
      (recursive rank : Cell)
  | familyName (block member : Cell) (name : Digest)
  | familySeal (block recEntries u params count minors recursive large isPrivate rank : Cell)
  | familyTarget
      (block recEntries params shifted pre motives target indConst motive recApplied indices : Cell)
  | familyType (block slot last first : Cell)
  | get (array index result : Cell)
  | indApp (term block index levels params count : Cell)
  | indData (slot params indices constructors recursive rank : Cell)
  | indMember (slot block hit : Cell)
  | infer (term typeId rank : Cell)
  | inst (expr args cutoff result : Cell)
  | interfaceAdmission (rank : Cell)
  | interfaceCoordinate (rank slot role i j : Cell)
  | interfaceFields (rank slot role i j field0 field1 field2 field3 field4 field5 field6 : Cell)
  | interfaceFold (rank total position role i j : Cell) (digest : Digest)
  | interfaceRoot (rank : Cell) (digest : Digest)
  | interfaceRule (rank recursor index ctor fields rhs : Cell)
  | lInst (expr levels result : Cell)
  | lInstS (expr levels result : Cell)
  | lNorm (level normal : Cell)
  | lamTail (expr count tail : Cell)
  | leq (small smallOffset large largeOffset rank : Cell)
  | levelParams (array start : Cell)
  | localsAfter (locals minDepth : Cell)
  | nestedBlockSpec (context : NestedBlockContext) (i offset : Cell) (spec : Digest) (axioms rank : Cell)
  | nestedCompiled (context : NestedBlockContext) (rank : Cell)
  | nestedCopy (parent source levels args params out rank : Cell)
  | nestedCtorCopies (parent levels args params raw ctors endIndex rank : Cell)
  | nestedCtorList (recipe raw ctors rank : Cell)
  | nestedCtorSpec (context : NestedBlockContext) (i offset nctors j : Cell) (spec : Digest) (axioms rank : Cell)
  | nestedExpand (block shadows templates params levels expr out before after rank : Cell)
  | nestedInner (context : NestedSealContext) (i completedRules offset : Cell) (rules : Digest)
  | nestedMaps (context : MapsContext) (rank : Cell)
  | nestedMiss (expr block rank : Cell)
  | nestedNameChild (parent child : Digest)
  | nestedOuter (context : NestedSealContext) (i offset total : Cell) (spec : Digest)
  | nestedRecRule (context : MapsContext) (i recursor j source fields rhs rank : Cell)
  | nestedRecType (context : MapsContext) (i recursor indices nctors rank : Cell)
  | nestedRestore (context : RestoreContext) (params source result rank : Cell)
  | nestedRestored (context : RestoreContext) (nparams source result rank : Cell)
  | nestedRoot (context : NestedBlockContext) (root : Digest) (axioms rank : Cell)
  | nestedScan (context : NestedBlockContext) (i cursor offset shadowOffset rank : Cell)
  | nestedSelectedBlock (u np count i endIndex : Cell) (spec root : Digest)
  | nestedSelectedSpec (parent : Digest) (nctors j endIndex : Cell) (name spec : Digest)
  | nestedSite (expr block container levels args indices rank : Cell)
  | nestedStageSlot (owner slot first last : Cell)
  | nestedTemplatesChecked (templates hidden rank : Cell)
  | nestedTypeGroup
      (block shadows templates params args levels start u np count : Cell)
      (root : Digest)
      (endIndex rank : Cell)
  | nestedVisit (context : NestedBlockContext) (parent raw start offset original shadowOffset sources recipe j cursor rank : Cell)
  | occurs (expr block hit : Cell)
  | openTele (typeId block params raw locals domains opened rank : Cell)
  | piTail (expr count tail : Cell)
  | pos (level : Cell)
  | privateFamilyUse (block last : Cell)
  | privateRecItem (recursor index ctor fields rhs rank : Cell)
  | range (value : Cell)
  | recData (slot majorIndex indices rank : Cell)
  | recItem (recursor index : Cell) (digest : Digest)
  | recK (slot params rank : Cell)
  | recursorRuleCheck (recursor pre indices major binders rhs rank : Cell)
  | red (src dst rank : Cell)
  | scopeClear (expr hidden : Cell)
  | slotPrivate (slot isPrivate : Cell)
  | spine (expr head args : Cell)
  | templateAbsent (templates nparams endIndex : Cell) (digest : Digest)
  | uniform (expr block params levels : Cell)
  | zero (level : Cell)

inductive Multiplicity where
  | free | fixed

structure Publication where
  enabled : Cell
  multiplicity : Multiplicity
  fact : Fact

-- air.rs Spec::provide and Spec::provide_once, on a valid row.
def Publication.allowsCount (p : Publication) (count : Cell) : Prop :=
  match p.multiplicity with
  | .free => (1 - p.enabled) * count = 0
  | .fixed => IsBit p.enabled ∧ count = p.enabled

structure Inputs (s : Store) where
  available : Fact → Prop
  check : Expr → Expr → Prop
  infer : Expr → Expr → Prop
  red : Expr → Expr → Prop
  defEq : Expr → Expr → Bool → Prop
  inst : Expr → List Expr → Nat → Expr → Prop := Inst
  abs : Expr → List Expr → Nat → Nat → Expr → Prop := Abs
  linst : Expr → List Level → Expr → Prop := LInst
  linstS : Expr → List Level → Expr → Prop := LInstS

-- Membership retains the exact IDs and rank. These are the decoded judgments
-- attached to lookups for which a term-level transcription is available.
def Inputs.meaning {s : Store} (j : Inputs s) : Fact → Prop
  | .check x0 x1 _ => j.check (s.term x0) (s.term x1)
  | .infer x0 x1 _ => j.infer (s.term x0) (s.term x1)
  | .red x0 x1 _ => j.red (s.term x0) (s.term x1)
  | .defEq x0 x1 x2 _ => j.defEq (s.term x0) (s.term x1) (x2 == 1)
  | .apps x0 x1 x2 => Apps (s.term x0) (s.terms x1) (s.term x2)
  | .lInstS x0 x1 x2 => j.linstS (s.term x0) (s.universes x1) (s.term x2)
  | .lInst x0 x1 x2 => j.linst (s.term x0) (s.universes x1) (s.term x2)
  | .inst x0 x1 x2 x3 => j.inst (s.term x0) (s.terms x1) x2.val (s.term x3)
  | .get x0 x1 x2 => Get (s.terms x0) x1.val (s.term x2)
  | .concat x0 x1 x2 => Concat (s.terms x0) (s.terms x1) (s.terms x2)
  | .localsAfter x0 x1 => LocalsAfter (s.terms x0) x1.val
  | .indMember x0 x1 x2 => IndMember x0.val (s.terms x1) (x2 == 1)
  | .occurs x0 x1 x2 => Occurs (s.term x0) (s.terms x1) (x2 == 1)
  | .arrayOccurs x0 x1 x2 => ArrayOccurs (s.terms x0) (s.terms x1) (x2 == 1)
  | .uniform x0 x1 x2 x3 => Uniform (s.term x0) (s.terms x1) (s.terms x2) (s.universes x3)
  | .indApp x0 x1 x2 x3 x4 x5 => IndApp (s.term x0) (s.terms x1) x2.val (s.universes x3) (s.terms x4) x5.val
  | .annotation x0 x1 => (Annotation s.annotationCount s.earlierInner) (s.term x0) (s.term x1)
  | .contains x0 x1 x2 => Contains (s.terms x0) (s.term x1) (x2 == 1)
  | .piTail x0 x1 x2 => PiTail (s.term x0) x1.val (s.term x2)
  | .lamTail x0 x1 x2 => LamTail (s.term x0) x1.val (s.term x2)
  | .arrayReverse x0 x1 => ArrayReverse (s.terms x0) (s.terms x1)
  | .levelParams x0 x1 => LevelParams (s.universes x0) x1.val
  | .pos x0 => Pos (s.decodeLevel x0)
  | .zero x0 => VLean.Core.Zero (s.decodeLevel x0)
  | .lNorm x0 x1 => LNorm (s.decodeLevel x0) (s.decodeLevel x1)
  | .spine x0 x1 x2 => Spine (s.term x0) (s.term x1) (s.terms x2)
  | .closeLam x0 x1 x2 => (CloseLam j.abs) (s.term x0) (s.terms x1) (s.term x2)
  | .closePi x0 x1 x2 => (ClosePi j.abs) (s.term x0) (s.terms x1) (s.term x2)

  -- Current admission lookups have zero offsets. Batch judgment imports are omitted.
  | .leq small 0 large 0 _ => Leq (s.decodeLevel small) (s.decodeLevel large)
  | .slotPrivate slot p => p = (if s.privateSlot slot then 1 else 0)
  | .range x => x.val < 2 ^ 16
  | _ => True

def Inputs.read {s : Store} (j : Inputs s) (fact : Fact) : Prop :=
  j.available fact ∧ j.meaning fact

end VLean.AdmissionRules
