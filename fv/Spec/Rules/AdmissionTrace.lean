/-
Store records, lookup messages and publications for admission and inductive families.
A row predicate says which messages one row reads and which facts it publishes.
It takes trace membership as a parameter. It does not check that the producers and
consumers of each message balance over the whole trace.

These files describe circuit rows using field elements, raw identifiers and ranks
kept as data. Term.lean and the recursive judgments in Recursive.lean and
RecursiveRecursor.lean describe decoded terms and derivations. The core reads
published ConstType and ConstValue facts through Environment and reads family
facts through RecursorRows.Declarations and Environment.recData. Spec/CoreSoundness assumes a model and
Recursive.Agreements. Spec/AdmissionExamples/Inputs.lean uses the transcribed
Circuit judgments with empty declaration tables. Soundness uses the checked
recursive rules for Check, Infer, Red and DefEq.

Reading the rows as circuit observations assumes validated store tables, faithful
decoding and matching lookups across the trace. The rows use the field types compiled from docs/rule-fields.json. The
display descriptions are outside the model. Batch imports and the four hash
claims are outside the admission rules. See the dedicated AIR inventory below.

Rust citations are relative to crates/vlean-circuit/src/. Shared checks come from
rule.rs build and rule.rs Rule::premise_when, air.rs Spec::provide and
air.rs Spec::provide_once, and the providers in store.rs, axiom.rs, judgment.rs and
boundary.rs installed by lib.rs KernelCircuit::with_groups.

Spec/AdmissionSoundness assumes the store invariants in AdmissionStore.lean
and decodes selected row publications through explicit message bridges.
Link to Rust: mirror by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c; no CI check of the correspondence.
-/
import Spec.Rules.DeclarationValues
import Spec.Rules.InductiveStructural
import Spec.Rules.LevelOrder

set_option autoImplicit false

namespace VLean.AdmissionRules

open VLean.Core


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
  declaration : Declaration
  ty : Cell
  value : Cell
  hasValue : Cell
  axioms : Cell
  rank : Cell

def SlotRow.kind (c : SlotRow) := c.declaration.kind
def SlotRow.u (c : SlotRow) := c.declaration.universes
def SlotRow.name (c : SlotRow) := c.declaration.name
def SlotRow.address (c : SlotRow) := c.declaration.address

structure AxiomSetRow where
  len : Cell
  openFlag : Cell
  members : List Value

-- Separate identifiers can decode to equal terms. The store keeps local slot
-- identifiers in terms, and resolves them to declarations for external values.
structure Store where
  stored : Table → Cell → Prop
  successor : OrderedTable → Cell → Cell → Cell → Prop
  term : Cell → Expr
  decodeLevel : Cell → Level
  terms : Cell → List Expr
  universes : Cell → List Level
  annotationCount : Nat → Nat → Nat
  earlierInner : Expr → Expr → Prop
  expr : Cell → ExprRow
  level : Cell → LevelRow
  exprArray : Cell → ExprArrayRow
  levelArray : Cell → LevelArrayRow
  slot : Cell → SlotRow
  axiomSet : Cell → AxiomSetRow

def Store.privateSlot (s : Store) (i : Cell) : Bool := (s.slot i).declaration.isPrivate

def Store.termValue (s : Store) (i : Cell) : Value :=
  Value.ofTerm (fun n => (s.slot (Fin.ofNat _ n)).address) (s.term i)

-- hash_air.rs block_index picks the first matching constant in the block.
-- A projection cannot name a local member as owner, and no FVAR row opens a
-- block-relative term. Both conditions are retained when decoding a block.
def Store.blockTermValue (s : Store) (block : Cell) (e : Cell) : Option Value :=
  let index := fun c => (s.terms block).findIdx? fun t => match t with
    | .const n _ => n == c | _ => false
  let rec visit : Expr → Option Value
    | .const c us => some (match index c with
      | some k => .self k us | none => .constant ((s.slot (Fin.ofNat _ c)).address) us)
    | .proj c i target => if (index c).isSome then none else
        return .proj ((s.slot (Fin.ofNat _ c)).address) i (← visit target)
    | .app a b => return .app (← visit a) (← visit b)
    | .lam a b => return .lam (← visit a) (← visit b)
    | .pi a b => return .pi (← visit a) (← visit b)
    | .letE t v b => return .letE (← visit t) (← visit v) (← visit b)
    | .fvar .. => none
    | t => some (.leaf t)
  visit (s.term e)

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
  root : Value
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
  root : Value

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
  root : Value

-- Contexts flatten recursively in field declaration order along the bus wires. Value fields carry the complete objects compared by the corresponding bus.
inductive Fact where
  | address (slot : Cell) (address : Value)
  | admissionSpan (staged owner first last : Cell)
  | admitted (slot rank : Cell)
  | annotation (expr stripped : Cell)
  | apps (head args result : Cell)
  | arrayOccurs (array block hit : Cell)
  | arrayReverse (array reversed : Cell)
  | axiomSingleton (setId : Cell) (address : Value)
  | axiomUnion (result first second third : Cell)
  | batchMode (mode : Cell)
  | blockAxioms (block expr setId : Cell)
  | blockDone (block first last sealKind : Cell)
  | blockSpecPrefix (u np count endIndex : Cell) (root : Value)
  | blockType (root : Value) (u params count index slot : Cell)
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
  | directBlock (ind recursor ctors levels recConst major prop rank first : Cell) (root : Value)
  | directPrefix
      (ind recursor ctors levels recConst major prop k ctorPrefix rulePrefix result : Cell)
      (recursive : Cell)
      (spec rules : Value)
  | directRuleCheck (recConst entry rhs count fields rank : Cell)
  | exportCore (slot : Cell) (core : Value)
  | exprPrivate (expr isPrivate : Cell)
  | familyChain (context : FamilyContext) (j memberAxioms recursive erasable nullary : Cell) (spec rules : Value)
  | familyContext (context : FamilyContext)
  | familyFields (block fields domains resultIndices level erasable rank : Cell)
  | familyGroup (context : FamilyGroupContext) (recursive : Cell)
  | familyGroupChain (context : FamilyGroupContext) (i offset accumulated recursive erasable : Cell) (spec : Value)
  | familyHyps
      (block recEntries params shifted pre motives minDepth fields domains hyps calls : Cell)
      (recursive rank : Cell)
  | familyName (block member : Cell) (name : ConLeche.Name)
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
  | interfaceFold (rank total position role i j : Cell) (value : Value)
  | interfaceRoot (rank : Cell) (value : Value)
  | interfaceRule (rank recursor index ctor fields rhs : Cell)
  | lInst (expr levels result : Cell)
  | lInstS (expr levels result : Cell)
  | lNorm (level normal : Cell)
  | lamTail (expr count tail : Cell)
  | leq (small smallOffset large largeOffset rank : Cell)
  | levelParams (array start : Cell)
  | localsAfter (locals minDepth : Cell)
  | nestedBlockSpec (context : NestedBlockContext) (i offset : Cell) (spec : Value) (axioms rank : Cell)
  | nestedCompiled (context : NestedBlockContext) (rank : Cell)
  | nestedCopy (parent source levels args params out rank : Cell)
  | nestedCtorCopies (parent levels args params raw ctors endIndex rank : Cell)
  | nestedCtorList (recipe raw ctors rank : Cell)
  | nestedCtorSpec (context : NestedBlockContext) (i offset nctors j : Cell) (spec : Value) (axioms rank : Cell)
  | nestedExpand (block shadows templates params levels expr out before after rank : Cell)
  | nestedInner (context : NestedSealContext) (i completedRules offset : Cell) (rules : Value)
  | nestedMaps (context : MapsContext) (rank : Cell)
  | nestedMiss (expr block rank : Cell)
  | nestedNameChild (parent child : ConLeche.Name)
  | nestedOuter (context : NestedSealContext) (i offset total : Cell) (spec : Value)
  | nestedRecRule (context : MapsContext) (i recursor j source fields rhs rank : Cell)
  | nestedRecType (context : MapsContext) (i recursor indices nctors rank : Cell)
  | nestedRestore (context : RestoreContext) (params source result rank : Cell)
  | nestedRestored (context : RestoreContext) (nparams source result rank : Cell)
  | nestedRoot (context : NestedBlockContext) (root : Value) (axioms rank : Cell)
  | nestedScan (context : NestedBlockContext) (i cursor offset shadowOffset rank : Cell)
  | nestedSelectedBlock (u np count i endIndex : Cell) (spec root : Value)
  | nestedSelectedSpec (parent : ConLeche.Name) (nctors j endIndex : Cell) (name : ConLeche.Name) (spec : Value)
  | nestedSite (expr block container levels args indices rank : Cell)
  | nestedStageSlot (owner slot first last : Cell)
  | nestedTemplatesChecked (templates hidden rank : Cell)
  | nestedTypeGroup
      (block shadows templates params args levels start u np count : Cell)
      (root : Value)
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
  | recItem (recursor index : Cell) (value : Value)
  | recK (slot params rank : Cell)
  | recursorRuleCheck (recConst pre indices major binders rhs rank : Cell)
  | red (src dst rank : Cell)
  | scopeClear (expr hidden : Cell)
  | slotPrivate (slot isPrivate : Cell)
  | spine (expr head args : Cell)
  | templateAbsent (templates nparams endIndex : Cell) (value : Value)
  | uniform (expr block params levels : Cell)
  | zero (level : Cell)

inductive Multiplicity where
  | free | fixed

structure Publication where
  enabled : Cell
  multiplicity : Multiplicity
  fact : Fact

-- air.rs Spec::provide and air.rs Spec::provide_once. This predicate describes
-- how much one publication can contribute to the count for a bus message.
-- A future trace model could sum those counts and compare them with lookups.
-- On a bus with only fixed providers, each enabled row contributes one. The
-- circuit's trace-size bound prevents that count from wrapping in the field.
-- Nothing uses allowsCount yet.
def Publication.allowsCount (p : Publication) (count : Cell) : Prop :=
  match p.multiplicity with
  | .free => (1 - p.enabled) * count = 0
  | .fixed => IsBit p.enabled ∧ count = p.enabled

-- Ranks identify providers and stage boundaries. A staged row can read the
-- seal that completes its block, so membership can refer to a later row.
-- Typing relations take decoded terms. A separate trace argument would have
-- to connect their derivations to the ranks on the raw messages. Substitution
-- defaults to the core relations, including their projection constructors.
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
  | .axiomSingleton id address => (s.axiomSet id).members = [address]
  | .axiomUnion out a b c => ∀ x, x ∈ (s.axiomSet out).members ↔
      x ∈ (s.axiomSet a).members ∨ x ∈ (s.axiomSet b).members ∨ x ∈ (s.axiomSet c).members
  | .address i d => s.stored .slot i ∧ d = (s.slot i).address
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

  -- rule/inductive.rs Rule::ctor_field and rule/family.rs Rule::family_fields("fields-snoc")
  -- both compare the levels themselves. Each puts zero in both Leq offset fields.
  | .leq small 0 large 0 _ => Leq (s.decodeLevel small) (s.decodeLevel large)
  | .slotPrivate slot p => p = (if s.privateSlot slot then 1 else 0)
  | .range x => x.val < 2 ^ 16
  | _ => True

-- The raw lookup preserves the identifiers and rank even when several rows
-- decode to the same terms. On a boolean gate, flag = 0 represents 1 - flag = 1.
-- Constructor binders ctorIndex, src and pre denote the Rust fields j, from and prefix.
def Inputs.read {s : Store} (j : Inputs s) (fact : Fact) : Prop :=
  j.available fact ∧ j.meaning fact

end VLean.AdmissionRules

/-
Dedicated AIR inventory

lib.rs KernelCircuit::with_groups and lib.rs KernelCircuit::airs install the row
specifications listed below. Each line names one AIR before grouping. For widely
shared buses the table groups consumers by family. A dash in the provider column denotes a lookup-only AIR.
The four catalog claims digest, ldigest, ladigest and bldigest each have a
dedicated hash AIR. They read ExprHash, LevelHash, LevelsHash and BlockHash,
respectively. rule.rs build also skips admission-span and inductive-interfaces,
which have dedicated AIRs.

Rust class | AIR | Buses provided | Consumers of those buses
--- | --- | --- | ---
boundary.rs | export-leaf | ExportTree | export-node, exports
boundary.rs | export-node | ExportTree | export-node, exports
boundary.rs | exports | BatchMode | adm-family-block, adm-nested-block, judgment-export family, judgment-import family, slot-store
boundary.rs | import-opening-0 | Address, ConstType, Imported, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-1 | Address, ConstType, ConstValue, Imported, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-2 | Address, ConstType, Imported, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-3 | Address, ConstType, Imported, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-4 | Address, ConstType, Imported, IndData, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-5 | Address, ConstType, CtorData, Imported, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-6 | Address, ConstType, Imported, RecData, RecK, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-7 | Address, ConstType, Imported, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-8 | Address, ConstType, Imported, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-9 | Address, ConstType, Imported, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | import-opening-10 | Address, ConstType, Imported, VerifiedImport | imports, slot-store, address and ranked declaration readers below
boundary.rs | imports | ImportCore | import-opening family
boundary.rs | powers-of-two | Power | export-node
boundary.rs | recursor-rule-chain | RecChain, RecItem | import-opening-6, nested-recursor-rule, recursor-rule-chain, red-iota, red-iota-eta, red-iota-k, red-iota-string, red-iota-succ
store.rs | expression-0 | Expr, ExprPrivate | expression field validation, structural, typing, reduction, admission and hash rows, privacy readers below
store.rs | expression-1 | Expr, ExprPrivate, LiteralCommit | expression field validation, structural, typing, reduction, admission and hash rows, privacy readers below, literal-hash
store.rs | expression-2 | Expr, ExprPrivate | expression field validation, structural, typing, reduction, admission and hash rows, privacy readers below
store.rs | expression-3 | Expr, ExprPrivate | expression field validation, structural, typing, reduction, admission and hash rows, privacy readers below
store.rs | expression-array-store | ExprArray | array field validation, structural, typing, reduction, admission and commitment rows
store.rs | level-array-store | LevelArray | level-array field validation, substitution, typing, reduction, admission and commitment rows
store.rs | level-store | Level | level field validation, level operations, expression, typing, admission and commitment rows
store.rs | public-slot-names | — | —
store.rs | slot-store | DeclarationExportOccurrence, DeclarationImportOccurrence, NatOp, PublicSlotName, Slot, SlotPrivate | Slot and SlotPrivate readers below, primitive operations, imports, export leaves and public-slot-names
names.rs | name-chunk | NameChunks, NamePrefix | name-chunk, name-component, slot-store
names.rs | name-component | NameChunks, NamePrefix | name-chunk, name-component, slot-store
names.rs | nested-name-chunk | NestedNameChild, NestedNameChunks | nested-copy-ctor, nested-name-chunk
names.rs | nested-name-component | NestedNameChild, NestedNameChunks | nested-copy-ctor, nested-name-chunk
names.rs | nested-selected-block | NestedSelectedBlock | nested-copy-ctor, nested-selected-block
names.rs | nested-selected-member | NestedSelectedSpec | nested-copy-ctor, nested-selected-member
rule.rs | abstraction-scope | AbstractionScope | abs-app, abs-hit, abs-keep, abs-lam, abs-let, abs-pi, abs-proj, abs-skip, abstraction-scope
rule.rs | admission-span | AdmissionSpan | adm family
axiom.rs | axiom-set-prefix | AxiomMember, AxiomPrefix | axiom-set-prefix, axiom-set-store, axiom-subset
axiom.rs | axiom-set-store | AxiomSet | AxiomSet field validation, stores, openings, axiom checks, declarations, seals and ctor-field
axiom.rs | axiom-singleton | AxiomSingleton | adm-axiom
axiom.rs | axiom-subset | AxiomSubset | axiom-subset, axiom-union
axiom.rs | axiom-union | AxiomUnion | adm family, block-digest family, expression family, family-ctor, nested-publish family, nested-spec family
hash_air.rs | bldigest | — | —
hash_air.rs | block-digest-0 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-2 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-3 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-4 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-5 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-6 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-7 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-8 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-9 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-10 | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-digest-self | BlockAxioms, BlockHash | adm-family, bldigest, block-digest family, family-ctor, nested-spec family
hash_air.rs | block-index-nil | BlockIndex | block-digest-3, block-digest-8, block-digest-self, block-index-snoc
hash_air.rs | block-index-snoc | BlockIndex | block-digest-3, block-digest-8, block-digest-self, block-index-snoc
hash_air.rs | block-spec-prefix | BlockSpecPrefix | block-spec-prefix, block-type
hash_air.rs | digest | — | —
hash_air.rs | digest-expression-0 | ExprHash | ExprHash readers below
hash_air.rs | digest-expression-2 | ExprHash | ExprHash readers below
hash_air.rs | digest-expression-3 | ExprHash | ExprHash readers below
hash_air.rs | digest-expression-4 | ExprHash | ExprHash readers below
hash_air.rs | digest-expression-5 | ExprHash | ExprHash readers below
hash_air.rs | digest-expression-6 | ExprHash | ExprHash readers below
hash_air.rs | digest-expression-7 | ExprHash | ExprHash readers below
hash_air.rs | digest-expression-8 | ExprHash | ExprHash readers below
hash_air.rs | digest-level-0 | LevelHash | digest-expression-2, digest-level-2, digest-level-3, digest-level-4, digest-level-list, judgment-export-5, judgment-import-5, ldigest
hash_air.rs | digest-level-1 | LevelHash | digest-expression-2, digest-level-2, digest-level-3, digest-level-4, digest-level-list, judgment-export-5, judgment-import-5, ldigest
hash_air.rs | digest-level-2 | LevelHash | digest-expression-2, digest-level-2, digest-level-3, digest-level-4, digest-level-list, judgment-export-5, judgment-import-5, ldigest
hash_air.rs | digest-level-3 | LevelHash | digest-expression-2, digest-level-2, digest-level-3, digest-level-4, digest-level-list, judgment-export-5, judgment-import-5, ldigest
hash_air.rs | digest-level-4 | LevelHash | digest-expression-2, digest-level-2, digest-level-3, digest-level-4, digest-level-list, judgment-export-5, judgment-import-5, ldigest
hash_air.rs | digest-level-list | LevelChain, LevelsHash | block-digest-self, digest-expression-3, digest-level-list, direct-field, direct-nullary, direct-unary, interface-expression-3, ladigest, open-expression-3
hash_air.rs | ladigest | — | —
hash_air.rs | ldigest | — | —
judgment.rs | judgment-export-1 | JudgmentExport | export-leaf
judgment.rs | judgment-export-2 | JudgmentExport | export-leaf
judgment.rs | judgment-export-3 | JudgmentExport | export-leaf
judgment.rs | judgment-export-4 | JudgmentExport | export-leaf
judgment.rs | judgment-export-5 | JudgmentExport | export-leaf
judgment.rs | judgment-import-1 | Check, JudgmentImport | imports and ranked Check readers
judgment.rs | judgment-import-2 | Infer, JudgmentImport | imports and ranked Infer readers
judgment.rs | judgment-import-3 | JudgmentImport, Red | imports and ranked Red readers
judgment.rs | judgment-import-4 | DefEq, JudgmentImport | imports and ranked DefEq readers
judgment.rs | judgment-import-5 | JudgmentImport, Leq | imports and ranked Leq readers
judgment.rs | open-expression-0 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-1 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-2 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-3 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-4 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-5 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-6 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-7 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-8 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-9 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
judgment.rs | open-expression-10 | OpenExprHash | judgment-export family, judgment-import family, open-expression family
interface.rs | inductive-interfaces | InterfaceFold, InterfaceRoot | adm-{direct,direct-prop,empty,family}, direct-{field,nullary,unary}, family-ctor, inductive-interfaces, interface-step, nested-publish-{aux,ctor,type}
interface.rs | interface-expression-0 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-expression-2 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-expression-3 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-expression-4 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-expression-5 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-expression-6 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-expression-7 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-expression-8 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-expression-9 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-expression-10 | InterfaceExpr | interface-expression-4, interface-expression-5, interface-expression-6, interface-expression-7, interface-expression-8, interface-member-0, interface-member-1, interface-member-2, interface-rec-rule
interface.rs | interface-member-0 | InterfaceItem | interface-step
interface.rs | interface-member-1 | InterfaceItem | interface-step
interface.rs | interface-member-2 | InterfaceItem, InterfaceRecFold | interface-member-2, interface-rec-rule, interface-step
interface.rs | interface-rec-rule | InterfaceRecFold | interface-member-2, interface-rec-rule
interface.rs | interface-step | InterfaceFold | inductive-interfaces, interface-step
literal.rs | literal-chunk | LiteralChunks, NatDigit, StringScalar | literal family, nat family, red-nat family, string-list-cons
literal.rs | literal-hash | ExprHash, LiteralValid, NatBounded, NatDigit, NatWords, StringScalar | adm family, block-digest family, check family, digest, digest-expression family, direct family, family-ctor, import-opening family, infer family, interface-expression family, literal-hash, nat family, nested-expand family, nested-publish family, nested-recursor-rule, open-expression family, red-delta-nat-right, red-iota family, red-nat family, string-list-cons, template-absent-step
rule/inductive.rs | direct-ctor-name | CtorName | direct-field, direct-nullary, direct-unary
rule/inductive.rs | direct-field | Address, Admitted, ConstType, CtorData, DirectPrefix, ExportCore, InterfaceCoordinate, InterfaceFields, InterfaceRule, NestedStageSlot, RecItem | direct seal and steps, interface commitments, staging, slot-store, exports, address and ranked declaration readers below
rule/inductive.rs | direct-nullary | Address, Admitted, ConstType, CtorData, DirectPrefix, ExportCore, InterfaceCoordinate, InterfaceFields, InterfaceRule, NestedStageSlot, RecItem | direct seal and steps, interface commitments, staging, slot-store, exports, address and ranked declaration readers below
rule/inductive.rs | direct-start | DirectPrefix | adm-direct, adm-direct-prop, direct-field, direct-nullary, direct-unary
rule/inductive.rs | direct-unary | Address, Admitted, ConstType, CtorData, DirectPrefix, ExportCore, InterfaceCoordinate, InterfaceFields, InterfaceRule, NestedStageSlot, RecItem | direct seal and steps, interface commitments, staging, slot-store, exports, address and ranked declaration readers below
rule/inductive.rs | family-member-name | FamilyName | adm-family, family-ctor, nested-publish-aux, nested-publish-ctor, nested-publish-type
vlean-spike RangeAir | range16 | Range | limb and field range checks
vlean-spike RangeAir | range12 | Range12 | high limbs of 28-bit range checks
kernel_poseidon2_air | poseidon2 | Compress | hash headers and payload folds

Slot readers are all rows built by rule.rs build with a Slot field (including admission,
quotient, projection, iota, guards and nested checks), plus block-index-{nil,snoc},
defeq-{eta,string}, direct-{start,nullary,unary,field}, expression-{2,3},
import-opening-{0..10}, interface-expression-{3,8}, interface-member-{0..2},
interface-rec-rule, open-expression-{3,8}, string-expand and string-list-{nil,cons}.
SlotPrivate readers are adm-{empty,direct,direct-prop,family}, ctor-parent,
direct-{nullary,unary,field}, expression-{2,3}, family-ctor, nested-copy-{type,ctor},
nested-publish-{type,aux,ctor}, nested-scan-original, nested-site-{clear,replace,short},
nested-visit-step, normal-partial-rec, red-iota and red-iota-{eta,k,string,succ},
and stuck-{rec,rec-one,rec-opaque}.
ExprPrivate is read by family-ctor, nested-copy-{type,ctor}, nested-visit-step,
nested-template-snoc, nested-publish-{ctor,rule}, slot-store, parent expression
rows and iota.

ExprHash readers include point, quotient, empty, direct and family admission,
the direct steps, family-ctor, template-absent-step, nested-expand-{new,reuse},
nested-recursor-rule, nested-publish-{type,aux,ctor,rule}, import openings,
digest, expression, block, interface and open-expression hashes and iota.
Expression hashing has no FVAR form. Imported declaration facts also reach
quotient checks, nested copying, constructor visits, container sites and scans,
constructor seals and nested recursor checks. Address serves quotient checks,
block-type, ctor-parent and nested recursor and publication checks. ConstType
also feeds constant inference, delta, projections, literals, Nat constructors
and reduction, delta-nat and string equality and expansion. RecData and RecK
serve iota and stuck guards. RecItem serves iota and nested-recursor-rule.
IndData and CtorData serve equality, structure eta, projections and guards.
Address also feeds expression, interface and block hashes, iota, guards and
Nat and String pins. Rank-zero imports can supply these same observations.
The sorted public-slot-names AIR reads PublicSlotName once per public slot.

AdmissionDirect states the six dedicated direct and family-name rows.
InductiveFamily states inductive-interfaces, Admission states admission-span,
and Substitution models the decoded abstraction-scope fold. AdmissionStore
states consequences of the stores. A completed trace supplies the remaining
dedicated providers and balances their lookups.
-/
