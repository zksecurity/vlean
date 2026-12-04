/-
A local, import-free batch of unpinned point declarations has a model relative
to a common interpretation of its axiom slots. This is a theorem about decoded
rows. Store.Valid and the restrictions below describe the trace interface.
Ranked message decoding, global bus balance and hash binding remain external.

We install each declaration in the model of its lower-ranked dependencies.
The point rows read full Check, optional
Red to a sort and optional DefEq for conversion. These suffice for ConstTy and
Defn at the prefix model. The alternative, con-leche's solution_envModel, asks
for two successful checker
runs. Establishing them would require completeness of con-leche's algorithm for
the circuit judgments, including its generated recursors for nested families.

rule.rs premise_when compares the provider rank to the consumer rank. Ranged
providers are essential because Lt28 tests a field difference. Point admission
binds the slot rank and admission-span orders disjoint intervals. Equal ranks may
share a span lookup. Sorting a finite set of slots by
rank permits ties. Every dependency decreases strictly. Only definitions
publish ConstValue. slot_air closes the type and body. public_slot_names orders
the public names in this batch. The model uses the numeric slot identifier as a
fresh name and the numeric universe position as a formal. For a multi-batch
extension the numeric IDs must first be globally allocated, with imported slots
mapped to the original declarations.

pointSoundness interprets every axiom in the batch. The correctness of exported
axiom sets is outside that theorem. pointLocalSoundness uses membership in the
digest of the selected slot. AxiomSets assumes a binding from digests to sets,
membership in open sets from axiom.rs prefix_air, singleton_air as actual
singletons and union_air as actual unions. Store.Valid alone supplies no
interpretation of opaque digests. The local model contains the slots whose
exported axiom sets are subsets of the selected digest. Axiom rows include
their own address through their singleton and union.
LocalCoreMessages assumes that each slot has an admission row whose enabled core reads can be
rederived using the lower-ranked slots whose sets fit the consuming slot’s set.
The circuit has no locality check. Locality is expected to follow for
import-free, unpinned point batches by induction over the core judgments.

store.rs:166–314 gives bvars, sorts and literals the empty set, fvars
their annotation’s set, constants their slot’s set and projections the target’s
set alone. App, lam and pi union both children; let unions three. axiom.rs:108–136
checks unions in both directions. slot_air supplies the slot record; rule.rs:1470,
1493–1513 binds the point slot’s set to the type and body, or to the type and
a singleton containing the axiom’s own address. No judgment read compares its
terms’ sets with the consuming slot. The point locality proof must track the
ConstType and ConstValue reads through intermediate terms. For inductive
judgments the reads also include RecData, RecK, RecItem, IndData, CtorData
and Address. CoreSoundness.noUniversalRecursiveProof excludes a closed proof of
∀ p : Prop, p once environment agreement and a model have been established.

The target stores a theorem as thmInfo and an opaque as axiomInfo, following
con-leche's opaqueC. Both have a checked body as their interpretation. The
fixed numeric names avoid every built-in string name. PointTrace.types and
.values identify the source predicates exactly with the available publications.
The source specializes the address observations to their unpinned values. The
unpinnedAddress hypothesis checks both the primitive list and the remaining
reserved addresses directly, independently of Store.Valid's reserved-name map.
CoreMessages ranges the provider rank and restricts declaration lookups. Slot
kind, privacy and stored type remain visible throughout the induction.
The bridge uses the strengthened judgments and presupposes a circuit that checks
the premises marked `-- added:` in fv/Spec/CoreSoundness/Recursive.lean for the base rules.
The other checked rows under fv/Spec/CoreSoundness/ also apply once their
family, quotient or literal observations are available.
Point and dependency-local prefixes use empty declaration tables. Their eight
family and quotient agreements follow from the empty tables and absent address
and recursor observations. Both statements supply all nine agreements.
NoJudgmentImports excludes the rank-zero facts provided by judgment.rs opening.

Direct block installation in con-leche f619b393. Model.indTier.install (Model/Fold,
Model/IndTier) takes a prefix EnvModel m, OffBase env m.M, LfpCover m [] and
NatFacts env. It requires readBlock nPd block = .ok p₀, exclusion of
reservedBasisNames for every record, Semantics.BlockRun env block p₀ env₂, and
EnvWF env₂. It gives a model of env₂ agreeing on the prefix, LfpCover and
NatFacts. Normalizing the result restores OffBase. blockRun_envWF supplies the
EnvWF argument from m.wf and the same BlockRun.

The semantic entry points used below accept facts about evaluated terms.
In particular, teleIn_teleOfDom accepts universe membership at every fitting
field prefix. fieldComparisonFuel in Proof exhibits a Leq derivation
whose translated levels exhaust the Level.leq call used by checkStructFieldSortsI. The
semantic field proof has no bound on level size or comparison fuel.

BlockRun first requires reduceMembers on the declared formers, MemberAt for
every reduced member, and preservation of the list of declared formers. Its
DeclBlockRun then consumes the conditions below. Proof module names in the
table refer to intermediate lemmas. The model statements below cover point
declarations. The rows for candidate changes describe open proof obligations.

| con-leche condition | Admission evidence, proved components and remaining work |
| --- | --- |
| Prefix model and ranks | Proved for a point prefix by modelOnCovered and pointNatFacts under the whole-batch axiom interpretation. The block spans must be installed as units. adm_family_type publishes a former at first; publish_inductive_member publishes at last. nested_stage also publishes ConstType at any certified intermediate rank strictly between the member’s staging threshold and last. For a direct slot the threshold is first; for a family constructor or recursor it is ready. This staging AIR serves direct blocks too. Open: separate the formation environment, the environment with formers, and the provisional constructor and recursor lookups in the rule checks. |
| readBlock, MemberShape.declared, cvT, nIdx, ctors | adm_family reads Get(block,i,indEntry) and Get(recEntries,i,recEntry). family_ctor reads the constructor index, shifted telescope and familyChain. assembleSingleFamily builds the one-member records from the sealed rows and proves readBlock returns their former, ordered constructors and a recursor named former.name.str "rec". The translated recursor type and rule bodies use the chosen recursor formals. publishedFormerArity recovers the arity when the raw type ends in a sort; publishedRecursorMajor identifies the major’s target, which readBlock uses on a reduction-headed former. FormerOpenRows supplies the raw=0 OpenTele providers. sealedPositions recovers each member and constructor position, its minor offset and the final minor count from both sealed chains. Open: identify the normalized former telescope and read a mutual block where ctorMember? inspects the raw result of stripPis. |
| Distinct names and universe formals | directNameKeys proves uniqueness of (ind,name digest) and (block,name digest) from the two sorted AIRs with DirectInputs.Valid. con-leche requires global constructor-name and former-name Nodup and excludes Bool.true/Bool.false as former names. Numeric ordinary names avoid the latter; a recursor needs former.name.str "rec" to satisfy blockRecNameSetOk. Both Rust paths hash NAME_STR with [3,114,101,99] and the former name. adm_family and family_ctor pin arity and shifted levels. Open: establish the record-to-slot bijection and identify the large bit that selects the leading eliminator formal with the modeled elimination grade. |
| reduceMembers, checkBlockInds and checkBlockAgree | adm_family_type checks slot.ty before the staged interval, Red to a sort and absence of the block. adm_family opens tShifted with OpenTele(raw=0) using sharedParams and fullIndices, reduces the terminal and compares resultLevel to l through LNorm. stageFamilyFormer uses the actual adm_family_type reads to install the first former at BlockData.formerLeaf over a point prefix, with an indInfo at blockCapsAt, OffBase and LfpCover exempting the pending member. The recursion bit is a parameter. Check and Red providers below first must decode over the point prefix. formerAgreement covers its staged type providers at every consumer cutoff. This needs the declared Pi telescope, level parameters and result-sort agreement of the chosen block shape. Open: derive that shape for a reduction-headed former and establish shared parameter domains for subsequent members. |
| BlockCtorsRun at the all-formers environment | familyCtorParent derives CtorWF from the stored parent. familyCtorBodies recovers the raw binder count from family_ctor, OpenTele and decoded Inst/LInst. For one parameter-free, index-free former, plainCrest computes the abstracted crest from a bare constructor result at the formal levels and member-free domains. nonrecursiveFitAcc derives accessibility when all members are index-free, result index lists are empty and domains are scoped below the first hole. nonrecursiveCtorLeaf proves membership in the semantic Pi type under the field bounds. constructorTypeAtFormer identifies that Pi type with the published type. stageFamilyConstructors installs the constructor leaves using their ranked formation checks, fresh ordered slots and this telescope shape. recordPlainFamily builds LfpOk and LfpOwn and removes the last LfpCover exemption. publishedCtorOpening identifies the shifted stored type’s ordered domains and applied-family terminal from the raw OpenTele chain. parameterizedPlainCrest computes the abstracted telescope, including result indices, given its canonical parameter opening and member-free field domains. orderedPrefix derives the order of the parameter, motive and minor binders; consecutiveBinders reindexes them injectively. Open: derive the raw result shape from the sealed rows, tie the caps to the published flags, and handle parameter pins and reduction-headed telescopes. |
| BlockIdxSortsRun and field bounds | familyFieldChecks extracts the ranked Check and optional Red for each field. fieldDenotation uses Zero or levelComparison to place its type in the result universe whenever that universe is nonzero. parameterFieldTelescope proves TeleIn for the opened field telescope at each fitting parameter valuation and well-typed variable assignment. directFieldSmall derives the closed ctor_field case from Pos and Leq. Open: identify that telescope with BlockData.fields for every X in InTupleSpace at nonzero result level. closedCarrierFields covers a crest whose raw domains coincide with closed, prefix-resolving field domains. The identification for parameter-dependent domains and the sorts of opened indices remain open. Candidate lookup on each former OpenTele step: Check(indexDomain,S) and, when needed, Red(S,sort indexLevel), with the same prior rank boundary. |
| blockNestCtx, checkBlockClasses, PositivityRun, nestSeeds | plainFieldOccurrences excludes member constants (nestOcc with an empty hole range) in every domain of a constructor whose hypothesis chain has no recursive field. recursiveTarget identifies the member, levels, parameter prefix and result-index arguments free of member constants in that same test. family_hyps_rec checks Occurs, Uniform, OpenTele, ArrayOccurs(argumentDomains,block,0), IndApp and the recursive target. family_hyps_erased requires the raw domain to mention the block and the reduced terminal to be clear. It sets the recursive flag and adds no induction hypothesis. Open: relate that test to the walk’s nonempty hole range on the abstracted, normalized crest, match every field to its descriptor, identify the major’s class and prove the root has no outside successor in a direct block. |
| blockIsRec, IndCaps.eta and neverZero, recInfo.isK | adm_family and adm_family_block aggregate groupRecursive, erasable and nullary, then publish IndData, RecData and RecK. largePropShape proves that a large eliminator at a Prop-valued instance has one member and zero minors or one minor with an erasable group. erasableFieldValues proves that each field of an erasable constructor occurs among the result indices or has only the proof point at every fitting frame. Open: carry the group flag through the member and constructor chains, identify the values of index arguments, and match the raw recursion scan and the stored K flag. con-leche’s mentionsAnyConst also inspects projection owners and free-variable annotations. projectionOwnerOccurrence exhibits the difference on syntax. Even the index-free case needs the raw recursion flag and the generated recursor to match the published data. |
| checkBlockRec, streamKCheck, streamRecsCheck | familyRecursorType extracts the published type from adm_family as the closed application of its selected motive to the indices and major. It identifies the major’s family application and the earlier Check of the recursor type at a sort. family_ctor uses Apps and CloseLam to construct the RHS; InterfaceRule and RecItem identify it. familyRuleBinds identifies the leading binders. familyRuleExpression recovers the open minor application, its fields and recursive calls. plainHyps yields an empty call list in the nonrecursive case, and closeAt_generated identifies closure at consecutive indices. generatedPlainRule computes classGenRule at an ordinary constructor from the selected minor and the declared and normalized field openings. plainRuleAgreement and equalClosedRule identify the closed RHS when the generator and circuit use matching binder domains, minor and fields. recursor_rule compares the inferred types of lhs and reduct. sealedMinorEquations locates each minor in the sealed prefix of a nonrecursive group. publishedRuleLookup identifies the selected rule’s RHS and field count under injective names and distinct constructor slots; distinctCtorSlots derives the latter under collision freedom of their opened ADDR_MEMBER hashes. MinorEquation.applyMinor evaluates the stored right-hand side at a fitting spine, including at a Prop motive. Open: recover the minor and call layout in recursive groups, derive frame fit for the recursor and constructor, identify the published type with classGenRecTy, and establish motive, major and branch typing in the provisional environment. The semantic genRecStage requires GenRows.types and the typed, well-denoted RecRuleFit and RecRuleExtra data of GenRows.rules. Candidate local checks on adm_family and family_ctor compare the stored type/RHS ID to a generated expression ID keyed by the block, member, constructor and universe instance. |
| blockTables, checkBlockTables and the final environment | familyCtorBodies computes structProjBodies from the constructor binders. projectionTableWF proves all four TableWF scoping properties for a closed, resolving constructor type and stored parent. For one parameter-free, index-free member with one constructor in a positive universe, non-reserved names and unchanged declared former, installPlainTable identifies blockTables, extends the model with the table and proves each findProj? lookup. It uses the installed former and constructor leaves, the recorded fixed point, member-free prefix-resolving domains and the computed projection bodies to obtain the projection and eta laws. installStructureTable handles arbitrary parameters, dependent data fields and proof-grade lookup from the constructor telescope and fixed-point instance. publishedStructureTable identifies blockTables and every entry body from the constructor row given one index-free member whose only constructor has the translated slot type. This calculation is independent of the result sort. enumerationTables computes the empty table list and false eta flag for two or more constructors. Open: instantiate this table calculation with the assembled records and their formal names, obtain the fixed-point instance and semantic telescope from the same trace, and install its recursor. |
| Nested class discovery, parameters and occurrence order | nested_site_{short,clear,replace}, nested_expand_{shadow,new,reuse} and the structural expansion forms, nested_miss_* and nested_template_snoc, nested_visit_step, nested_group_step, nested_scan_{original,aux,finish} thread block, templates, shadows and before/after cursors. Not established: bijection with checkBlockClasses and its class keys. Match each template's parent, levels, fixed arguments and indices to a distinct class and prove exhaustive visitation. |
| Private auxiliary constructors and strictly positive copied fields | nested_copy_{type,ctor}, nested_ctors_{step,seal} and nested_visit_step tie source constructors, recipes and copied types to the private family. nested_map_seal links privateRank and hidden. Install the private family at its own coordinates; prove its field classification translates to that of the corresponding outside class. |
| NestedRead and generated recursor typing | nested_recursor_type reads oldTy and privateRank, nestedRestored, closure and scopeClear; nested_recursor_rule reads the old rule and restored RHS. Not established: stripPis mI yields the outside major applied to lifted pins and the descending index variables. Check each pin's rP bound, formals and resolution and compare the major's argument list. |
| Nested public declarations and equations | nested_publish_{type,aux,ctor,rule} and adm_nested_block seal the maps, counts, restored interfaces and hashes. Not established: equality to classGenRecTy/classGenRule after renaming, or semantic equality of the private and restored carriers. A local generation and renaming proof must tie each published RHS to the same restored recursor and constructor. |

| Axiom locality when extending the current scope | Existing rows and proposed checks |
| --- | --- |
| Local family and quotient publication | inductive.rs:224–243,306–308,685 uses empty member and field-domain sets on the specialized direct path. family.rs:369–373,450,466–470,599–603,669,966,998–1000 folds former and constructor type sets into the block set and checks inclusion of published types and recursor RHSs. quotient.rs:34–38 checks that the quotient type and slot sets are empty. The direct-family work uses whole-batch axiom realizers. |
| Imported type and body | boundary.rs:57–65,175,185–202 copies the imported slot digest and authenticates the expressions. Open when imports are admitted: on each opening require AxiomUnion(slot.ax,slot.ax,ty.ax,0) and the analogous lookup for an imported value. |
| Imported iota equation | boundary.rs:185–245 and rule.rs:1254–1262 bind the recursor item by hash. Open for imported recursors: at RHS selection require AxiomUnion(rec.ax,rec.ax,rhs.ax,0). |
| Implicit literal and constructor reads | rule.rs:1084–1091, natural.rs:125–133,258–269 and string.rs:9–30 locate pinned slots by address. When literal pins enter the local theorem, require the slot’s set digest to be empty at each implicit read. A blanket restriction on reserved names would exclude arithmetic declarations such as Nat.land, Nat.lor and Nat.xor that depend on propext. |

For the fixed Eq records, installEqPins constructs the model, its fixed point
and the three stored declarations from freshness. Matching an admitted Eq
block to those records remains open. quotientReads extracts the IND kind,
address, type digest and earlier ConstType for Eq, and the quotient member’s
arity, address, type digest and empty axiom sets from quotient_admission.
quotientSoundness extends a supplied modeled prefix by all four quotient
records in any listed order of nondecreasing slot rank. CheckedPackage assumes
fresh basis names in that prefix and a specified slot at Eq’s pinned address mapped to Eq.
Presence of Eq alone gives no agreement between the type of its circuit slot
and the declaration found in the prefix. Outside the witness, s.eqType is
not tied to quotient.rs::package().eq_ty.
The fixed templates mirror crates/vlean-hash/src/quotient.rs::build by inspection.
quotientTemplates compares those expressions with con-leche's four declaration
types. rustType gives the four eight-word type digests reproduced by running
package() at c192d6dd; these are the values a Rust fixture check would compare.
ExprHashInterpretation interprets an ExprHash opening as addressed syntax.
hash_air.rs::expression_hash hashes a constant’s address and universe list;
a projection includes its owner’s address, field number and target. The
encoding preserves fvar annotations, but this AIR has no FVAR opening.
CheckedPackage.addresses separately binds Address observations to slot.address.
AddressHashInterpretation assumes faithful declaration openings and collision
freedom on those openings and the five address fixtures. Local point and
family rows compute their addresses (rule.rs:1483,1561 and
rule/inductive.rs:303–336). Local quotient rows pin the kind and address
(rule/quotient.rs:22,39–40). On import, boundary.rs:66–79 recomputes axiom,
definition and theorem addresses; lines 87–98 pin the quotient address,
name, arity and type. Imported opaque, inductive, constructor and recursor
addresses come from the authenticated import core (lines 60–63,175–178). Their
openings rely on the producer's proof. In particular, an imported Eq's
name relies on that proof. Store.Valid.slots excludes a private rank-zero
slot, and rule/quotient.rs:9 checks the inductive kind at the use site.

The inner Eq name, type, constructor pair and interface digest in eqOpening
are fixtures read by inspection from the importer on tests/lean/QuotBase.ndjson.
A CI check would compare name_digest(["Eq"]) with rustEqName and
member_address(bind_block(block_address(1,2,[ind_spec(eqSpec)]),iface),0,0,0)
with the pinned Eq address, and recompute the four ADDR_QUOT branches of
ADDR_QUOT_PKG(Eq). The theorem takes both hash functions as parameters
and assumes their readings and collision freedom on finite comparisons.
Drift from Rust can make these assumptions fail on real traces. PackageChecks decodes the
Check on a member's type in the store's strictly earlier slots. The typed
references determine which predecessor records must already be installed.
Every quotient kind is public under Store.Valid.slots. The raw declaration
provider fixes its name; Store.Valid.publicNamesUnique then identifies the slot.
In the provider conclusion the arity, expression and rank come from producers.
The declaration admissions and provider provenance restrict this result to
locally admitted quotient slots. A mixed-store source with quotient addresses
must also supply QuotientLiftAgreement and QuotientIndAgreement.
PointTrace admits only point slots. pointSoundness has no base parameter,
assigns numeric names, and excludes Eq and Quot addresses. The two results
cover disjoint stores. A mixed-store induction must construct their combined
source and shared names and supply the Eq slot's type agreement.
The two recursors store the canonical rules at Quot.mk. Quot.lift's type in
crates/vlean-hash/src/quotient.rs contains Eq and Quot. Its equation needs
Quot.mk. RankedRow adds a kind-8 slot mk, Address(mk,s.quot1Address)
and ConstType(mk,1,slot(mk).ty,q) at q below the lift's rank to adm_quot_lift.
The store field is pinned to the address from Rust package.members[1].hashes.address.
quotientWitness exhibits all four admission rows and this extra read together
over the canonical Eq model. This witness states satisfiability of the
row observations. The concrete instance in Proof also checks the four
templates with con-leche in their respective prefixes.
Literal availability is checked where a literal is consumed. The strengthened
Nat and String rows read their required constructors and string heads. A typed
former can therefore precede those declarations in a prefix model. This challenge
excludes their reserved addresses.

Mirror by inspection of crates/vlean-circuit/src/{rule.rs,store.rs,axiom.rs},
rule/{inductive,family,quotient}.rs, rule/nested/*.rs and crates/vlean-hash/src/quotient.rs at c192d6dd.
The Eq address opening also uses crates/vlean-hash/src/{lib,inductive}.rs and
crates/vlean-import/src/lib.rs at that revision. No CI check relates these observations to a Rust trace. Comparator checks the
Lean theorem against con-leche f619b393. The mixed-family model must establish
constructor, recursor and projection agreement over its published tables.
PrefixSyntax follows from Check on the type and body, reversal of binder
instantiation, and the slot store’s free-variable bound. No additional
admission premise is required for point declarations.
The joint witness includes a universe-polymorphic definition, two axiom slots,
a definition alias and a same-rank theorem and opaque. Both conversions unfold
the alias. Checking their declared type unfolds the earlier universe definition.
-/
import Spec.AdmissionSoundness.Dependencies
import Spec.AdmissionSoundness.Quotient

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

theorem pointSoundness (V : Type _) [ConLeche.SetTheory V] (s : Store) (j : Inputs s)
    (reserved : Digest → Option Digest) (buses : StoreBuses) (slots : List Cell)
    (valid : s.Valid j reserved buses) (trace : PointTrace s j slots)
    (unpinned : ∀ i ∈ slots, unpinnedAddress (s.slot i).address)
    (noImports : NoJudgmentImports s j) (bridge : CoreMessages s j slots)
    (a : Digest → List Nat → V) (axiomsOk : RealizesAxioms V s slots a) :
    ∃ (env : ConLeche.Env) (names : Names),
      env = target s slots ∧ names = slotNames ∧
      (∃ m : ConLeche.Model.EnvModel V env, Interprets V s slots a m.M ∧
        PublishedTypesInhabited V s j m.M) ∧
      Recursive.Agreements (source s slots) Core.RecursorRows.emptyDeclarations names env ∧ PrefixSyntax s slots := by
  sorry

theorem pointLocalSoundness (V : Type _) [ConLeche.SetTheory V] (s : Store) (j : Inputs s)
    (reserved : Digest → Option Digest) (buses : StoreBuses) (slots : List Cell)
    (valid : s.Valid j reserved buses) (trace : PointTrace s j slots)
    (unpinned : ∀ i ∈ slots, unpinnedAddress (s.slot i).address)
    (noImports : NoJudgmentImports s j) (member : Digest → Digest → Prop)
    (sets : AxiomSets s j buses member) (locality : LocalCoreMessages s j slots member)
    (root : Cell) (admitted : root ∈ slots) (a : Digest → List Nat → V)
    (axiomsOk : LocalRealizers V s (dependencySlice s member slots root) member root a) :
    let ks := dependencySlice s member slots root
    root ∈ ks ∧ Recursive.Agreements (source s ks) Core.RecursorRows.emptyDeclarations slotNames (target s ks) ∧
    ∃ m : ConLeche.Model.EnvModel V (target s ks), Interprets V s ks a m.M ∧
      ∀ vals : List Nat, vals.length = (s.slot root).u.val →
        ConLeche.SetTheory.Mem (m.M (slotNames.constant root.val) vals)
          (ConLeche.Sem.eval m.M (ConLeche.Level.assign (formals s root) vals)
            ConLeche.σ₀ ConLeche.ρ₀ (template s root (s.slot root).ty)) := by
  sorry

theorem pointWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Store) (j : Inputs s) (reserved : Digest → Option Digest) (buses : StoreBuses)
      (slots : List Cell) (a : Digest → List Nat → V) (member : Digest → Digest → Prop),
      s.Valid j reserved buses ∧ PointTrace s j slots ∧
      (∀ i ∈ slots, unpinnedAddress (s.slot i).address) ∧ NoJudgmentImports s j ∧
      CoreMessages s j slots ∧ PrefixSyntax s slots ∧ RealizesAxioms V s slots a ∧
      AxiomSets s j buses member ∧ LocalCoreMessages s j slots member ∧
      (∀ root ∈ slots, LocalRealizers V s (dependencySlice s member slots root) member root a) ∧
      (∃ root ∈ slots, ∃ outside ∈ slots, (s.slot outside).kind = 0 ∧
        ¬member (slotSet s root) (s.slot outside).address ∧ (∃ x, member (slotSet s root) x) ∧
        ∃ other : Digest → List Nat → V,
          LocalRealizers V s (dependencySlice s member slots root) member root other ∧
          ¬RealizesAxioms V s slots other) ∧ ConversionExample s j slots := by
  sorry

open QuotientPackage in
theorem quotientTemplates (names : Names) (eq quot mk : Nat)
    (e : names.constant eq = ConLeche.eqName) (q : names.constant quot = ConLeche.quotName)
    (m : names.constant mk = ConLeche.quotMkName) (k : Part) :
    term (declarationNames names (pin k).toConstantVal.levelParams) id (QuotientPackage.template eq quot mk k) =
      (pin k).toConstantVal.type := by
  sorry

open QuotientPackage in
theorem quotientSoundness (V : Type _) [ConLeche.SetTheory V] (base : ConLeche.Env)
    (m : ConLeche.Model.EnvModel V base) (s : Store) (j : Inputs s) (eq : Cell) (slot : Part → Cell)
    (names : Names) (order : List Part) (hash : Expr → Digest) (addrHash : AddressPreimage → Digest)
    (reserved : Digest → Option Digest) (buses : StoreBuses)
    (trace : CheckedPackage s j eq slot names base order hash addrHash reserved buses) :
    ∃ m' : ConLeche.Model.EnvModel V (prefixEnv base order),
      ConLeche.Sem.AgreeOn base m.M m'.M ∧ m'.lfpBlocks = m.lfpBlocks ∧
      ∀ k, (prefixEnv base order).find? (names.constant (slot k).val) = some (pin k) ∧
        (s.slot (slot k)).u.val = (pin k).toConstantVal.levelParams.length ∧
        decoded s names (slot k) k = (pin k).toConstantVal.type ∧
        ∀ c u t r, (observed s j).constType c u t r → (s.slot (Fin.ofNat _ c)).kind = kind k →
          c = (slot k).val ∧ u = (s.slot (slot k)).u.val ∧ t = s.term (s.slot (slot k)).ty ∧
          r = (s.slot (slot k)).rank.val := by
  sorry

open QuotientPackage in
theorem quotientWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Store) (j : Inputs s) (eq : Cell) (slot : Part → Cell) (names : Names)
      (base : ConLeche.Env) (hash : Expr → Digest) (addrHash : AddressPreimage → Digest)
      (reserved : Digest → Option Digest) (buses : StoreBuses),
      Nonempty (ConLeche.Model.EnvModel V base) ∧ base.find? ConLeche.eqName = some ConLeche.eqI ∧
      CheckedPackage s j eq slot names base [.former,.ctor,.lift,.ind] hash addrHash reserved buses := by
  sorry

end VLean.AdmissionSoundness
