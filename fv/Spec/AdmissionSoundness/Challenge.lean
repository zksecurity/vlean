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

axiom.rs singleton_air authenticates the axiom address. union_air checks both
inclusions through subset lookups or matching digests. expression_air propagates
the sets, and admission unions the type with the body or axiom singleton. A
whole-store model requires witnesses for every introduced axiom, even unused
ones. A dependency-local conclusion needs a closed slice including dependencies
of the typing trace. No extensional membership theorem for opaque digests is used.

The target stores a theorem as thmInfo and an opaque as axiomInfo, following
con-leche's opaqueC. Both have a checked body as their interpretation. The
fixed numeric names avoid every built-in string name. PointTrace.types and
.values identify the source predicates exactly with the available publications.
The source specializes the address observations to their unpinned values. The
unpinnedAddress hypothesis checks both the primitive list and the remaining
reserved addresses directly, independently of Store.Valid's reserved-name map.
CoreMessages ranges the provider rank and restricts declaration lookups. Slot
kind, privacy and stored type remain visible throughout the induction.

Next-stage install obligations (candidate premises below are proposals).

| con-leche condition | Admission evidence and remaining work |
| --- | --- |
| readBlock: MemberShape.declared, cvT, nIdx, ctors and ordered fresh names | adm_family reads get block i indEntry, get recEntries i recEntry. family_ctor uses ctorIndex and familyChain. direct_ctor_name and family_member_name require the sorted-name AIRs and balanced lookups. Decode slots injectively, including private members. Recover the ordered groups by induction on the two chains. |
| ConstantVal.levelParams and freshness at a block | adm_family checks shifted.len = slot.u, levelParams shifted large, recursor u = former u + large. direct steps match constructor u to ind.u. Give all members the same numeric formals, prepend the eliminator level when large. Establish arity for every translated occurrence. |
| checkBlockTele and checkBlockAgree: former is a type, parameter domains agree and result sorts agree | adm_family_type checks slot.ty before the staged interval, Red to a sort, occurs slot.ty block 0. adm_family opens tShifted with openTele, sharedParams, fullIndices, reduces terminal and compares resultLevel to l through lNorm. Not established: con-leche's syntactic stripPis after reduceMember. Compare the decoded opened telescope with the reduced former and parameter domains position by position. |
| BlockCtorsRun: parameter pins, constructor field types/counts and result at its parent | family_ctor opens the constructor, checks indApp on the result, reads familyFields and familyHyps. open_tele_snoc compares the domain A to X and binds the local x at X. direct_nullary, direct_unary and direct_field constrain the specialized raw spines. Relate getAppFn of piResult to ctorOf.parent and record the slot/field count in ctorInfo. |
| Field universe bounds and index sorts | Both family_fields_prop and family_fields_snoc Check the field domain. The former reads Zero l and the latter reads Leq fieldLevel 0 l 0. openTele and the former declaration’s Check cover the index telescope. Not established: BlockIdxSortsRun's level per opened index. Record Check and Red to its sort for every index at the pre-constructor environment if the telescope inversion does not recover them. |
| PositivityRun, uniform parameters and recursive field classification | family_hyps_plain checks absence; family_hyps_rec checks occurs, uniform, openTele, arrayOccurs argumentDomains block 0, indApp and the recursive target. family_hyps_erased handles erased occurrences. Not established: classification of every normalized field in con-leche's positivity walk. Compare the opened recursive domain and nonrecursive argument domains to its field descriptor. |
| IndCaps.eta and neverZero, recInfo.isK, large elimination | adm_family aggregates groupRecursive, erasable and nullary, publishes indData, recData, recK; adm_family_block checks the group seal. blockIsRec scans raw declared constructor domains. Compare its verdict to groupRecursive, formerZ to the installed sort, and the large-Prop cases to the checked field/visible-index evidence. |
| RecShape.rP, mI, rule binders and reduction equations | adm_family constructs motives, minor prefix, indices and major by closePi; recData supplies prefix and index counts. family_ctor builds the RHS, hashes recItem and emits interfaceRule. recursor_rule infers lhs and reduct and compares types. Equal inferred types alone do not prove the generated computation equation. Compare each actual RHS with classGenRule at its constructor, level instance and field count. |
| Projection tables and eta | indData, ctorData, ctorOf, openTele and structure rows identify parent, unique constructor, parameters and fields. Not established: blockTables.bodies and TableWF at every index. Construct the table by substituting earlier projections into each constructor field domain, prove its lookup agrees with the projection cursor, then transport its tower laws. |
| Nested class discovery, parameters and occurrence order | nested_site_{short,clear,replace}, nested_expand_{shadow,new,reuse}, nested_group_step, nested_scan_{original,aux,finish} thread block, templates, shadows and before/after cursors. Not established: bijection with checkBlockClasses and its class keys. Match each template's parent, levels, fixed arguments and indices to a distinct class and prove exhaustive visitation. |
| Private auxiliary constructors and strictly positive copied fields | nested_copy_{type,ctor}, nested_ctors_{step,seal} and nested_visit_step tie source constructors, recipes and copied types to the private family. nested_map_seal links privateRank and hidden. Install the private family at its own coordinates; prove its field classification translates to that of the corresponding outside class. |
| NestedRead and generated recursor typing | nested_recursor_type reads oldTy and privateRank, nestedRestored, closure and scopeClear; nested_recursor_rule reads the old rule and restored RHS. Not established: stripPis mI yields the outside major applied to lifted pins and the descending index variables. Check each pin's rP bound, formals and resolution and compare the major's argument list. |
| Nested public declarations and equations | nested_publish_{type,aux,ctor,rule} and adm_nested_block seal the maps, counts, restored interfaces and hashes. Not established: equality to classGenRecTy/classGenRule after renaming, or semantic equality of the private and restored carriers. A per-block checker certificate on the decoded public records plus a lookup/renaming proof could discharge these obligations. |

For quotients, quotient_admission requires Eq's IND kind, address, type digest
and lower-ranked ConstType. extendQuotLift and extendQuotInd need the installed
Quot and Quot.mk lookups. Applying them to raw slots requires binding each
decoded type to the basis template, beyond equality of the observed digests.
Nat/String support requires the complete literal packages and the binary
operations' equations (including the div/mod certificates), beyond a typed
slot at an address. This challenge excludes their reserved addresses.

Mirror by inspection of crates/vlean-circuit/src/{rule.rs,store.rs,axiom.rs},
rule/{inductive,family,quotient}.rs and rule/nested/*.rs at c192d6dd.
No CI check relates these observations to a Rust trace. Comparator checks the
Lean theorem against con-leche f619b393. Constructor, recursor and projection
agreement will be needed by the extended core.
PrefixSyntax follows from Check on the type and body, reversal of binder
instantiation, and the slot store’s free-variable bound. No additional
admission premise is required for point declarations.
The witness checks d : Type := Prop at rank 2 and axiom p : d at rank 4.
Its interpretation assigns the empty proposition to p.
-/
import Spec.AdmissionSoundness.Declarations

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

theorem pointSoundness (V : Type _) [ConLeche.SetTheory V] (s : Store) (j : Inputs s)
    (reserved : Digest → Option Digest) (buses : StoreBuses) (slots : List Cell)
    (valid : s.Valid j reserved buses) (trace : PointTrace s j slots)
    (unpinned : ∀ i ∈ slots, unpinnedAddress (s.slot i).address)
    (bridge : CoreMessages s j slots)
    (a : Digest → List Nat → V) (axiomsOk : RealizesAxioms V s slots a) :
    ∃ (env : ConLeche.Env) (names : Names),
      env = target s slots ∧ names = slotNames ∧
      (∃ m : ConLeche.Model.EnvModel V env, Interprets V s slots a m.M) ∧
      EnvironmentAgreement (source s slots) names env ∧ PrefixSyntax s slots ∧
      ∀ i u t r, j.available (.constType i u t r) → s.term t ≠ .pi (.sort .zero) (.bvar 0) := by
  sorry

theorem pointWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Store) (j : Inputs s) (reserved : Digest → Option Digest) (buses : StoreBuses)
      (slots : List Cell) (a : Digest → List Nat → V),
      s.Valid j reserved buses ∧ PointTrace s j slots ∧
      (∀ i ∈ slots, unpinnedAddress (s.slot i).address) ∧
      CoreMessages s j slots ∧ PrefixSyntax s slots ∧ RealizesAxioms V s slots a ∧
      ∃ d p, d ∈ slots ∧ p ∈ slots ∧ (s.slot d).kind = 1 ∧ (s.slot p).kind = 0 ∧
        (s.slot d).rank.val < (s.slot p).rank.val ∧ s.term (s.slot p).ty = .const d.val [] := by
  sorry

end VLean.AdmissionSoundness
