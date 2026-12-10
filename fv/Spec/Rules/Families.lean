/-
Admission of a family block, with or without recursion or indices,
by the family rule, or a single unindexed type by the empty or
nonempty direct rules. The recursive direct arm admits C → C
constructors (direct-unary, rule/inductive.rs:542–544,579–587,613–616,748).
The constructor and minor lists are in declaration order.
The typing, conversion and reduction premises use the core rules in
Spec.Rules.Judgments, including the premises of the Rust rule change
(pull request #62). The family-only additions are marked below.

Term rules from rule.rs:891–980 (telescope), rule/family.rs:187–244
(field sorts), :362–363,374–384 (recursive and erasable block flags),
:385–393 (large elimination), :486–544 (former telescope
and block level), :618–625 (K), :746–808 (recursor shape), and :1038–1110
(minors and equations), and rule/inductive.rs:150–189 (the generic arm of
recursor_check, used by both paths), inspected at
1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4. Line numbers refer to the current
sources, which differ there only by the removal of the nested pipeline. The
direct rules are in
Families/Direct.lean and Families/RecursiveDirect.lean. Recursive
fields on the family path use Families/Recursive.lean, and those of a
mutual block use MutualFields in Families/Mutual.lean
(rule/family.rs:837–901,1038–1300). Families/Mutual.lean handles
blocks with two or more members: they share parameters, motives and minors
(rule/family.rs:317–345,484–611,734–808). Nested blocks are outside this
relation. Every step publishes a public block.
Fixed slot observations are available throughout every step
(store.rs:316–350,451–556). The context can carry reserved observations
through a role assignment, including the Nat and successor observations
when the history assigns those roles. Only the type
facts are staged. New constructor and recursor data are unavailable
to the equation checks. Some circuit guards also require ranked
RecData before reducing through, or treating as stuck, an application
of the block's recursor (rule.rs:1255, rule/guard.rs:83–88,210,261). The term context
does not model this additional gate.
Each former's type is checked before any block type is staged
(rule/family.rs:21–42,485–488). The model makes every former type available
to all former openings and constructor checks (rule/family.rs:540–544,917).
The constructors' and recursors' staged type facts are strictly after the
formation cutoff and before publication (rule/family.rs:636–637,917–933
and rule/inductive.rs:95–103). The recursor type and equation checks
see all these types. The step then publishes equations. Public members
carry the publishing rule's rank in the circuit (rule/inductive.rs:339–348).
The staged contexts, withTypes over the formers and over every entry
(ΓF and ΓR in Families/Mutual.lean), hold every fact that Rust can read
at the rank of each checking row, and possibly more. In all family
arms these uses rely on the judgments being monotone under context
extension.

The empty path uses the literal former sort and the fixed motive and major
binders (rule/inductive.rs:11–46,105–109,192–236,238–270). It does not check the former's
type or any constructor judgments. It checks the recursor in the staged
context and publishes no equations.

The nonempty direct path fixes the former's type to a literal Sort l
and each constructor type to C, A → C or recursive C → C, using
its declared universe arguments. It reads no typing judgment for either
complete type, or for the field of the recursive C → C form. The one-field
(direct-field) check uses the unshifted domain before staging any block
types (rule/inductive.rs:272–304,547–554). The recursor type and equations
see the staged types. Each equation has its own prefix variables
(rule/inductive.rs:112–146).

The surrounding admission relation allocates fresh indices and names.
It supplies roles after resolving external references in the preceding
declarations. The caller supplies annotation arities from the same
history (vlean-hash/src/reserved.rs::binder_annotations). Fresh binders strip wrappers
at exact arity. Shared parameters reuse the first former's variables
(rule.rs:919–956). The opening relation counts those parameters and
its caller supplies them as the first variables in the result.

Added premises on the family path, marked `-- added:` below. The direct paths
add none. Pull request #66 added them to the Rust; the second column gives
where the circuit enforces each, in the current sources.

| Premise | Where the circuit enforces it | Why an honest proof satisfies it |
| --- | --- | --- |
| The carried annotation is a type. | rule.rs::Rule::telescope (rule.rs:920–922,972–980): when A differs from X, the row reads Check(X, S) and, unless S is already Sort u, Red(S, Sort u). Fresh and shared binders take the same gate. | The stripped wrapper argument is a type. Shared parameters carry the type from the former's binder. |
| An opened index domain is a type. | OpenTele carries one field, index_start: the family's parameter count plus one from the former caller (rule/family.rs:537) and 0 from the constructor and walked-Pi callers (rule/family.rs:885,1234), which disables the check. At positions at or beyond the parameter count, rule.rs:923–930 reads Check(A, S) and, unless S is already Sort u, Red(S, Sort u). Refcheck (ranked.rs) and trace emission carry the same field. | The kernel forms the entire former type, including every domain of its index telescope. |
| A recursive field is unused by every later walked domain and result index (general recursive and mutual certificates). | FamilyHyps carries the earlier recursive fields (rule/family.rs:1112–1201). Each later row tests, through LocalsArrayAbsent (rule/separation.rs), its plain domain, or for an erased or recursive view its argument_domains and its terminal; the minor tests result_indices (rule/family.rs:1070–1071). A view's raw domain and carried variable annotations are not tested. Refcheck (ranked/family.rs, ranked/family/fields.rs, structural/separation.rs) and trace emission (emission/family/hypotheses.rs, emission/family/separation.rs) mirror the checks. | Existing occurrence checks make walked forms block-free apart from recursive targets, whose indices are block-free. Occurs ignores a proj's structure index (InductiveStructural.lean:34), so this reasoning also uses the absence of the block's IndData and CtorData: projection typing out of the block is unavailable during admission. A well-typed walked term cannot consume a recursive value there. Dependencies the kernel accepts by reducing them away are absent from the walked form; the kernel has no separate U4 guard. |

Slot ranks, spans, seals, declaration commitments and axiom bookkeeping
are omitted. So are the requirements that an inductive's name is not
anonymous and that a macro-scoped inductive has a bare sort as its type
(store.rs:489–496). The direct rule's field axiom-freedom check
(rule/inductive.rs:281–286) belongs to the circuit link.
-/
import Spec.Rules.Families.RecursiveDirect
import Spec.Rules.Families.Recursive
import Spec.Rules.Families.Mutual

set_option autoImplicit false
namespace VLean.Core.Families

inductive FamilyStep (roles : Roles) (annotations : Nat → Option Nat) (before : Context) (b : Block) : Context → Prop
  | nonrecursive (m : Member)
      (family : IndexedMember roles annotations (withColumns before b roles) b m)
      -- Indices identify distinct entries. The surrounding history allocates fresh indices.
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      -- Public names are unique in the slot table (store.rs::public_slot_names).
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      -- rule/family.rs:639–645
      (recName : m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
      -- Already enforced by CloseLam and RecursorRuleCheck (rule/family.rs:922–933,1103–1109).
      -- LInstS reads the recursor's universe array (rule/inductive.rs:167–178).
      (bodies : ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
      FamilyStep roles annotations before b (published roles before b)

  | recursive (m : Member)
      -- added: the RecursiveSeparation conjunct of RecursiveConstructor.shape constrains later uses (U4).
      (family : RecursiveMember roles annotations (withColumns before b roles) b m)
      -- Indices identify distinct entries. The surrounding history allocates fresh indices.
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      -- Public names are unique in the slot table (store.rs::public_slot_names).
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      -- rule/family.rs:639–645
      (recName : m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
      -- Already enforced by CloseLam and RecursorRuleCheck (rule/family.rs:922–933,1103–1109).
      -- LInstS reads the recursor's universe array (rule/inductive.rs:167–178).
      (bodies : ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
      FamilyStep roles annotations before b (published roles before b)

  | mutual (layout : MutualLayout)
      -- added: MutualConstructor.separation constrains later uses of recursive fields (U4).
      (family : MutualFamily roles annotations (withColumns before b roles) b layout)
      -- Indices identify distinct entries. The surrounding history allocates fresh indices.
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      -- Public names are unique in the slot table (store.rs::public_slot_names).
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      -- rule/family.rs:639–645, once per member.
      (recNames : ∀ m ∈ b.members, m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
      -- Already enforced by CloseLam and RecursorRuleCheck (rule/family.rs:922–933,1103–1109).
      -- LInstS reads the recursor's universe array (rule/inductive.rs:167–178).
      (bodies : ∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
      FamilyStep roles annotations before b (published roles before b)

  | empty (m : Member)
      (family : EmptyMember roles (withColumns before b roles) b m)
      -- Indices identify distinct entries. Freshness comes from the history.
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      -- store.rs::public_slot_names
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      -- rule/inductive.rs:209–215
      (recName : m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type) :
      FamilyStep roles annotations before b (published roles before b)

  | direct (m : Member)
      (family : DirectMember roles annotations (withColumns before b roles) b m)
      -- Indices identify distinct entries. Freshness comes from the history.
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      -- store.rs::public_slot_names
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      -- rule/inductive.rs:209–215
      (recName : m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type) :
      FamilyStep roles annotations before b (published roles before b)

  | directRecursive (m : Member)
      (family : DirectRecursiveMember roles annotations (withColumns before b roles) b m)
      -- Indices identify distinct entries. Freshness comes from the history.
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      -- store.rs::public_slot_names
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      -- rule/inductive.rs:209–215
      (recName : m.recursor.name = m.former.name.str "rec")
      -- Declared types have the slot expression bounds (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type) :
      FamilyStep roles annotations before b (published roles before b)

end VLean.Core.Families
