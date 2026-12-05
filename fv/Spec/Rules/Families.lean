/-
Admission of a family block, with or without recursion or indices,
by the family rule, or a single unindexed type by the empty or
nonempty direct rules. The recursive direct arm admits C → C
constructors (direct-unary, rule/inductive.rs:499–501,536–544,570–573,705).
The constructor and minor lists are in declaration order.
The typing, conversion and reduction premises use the core rules in
Spec.Rules.Judgments, including the premises of the Rust rule change
(pull request #62). The family-only additions are marked below.

Term rules from rule.rs:909–978 (telescope), rule/family.rs:187–244
(field sorts), :362–363,374–384 (recursive and erasable block flags),
:385–393 (large elimination), :486–543 (former telescope
and block level), :617–624 (K), :745–803 (recursor shape), and :1033–1102
(minors and equations), and rule/inductive.rs:107–146 (the generic arm of
recursor_check, used by both paths), inspected at
e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845. The direct rules are in
Families/Direct.lean and Families/RecursiveDirect.lean. Recursive
fields on the family path use Families/Recursive.lean, and those of a
mutual block use MutualFields in Families/Mutual.lean
(rule/family.rs:838–899,1033–1257). Families/Mutual.lean handles
blocks with two or more members: they share parameters, motives and minors
(rule/family.rs:317–345,484–610,733–803). Nested blocks are outside this
relation. Every step publishes a public block.
Fixed slot observations are available throughout every step
(store.rs:316–350,451–556). The context can carry reserved observations
through a role assignment, including the Nat and successor observations
when the history assigns those roles. Only the type
facts are staged. New constructor and recursor data are unavailable
to the equation checks. Some circuit guards also require ranked
RecData before reducing through, or treating as stuck, an application
of the block's recursor (rule.rs:1253, rule/guard.rs:83–88,210,261). The term context
does not model this additional gate.
Each former's type is checked before any block type is staged
(rule/family.rs:21–42,485–488). The model makes every former type available
to all former openings and constructor checks (rule/family.rs:539–543,915).
The constructors' and recursors' staged type facts are strictly after the
formation cutoff and before publication (rule/family.rs:635–636,915–928
and rule/nested/publish.rs:250–258). The recursor type and equation checks
see all these types. The step then publishes equations. Public members
carry the publishing rule's rank in the circuit (rule/inductive.rs:296–305).
The staged contexts, withTypes over the formers and over every entry
(ΓF and ΓR in Families/Mutual.lean), hold every fact that Rust can read
at the rank of each checking row, and possibly more. In all family
arms these uses rely on the judgments being monotone under context
extension.

The empty path uses the literal former sort and the fixed motive and major
binders (rule/inductive.rs:11–46,62–66,149–193,195–227). It does not check the former's
type or any constructor judgments. It checks the recursor in the staged
context and publishes no equations.

The nonempty direct path fixes the former's type to a literal Sort l
and each constructor type to C, A → C or recursive C → C, using
its declared universe arguments. It reads no typing judgment for either
complete type, or for the field of the recursive C → C form. The one-field
(direct-field) check uses the unshifted domain before staging any block
types (rule/inductive.rs:229–261,504–511). The recursor type and equations
see the staged types. Each equation has its own prefix variables
(rule/inductive.rs:69–103).

The surrounding admission relation allocates fresh indices and names.
It supplies roles after resolving external references in the preceding
declarations. The caller supplies annotation arities from the same
history (vlean-hash/src/reserved.rs::binder_annotations). Fresh binders strip wrappers
at exact arity. Shared parameters reuse the first former's variables
(rule.rs:936–964). The opening relation counts those parameters and
its caller supplies them as the first variables in the result.

Added premises on the family path. The direct paths add none.

| Premise | Circuit change | Why an honest proof satisfies it |
| --- | --- | --- |
| The carried annotation is a type. | In rule.rs::Rule::telescope, when A differs from X, read Check(X, S) and read Red(S, Sort u) if S is not already that sort. Apply the same gate to fresh and shared binders. | The stripped wrapper argument is a type. Shared parameters carry the type from the former's binder. |
| An opened index domain is a type. | Carry a Boolean former mode and the family's actual parameter count explicitly through OpenTele in rule.rs::Rule::telescope, its circuit callers, refcheck and trace emission. Only the family former caller sets the mode and binds the count to its parameter list length. The first former opening has an empty shared-parameter array, so it cannot supply this count. In former mode, constrain the position comparison in both directions. At positions at or beyond the count, read Check(A, S) and, when needed, Red(S, Sort u), gating the sort lookup as well. | The kernel forms the entire former type, including every domain of its index telescope. |
| A generated equation is closed and uses only the recursor's universe parameters. | Retain the metadata from the existing RHS expression read at rule/family.rs:966 (family_expression_axioms), then apply declaration_expr (store.rs:123–127) with ind.u + large (= rec.u at rule/family.rs:479). Mirror the check at refcheck ranked/family.rs:606. | The kernel abstracts the RHS over the prefix and fields, with level parameters from the family and, for large elimination, the motive. |
| A recursive field is unused by every later walked domain and result index (general recursive and mutual certificates). | Carry earlier recursive positions through FamilyHyps at rule/family.rs:1127–1159. Test the domain entry of each later plain row; argument_domains (actual Pi domains A) and the chosen terminal of each later erased or recursive view; and result_indices. Do not test a view's raw domain or carried variable annotations. Mirror the checks in refcheck ranked/family/fields.rs and trace emission/family/hypotheses.rs. No closed telescope needs to be built. | Existing occurrence checks make walked forms block-free apart from recursive targets, whose indices are block-free. Occurs ignores a proj's structure index (InductiveStructural.lean:34), so this reasoning also uses the absence of the block's IndData and CtorData: projection typing out of the block is unavailable during admission. A well-typed walked term cannot consume a recursive value there. Dependencies the kernel accepts by reducing them away are absent from the walked form; the kernel has no separate U4 guard. |

Slot ranks, spans, seals, declaration commitments and axiom bookkeeping
are omitted. So are the requirements that an inductive's name is not
anonymous and that a macro-scoped inductive has a bare sort as its type
(store.rs:489–496). The direct rule's field axiom-freedom check
(rule/inductive.rs:238–243) belongs to the circuit link.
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
      -- rule/family.rs:638–644
      (recName : m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
      -- added: the generated equations are closed over the recursor universe formals.
      (bodies : ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
      FamilyStep roles annotations before b (published roles before b)

  | recursive (m : Member)
      -- added: the RecursiveSeparation conjunct of RecursiveConstructor.shape constrains later uses (U4).
      (family : RecursiveMember roles annotations (withColumns before b roles) b m)
      -- Indices identify distinct entries. The surrounding history allocates fresh indices.
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      -- Public names are unique in the slot table (store.rs::public_slot_names).
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      -- rule/family.rs:638–644
      (recName : m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
      -- added: the generated equations are closed over the recursor universe formals.
      (bodies : ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
      FamilyStep roles annotations before b (published roles before b)

  | mutual (layout : MutualLayout)
      -- added: MutualConstructor.separation constrains later uses of recursive fields (U4).
      (family : MutualFamily roles annotations (withColumns before b roles) b layout)
      -- Indices identify distinct entries. The surrounding history allocates fresh indices.
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      -- Public names are unique in the slot table (store.rs::public_slot_names).
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      -- rule/family.rs:638–644, once per member.
      (recNames : ∀ m ∈ b.members, m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
      -- added: each generated equation is closed over the recursor universe formals.
      (bodies : ∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
      FamilyStep roles annotations before b (published roles before b)

  | empty (m : Member)
      (family : EmptyMember roles (withColumns before b roles) b m)
      -- Indices identify distinct entries. Freshness comes from the history.
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      -- store.rs::public_slot_names
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      -- rule/inductive.rs:166–172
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
      -- rule/inductive.rs:166–172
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
      -- rule/inductive.rs:166–172
      (recName : m.recursor.name = m.former.name.str "rec")
      -- Declared types have the slot expression bounds (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type) :
      FamilyStep roles annotations before b (published roles before b)

end VLean.Core.Families
