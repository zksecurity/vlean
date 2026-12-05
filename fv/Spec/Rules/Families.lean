/-
Admission of a single direct, nonrecursive family, with or without indices, by the
family rule. The constructor and minor lists are in declaration order.
The typing, conversion and reduction premises use the strengthened core
judgments in Spec.CoreSoundness.RecursiveRecursor.

Term rules from rule.rs:902–971 (telescope), rule/family.rs:187–244
(field sorts), :317–397 (large elimination), :486–543 (former telescope
and block level), :617–624 (K), :745–803 (recursor shape), and :1033–1102
(minors and equations), and rule/inductive.rs:110–146 (the family arm of
recursor_check), inspected at accc4236a265b9d4078b848cd3bd99dc85f6b112. The separate
direct and empty rules, recursive fields, mutual blocks and nested blocks
are not yet modelled. This rule publishes a public block.
All slot observations are available throughout the step (store.rs:451–556).
The former's type is checked before new type facts. Its telescope and the
constructors see the former (rule/family.rs:21–42,539–543,915).
The constructors' and recursor's staged type facts are strictly after the
formation cutoff and before publication (rule/family.rs:635–636,915–928
and rule/nested/publish.rs:250–258). The recursor type and equation checks
see all these types. The step then publishes equations. Public members
carry the rank of the publishing rule (rule/inductive.rs:296–305).

The surrounding admission relation allocates fresh indices and names.
It supplies roles after resolving external references in the preceding
declarations. The caller supplies annotation arities from the same
history (vlean-hash/src/reserved.rs::binder_annotations). Fresh binders strip wrappers
at exact arity. Shared parameters reuse the former's variables
(rule.rs:929–957). The opening relation counts those parameters and
its caller supplies them as the first variables in the result.

Added admission premises

| Premise | Circuit change | Why an honest proof satisfies it |
| --- | --- | --- |
| The carried annotation is a type. | In rule.rs::Rule::telescope, when A differs from X, read Check(X, S) and read Red(S, Sort u) if S is not already that sort. Apply the same gate to fresh and shared binders. | The stripped wrapper argument is a type. Shared parameters carry the type from the former's binder. |
| An opened index domain is a type. | Carry a Boolean former mode and the parameter count through OpenTele in rule.rs::Rule::telescope, its circuit callers, refcheck and trace emission. Only the family former caller sets the mode and binds the count to its parameter list length. In that mode, constrain the position comparison in both directions. At positions at or beyond the count, read Check(A, S) and, when needed, Red(S, Sort u), gating the sort lookup as well. | The kernel forms the entire former type, including every domain of its index telescope. |
| A generated equation is closed and uses only the recursor's universe parameters. | Apply the declaration-expression bounds from store.rs:123–127 next to the RHS read at rule/family.rs:965, using the block's universe count plus the large-elimination flag. | The kernel abstracts the RHS over the prefix and fields, with level parameters from the family and, for large elimination, the motive. |

Slot ranks, spans, seals, declaration commitments and axiom bookkeeping
are omitted. So are the requirements that an inductive's name is not
anonymous and that a macro-scoped inductive has a bare sort as its type
(store.rs:491–496). The direct rule's field axiom-freedom check
(rule/inductive.rs:238–243) is outside the present scope.
-/
import Spec.Rules.Families.Indexed

set_option autoImplicit false
namespace VLean.Core.Families

inductive FamilyStep (roles : Roles) (annotations : Nat → Option Nat) (before : Context) (b : Block) : Context → Prop
  | plain (m : Member)
      (family : PlainMember roles annotations (withColumns before b roles) b m)
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      (recName : m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
      -- added: the generated equations are closed over the recursor universe formals.
      (bodies : ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
      FamilyStep roles annotations before b (published roles before b)

  | indexed (m : Member)
      (family : IndexedMember roles annotations (withColumns before b roles) b m)
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      (recName : m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
      -- added: the generated equations are closed over the recursor universe formals.
      (bodies : ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
      FamilyStep roles annotations before b (published roles before b)

end VLean.Core.Families
