import Proof.K.AxiomSets.Prior.Staged.Calls
import Proof.K.AxiomSets.Prior.Staged.Types
import Proof.K.History.Closure.Ordinary

/-! Every constant in an ordinary staged block has a slot record of a smaller
final rank in the same batch, or is an entry of the block itself. This is
`point_references_prior` for the types and the computation rules of a seal.

The rows check the type of each member, constructor and recursor below the last
rank of the seal. They do not check a computation rule as a term with a type.
They build it: it closes the minor premise, applied to the fields and to the
recursive calls, over the prefix and the fields. The prefix occurs in the type
of the recursor, so its references are known, and it contains the minor
premise, whose type binds the fields and the hypotheses. The calls mention
only these and the recursors of the block.

No admission history occurs here, and no judgment of the rows is interpreted. So
the block need not be admitted, and no `FamilyStep` is assumed. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl Core Core.Families Expressions
open TermAdmission (References)
open Family (Seal.Row Seal.Block Seal.Entry)

local notation "c" => Swirl.Expr.cur
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {ids : History.Assignment} {r : Frame} {es : List Seal.Entry} {j : Nat}

namespace Prior.Staged

/-- The local variables that a seal shares are bound in the type of each recursor. -/
private theorem prefix_known {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events : List Event} {d : Decoders} {P : Nat → Prop}
    {e : Seal.Entry} {i : Nat}
    (sup : Family.Member.Support key params pvs heights traces events d)
    (checked : Family.Member.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e)
    (recursor : References P (readExpr d traces (cell e.row.2.cur 236))) :
    ∀ x ∈ Arrays.readArray d traces (cell r.cur 60), References P x := by
  have shape := Family.Member.type_shape sup
    (Family.Decoded.active checked sup.tele.store.batch (sealed.rows.entry at_).1)
    (Family.Decoded.reads_member (labels := fun _ => .anonymous) sealed.rows at_)
  intro x mem
  rw [← (Family.Decoded.shared_at sealed.rows at_).prefixVars] at mem
  exact (references_before_pi shape recursor).2 x
    (List.mem_append_left _ (List.mem_append_left _ mem))

/-- The computation rule of one constructor row, given the types of the block. -/
private theorem rule_known {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events : List Event} {d : Decoders} {P : Nat → Prop}
    {labels : Nat → ConLeche.Name} {e : Seal.Entry} {i : Nat} {x : Nat × Frame}
    (asm : Family.Assembly.Checks key)
    (sup : Family.Member.Support key params pvs heights traces events d)
    (ctorSup : Family.Constructor.Support key params pvs heights traces events d)
    (injective : Function.Injective d.slot)
    (row : Seal.Row key params pvs traces events Family.Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e)
    (inside : x ∈ e.ctors)
    (binders : ∀ y ∈ Arrays.readArray d traces (cell r.cur 60), References P y)
    (recursors : ∀ m ∈ (Family.Decoded.block d traces labels r es).members, P m.recursor.index) :
    References P (Family.Decoded.constructor d traces labels x.2).rhs := by
  have mem := List.mem_of_getElem? at_
  obtain ⟨_, listed⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨own, _, same⟩ := (sealed.rows.constructors e mem).row listed
  have store := ctorSup.store
  have live := Family.Assembly.active_ctor asm.constructor.rows store.batch own
  have ctx := Family.Assembly.rowContext sealed.rows at_ same
  have keyed := Family.Assembly.keyed (labels := labels) sup asm.member sealed
  have targets : Family.Recursive.ReadsTarget d traces events (Family.Decoded.block d traces labels r es)
      (cell r.cur 19) (cell r.cur 77) (cell r.cur 53) (cell r.cur 84) (cell r.cur 60) (cell r.cur 46) :=
    Family.Recursive.readsTarget store sup.levels asm.constructor.recursive
      asm.constructor.judgments.get asm.constructor.apps asm.constructor.judgments.levels
      asm.constructor.levelParams keyed (Family.Assembly.countsUniverses sup injective sealed)
      (Family.Assembly.countsIndices sup asm.seal_ asm.member asm.applied row sealed)
  rw [← ctx.types, ← ctx.recursors, ← ctx.params, ← ctx.universes, ← ctx.prefixVars, ← ctx.motives]
    at targets
  have levels := keyed.levels
  rw [← ctx.universes] at levels
  have minor := Family.Constructor.minor_of_row ctorSup live levels
    (ctor := Family.Decoded.constructor d traces labels x.2) ⟨rfl, rfl, rfl, rfl⟩ [] []
  have shared : readExpr d traces (cell x.2.cur 209) ∈ Arrays.readArray d traces (cell r.cur 60) := by
    rw [Family.Decoded.prefix_read sup row]
    refine List.mem_append_right _ ?_
    rw [Arrays.readArray, show Arrays.Kind.expr.read traces (cell r.cur 39) = _ from sealed.lists.minors]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, mem, List.mem_map_of_mem inside⟩)
  rw [Family.Constructor.minor_read store live [] []] at shared
  rw [← ctx.prefixVars] at binders shared
  have calls := live.request (bus := 69)
    (message := [c 31, c 338, c 279, c 409, c 286, c 259, c 292 +ₑ c 462, c 113, c 103, c 141, c 62,
      c 345, c 160, c 465]) (by decide)
  exact references_rule binders shared minor.typeShape
    (references_calls store ctorSup.helpers asm.constructor.recursive targets binders recursors
      calls) minor.equationBody

end Prior.Staged

open Prior.Staged

/-- **The references of a staged block.** Each constant and each projection owner
in a type or in a computation rule of the block has a slot record of final rank
below the last rank of the seal, or is an entry of the block. -/
theorem staged_references (layout : History.Layout key) (setup : History.Setup params log)
    (scope : Prior.checkImportScope key = true) (checks : History.Batch.PackageChecks key)
    (providers : History.Stage.SealTypes.checkInventory key = true)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    let B := b.familyBlock ids r es
    let P (i : Nat) := Prior b ids (cell r.cur 90).val i ∨ ∃ e ∈ B.entries, e.constant.index = i
    ∀ m ∈ B.members, References P m.former.type ∧ References P m.recursor.type ∧
      ∀ x ∈ m.ctors, References P x.type ∧ References P x.rhs := by
  intro B P
  change ∀ m ∈ B.members, References (Known b ids r es) _ ∧ References (Known b ids r es) _ ∧
    ∀ x ∈ m.ctors, References (Known b ids r es) _ ∧ References (Known b ids r es) _
  obtain ⟨_, replay⟩ := setup.replay
  have asm := checks.staged.assembly
  have injective := b.local_injective ids layout setup checks.staged.ids
    (b.familyIds layout setup checks.staged.ids.names checks.interfaces)
  have sup := Family.Assembly.support_of_batch asm b.evaluated replay injective
  have ctorSup := Family.Constructor.Support.of_batch asm.constructor b.evaluated replay
    fun _ same => injective same
  have closed := Family.Singleton.types_closed (labels := ids.name) sup layout.points.slots sealed
  have known {x : F} := known_of_check (x := x) layout setup scope checks providers row sealed
  have recursors : ∀ m ∈ B.members, Known b ids r es m.recursor.index := fun m mem =>
    let ⟨e, inside, eq⟩ := History.Closure.recursorEntry mem
    .inr ⟨e, inside, congrArg _ eq⟩
  intro m mem
  have formerClosed := History.Closure.formerClosed closed mem
  have recursorClosed := History.Closure.recursorClosed closed mem
  have ctorClosed {x : Constructor} (inside : x ∈ m.ctors) := History.Closure.ctorClosed closed mem inside
  obtain ⟨e, listed, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp listed
  have recursor := known recursorClosed (recursor_checked sup asm sealed at_)
  refine ⟨known formerClosed (former_checked sup asm sealed at_), recursor, fun x inside => ?_⟩
  have typeClosed := ctorClosed inside
  obtain ⟨f, chained, rfl⟩ := List.mem_map.mp inside
  obtain ⟨_, place⟩ := List.mem_iff_getElem?.mp chained
  obtain ⟨own, _, same⟩ := (sealed.rows.constructors e listed).row place
  have type := ctor_checked ctorSup.routing
    (Family.Assembly.active_ctor asm.constructor.rows b.evaluated own)
  rw [(Family.Assembly.rowContext sealed.rows at_ same).rank] at type
  exact ⟨known typeClosed type, rule_known asm sup ctorSup injective row sealed at_ chained
    (prefix_known sup asm.member sealed at_ recursor) recursors⟩

/-- **The types and the computation rules of a staged block** mention only
constants of smaller final rank and entries of the block. `MemberKept` does not
cover the owners of projections, for which see `staged_references`. -/
theorem staged_kept (layout : History.Layout key) (setup : History.Setup params log)
    (scope : Prior.checkImportScope key = true) (checks : History.Batch.PackageChecks key)
    (providers : History.Stage.SealTypes.checkInventory key = true)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    let B := b.familyBlock ids r es
    let P (i : Nat) := Prior b ids (cell r.cur 90).val i ∨ ∃ e ∈ B.entries, e.constant.index = i
    ∀ m ∈ B.members, History.Closure.MemberKept P m := by
  intro B P m mem
  obtain ⟨former, recursor, ctors⟩ :=
    staged_references layout setup scope checks providers row sealed m mem
  exact ⟨kept_of_references former, kept_of_references recursor, fun x inside =>
    (ctors x inside).imp kept_of_references kept_of_references⟩

end VLean.K.AxiomSets

#print axioms VLean.K.AxiomSets.staged_references
#print axioms VLean.K.AxiomSets.staged_kept
