import Proof.K.Family.Singleton.Member
import Proof.Families.EquationClosure

/-! A sealed block with one member, docs/rules.md §9.3: the staged rows of
AIR 212 under the seal of AIR 213. The seal's recursive flag selects the
relation. Without it the member satisfies `IndexedMember`, and with it
`RecursiveMember`.

The judgments are read in the contexts of `Decoded.mutual_family`, and the
annotation map must agree with the committed addresses at the domains that the
member opens. The premise for the constructors is `Constructs` at each row that
the block lists, which is the conclusion of `Constructor.single_constructor`
there (`constructs_of_batch`). The elimination conditions, the counts and the
order of the prefix come from the rows. -/

set_option autoImplicit false
namespace VLean.K.Family.Singleton
open Swirl Core Core.Families
open Expressions hiding childDifference
open Seal (Row)
open Member (Support KnownDomains)
open Decoded (block member constructor)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry}
  {j : Nat} {annotations : Nat → Option Nat} {roles : Roles} {before : Context}

/-- The premises on the judgments of a sealed block: those below its first
rank, those up to `ready` with its types, and those below its last rank with
all its entries. -/
structure Staged (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (roles : Roles)
    (before : Context) (b : Block) (r : Frame) : Prop where
  early : Point.Below key params pvs traces events (d.reading traces) before (cell r.cur 26).val
  formers : Point.Below key params pvs traces events (d.reading traces)
    (withTypes before b roles b.formers) ((cell r.cur 74).val + 1)
  entries : Point.Below key params pvs traces events (d.reading traces)
    (withTypes before b roles b.entries) (cell r.cur 90).val

/-- The premise for the constructors of a block `b` with the rows `es`. -/
def Constructed (d : Decoders) (traces : List (Option Trace)) (labels : Nat → ConLeche.Name)
    (annotations : Nat → Option Nat) (roles : Roles) (before : Context) (b : Block)
    (es : List Seal.Entry) : Prop :=
  ∀ e ∈ es, ∀ k ∈ e.ctors, Constructs d traces annotations (withTypes before b roles b.formers)
    (withTypes before b roles b.entries) b (member d traces labels e) k.2 (constructor d traces labels k.2)

section
variable (sup : Support key params pvs heights traces events d)
  (sealChecked : Seal.checkInventory key = true) (checked : Member.checkInventory key = true)
  (formation : Tele.checkInventory key = true) (row : Row key params pvs traces events Seal.group j r)
include sup sealChecked checked formation row

/-- **One member, not recursive.** -/
theorem indexed_member (sealed : Seal.Block key params pvs d traces events r [e])
    (off : cell r.cur 120 = 0) (known : KnownDomains params traces events d annotations e.row.2)
    (staged : Staged key params pvs traces events d roles before (block d traces labels r [e]) r)
    (constructors : Constructed d traces labels annotations roles before
      (block d traces labels r [e]) [e]) :
    IndexedMember roles annotations before (block d traces labels r [e]) (member d traces labels e) := by
  have on : cell r.cur 120 ≠ 1 := by rw [off]; decide
  have mem := List.mem_singleton_self e
  obtain ⟨formed, independent⟩ := Decoded.formed (labels := labels) sup formation checked
    (Seal.spans_check sealChecked) sealed (i := 0) rfl staged.early
  have heads : Recursive.SameHeads (blockHeads (block d traces labels r [e]))
      [.const (member d traces labels e).former.index []] := .cons ⟨_, _, _, rfl, rfl⟩ .nil
  obtain ⟨result, indices, paramDomains, indexDomains, motiveDepth, majorDepth, shifted, terminal,
    motiveType, motive, whole, opening, recursor⟩ :=
    shape (annotations := annotations) (roles := roles) (before := before) (labels := labels) sup checked
      row sealed known staged.formers staged.entries
  refine ⟨rfl, decide_eq_false on, formed, heads.occurs independent, result, _, _, indices, paramDomains,
    indexDomains, minors d traces e, motiveDepth, majorDepth, shifted, terminal, motiveType, erasure e,
    opening, elimination sup.level sealed, by simp [minors, member], by simp [erasure, member], ?_,
    recursor⟩
  intro i ctor minor flag at_ minorAt flagAt
  simp only [member, minors, erasure, List.getElem?_map, Option.map_eq_some_iff] at at_ minorAt flagAt
  obtain ⟨k, at_, rfl⟩ := at_
  simp only [at_, Option.some.injEq, exists_eq_left'] at minorAt flagAt
  subst minorAt flagAt
  have inside := List.mem_of_getElem? at_
  have built := (constructors e mem k inside).indexed sup sealed inside (not_recursive sealed on inside)
  rw [motive, whole] at built
  exact built

/-- **One member, recursive.** -/
theorem recursive_member (sealed : Seal.Block key params pvs d traces events r [e])
    (on : cell r.cur 120 = 1) (known : KnownDomains params traces events d annotations e.row.2)
    (staged : Staged key params pvs traces events d roles before (block d traces labels r [e]) r)
    (constructors : Constructed d traces labels annotations roles before
      (block d traces labels r [e]) [e]) :
    RecursiveMember roles annotations before (block d traces labels r [e]) (member d traces labels e) := by
  have mem := List.mem_singleton_self e
  obtain ⟨formed, independent⟩ := Decoded.formed (labels := labels) sup formation checked
    (Seal.spans_check sealChecked) sealed (i := 0) rfl staged.early
  obtain ⟨result, indices, paramDomains, indexDomains, motiveDepth, majorDepth, shifted, terminal,
    motiveType, motive, whole, opening, recursor⟩ :=
    shape (annotations := annotations) (roles := roles) (before := before) (labels := labels) sup checked
      row sealed known staged.formers staged.entries
  refine ⟨rfl, decide_eq_true on, formed, independent, result, _, _, indices, paramDomains,
    indexDomains, minors d traces e, motiveDepth, majorDepth, shifted, terminal, motiveType, erasure e,
    recursion e, opening, elimination sup.level sealed, by simp [minors, member],
    by simp [erasure, member], by simp [recursion, member], recursive_eq sealed, ?_, recursor⟩
  intro i ctor minor flag bit at_ minorAt flagAt bitAt
  simp only [member, minors, erasure, recursion, List.getElem?_map, Option.map_eq_some_iff]
    at at_ minorAt flagAt bitAt
  obtain ⟨k, at_, rfl⟩ := at_
  simp only [at_, Option.some.injEq, exists_eq_left'] at minorAt flagAt bitAt
  subst minorAt flagAt bitAt
  have inside := List.mem_of_getElem? at_
  have built := (constructors e mem k inside).recursive sup sealed inside
  rw [motive, whole] at built
  exact built

/-- **A sealed block with one member** satisfies the single-member rule that
its recursive flag selects. -/
theorem single_family (sealed : Seal.Block key params pvs d traces events r es)
    (one : cell r.cur 23 = 1)
    (known : ∀ e ∈ es, KnownDomains params traces events d annotations e.row.2)
    (staged : Staged key params pvs traces events d roles before (block d traces labels r es) r)
    (constructors : Constructed d traces labels annotations roles before
      (block d traces labels r es) es) :
    ∃ e, es = [e] ∧
      ((cell r.cur 120 = 0 ∧ IndexedMember roles annotations before (block d traces labels r es)
        (member d traces labels e)) ∨
      (cell r.cur 120 = 1 ∧ RecursiveMember roles annotations before (block d traces labels r es)
        (member d traces labels e))) := by
  obtain ⟨e, rfl⟩ := single_entry sealed one
  have known := known e (List.mem_singleton_self e)
  refine ⟨e, rfl, (recursive_bit row).imp (fun off => ⟨off, ?_⟩) fun on => ⟨on, ?_⟩⟩
  · exact indexed_member sup sealChecked checked formation row sealed off known staged constructors
  · exact recursive_member sup sealChecked checked formation row sealed on known staged constructors

/-- **The family step of a sealed block with one member.** The slots and names
of the entries are distinct and the recursor is named after its type, as in the
other family steps. The closed types come from the slot table, and the closed
right-hand sides from the member relation. -/
theorem single_family_step {Γ : Context} (slots : Slot.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) (one : cell r.cur 23 = 1)
    (known : ∀ e ∈ es, KnownDomains params traces events d annotations e.row.2)
    (indexNames : ((block d traces labels r es).entries.map (·.constant.index)).Nodup)
    (declNames : ((block d traces labels r es).entries.map (·.constant.name)).Nodup)
    (recNames : ∀ m ∈ (block d traces labels r es).members, m.recursor.name = .str m.former.name "rec")
    (staged : Staged key params pvs traces events d roles
      (withColumns Γ (block d traces labels r es) roles) (block d traces labels r es) r)
    (constructors : Constructed d traces labels annotations roles
      (withColumns Γ (block d traces labels r es) roles) (block d traces labels r es) es) :
    FamilyStep roles annotations Γ (block d traces labels r es)
      (published roles Γ (block d traces labels r es)) := by
  have types := types_closed (labels := labels) sup slots sealed
  obtain ⟨e, rfl, ⟨_, family⟩ | ⟨_, family⟩⟩ := single_family sup sealChecked checked formation row
    sealed one known staged constructors
  · exact .nonrecursive _ family indexNames declNames (recNames _ (List.mem_singleton_self _)) types
      family.bodies
  · exact .recursive _ family indexNames declNames (recNames _ (List.mem_singleton_self _)) types
      family.bodies

end

end VLean.K.Family.Singleton

#print axioms VLean.K.Family.Singleton.constructs_of_batch
#print axioms VLean.K.Family.Singleton.elimination
#print axioms VLean.K.Family.Singleton.shape
#print axioms VLean.K.Family.Singleton.types_closed
#print axioms VLean.K.Family.Singleton.indexed_member
#print axioms VLean.K.Family.Singleton.recursive_member
#print axioms VLean.K.Family.Singleton.single_family
#print axioms VLean.K.Family.Singleton.single_family_step
