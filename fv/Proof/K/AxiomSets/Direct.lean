import Proof.K.AxiomSets.FamilySupport
import Proof.K.AxiomSets.Direct.Sets
import Proof.K.History.Direct.Block
import Proof.K.History.Closure.Ordinary

/-! The axiom sets of a direct family, `FamilySupport` for a block of AIR 213
or 214. The rows publish the former, every constructor and the recursor with
the empty set, so each member is within any bound. The decoded forms of the
rules give the terms. A type or a computation rule names only members of the
block and the type of a constructor field, and the row that checks a field
requires the empty set on its type. The field is stored a second time with
shifted universes, which keeps its constants.

The circuit does not compare the sets of the stored types and rules with the
sets of the slots. The bound on them is a consequence of the forms. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.DirectSupport
open Swirl Expressions Core Core.Families
open CoreSoundness.Locality (Kept)
open Core.Families.Nested (PublicBlock)
open History (Assignment Batch Layout)
open History.Closure (MemberKept entryMember lamPrefixKept)
open History.Direct (Decoded nameMember entries_named)
open Family.Constructors (Item Header Good Whole)
open Family.DirectBatch (DirectBlock)

/-! ### Blocks without auxiliary recursors -/

variable {P : Nat → Prop} {b : Block}

/-- Naming a block changes no index and no term. -/
theorem MemberKept.named {m : Member} (f : Nat → ConLeche.Name) (h : MemberKept P m) :
    MemberKept P (nameMember f m) := by
  refine ⟨h.former, h.recursor, ?_⟩
  intro c mem
  obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
  exact h.ctors x inside

theorem entry_kept (kept : ∀ m ∈ b.members, MemberKept P m) {e : Core.Families.Entry}
    (mem : e ∈ b.entries) : Kept P e.constant.type := by
  obtain ⟨m, inside, eq | eq | ⟨c, ctor, eq⟩⟩ := entryMember mem <;> rw [eq]
  · exact (kept m inside).former
  · exact (kept m inside).recursor
  · exact ((kept m inside).ctors c ctor).1

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}

/-- A block whose members and terms are within the bound is supported. -/
theorem supported_of_members {batch : History.Batch key params log} {ids : Assignment}
    {bound : List J0.Digest} (members : ∀ e ∈ b.entries, Within batch ids bound e.constant.index)
    (kept : ∀ m ∈ b.members, MemberKept (Within batch ids bound) m) :
    Supported batch ids bound ⟨b, []⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro c mem
    simp only [PublicBlock.constants, List.map_nil, List.append_nil] at mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    exact members e inside
  · intro c mem
    simp only [PublicBlock.constants, List.map_nil, List.append_nil] at mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    exact entry_kept kept inside
  · intro r mem k rule
    simp only [PublicBlock.recursors, List.append_nil] at mem
    obtain ⟨m, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨c, ctor, rfl⟩ := List.mem_map.mp rule
    exact ((kept m inside).ctors c ctor).2

/-! ### The terms of a decoded direct block -/

variable {traces : List (Option Trace)} {events : List Event} {d : Decoders}
  {K : Family.Constructors.Key} {q first nu ty recTy rules : F} {name recName : List F} {large : Bool}
  {u : Level} {items : List Item} {nameOf : List F → ConLeche.Name} {isK : Bool}

/-- The type of a constructor and its minor premise. The type of a field, and
its copy with shifted universes, are the only terms from outside the block. -/
theorem form_kept (H : Header traces events d K q first nu ty recTy name recName large u)
    (former : P (d.slot K.former)) (shift : Judgment.Projection.ReadsLInst d traces events)
    (domains : ∀ {ctor domain rank : F}, ((54, [K.former, ctor, domain, rank]), (1 : F)) ∈ events →
      Kept P (readExpr d traces domain))
    {n j : Nat} {x : Item} (slot : P (d.slot x.slot))
    (good : Good traces events d K q first nu recTy name recName large n j x) :
    Kept P (readExpr d traces x.ty) ∧ Kept P (readExpr d traces x.minor) := by
  have entry : Kept P (readExpr d traces x.entry) := good.entry ▸ slot
  have major : Kept P (readExpr d traces K.major) := H.major ▸ former
  rcases good.form with ⟨_, _, type, minor, _⟩ | ⟨_, _, type, minor, _⟩ |
    ⟨domain, shifted, _, _, _, type, ⟨_, sent, _⟩, ⟨_, inst, _⟩, minor, _⟩ <;> rw [type, minor]
  · exact ⟨former, trivial, entry⟩
  · exact ⟨⟨former, former⟩, major, ⟨trivial, trivial⟩, trivial, entry, trivial⟩
  · have field := domains sent
    exact ⟨⟨field, former⟩, CoreSoundness.Locality.plainKept (shift inst) field, trivial, entry, trivial⟩

/-- The computation rule of a constructor copies the binders of the recursor
type. Its body adds the major premise, the field and the recursor. -/
theorem rule_kept (H : Header traces events d K q first nu ty recTy name recName large u)
    (former : P (d.slot K.former)) (recursor : P (d.slot K.recursor))
    {n j : Nat} {x : Item} (type : Kept P (readExpr d traces recTy))
    (minor : Kept P (readExpr d traces x.minor))
    (good : Good traces events d K q first nu recTy name recName large n j x) :
    Kept P (readExpr d traces x.rhs) := by
  have major : Kept P (readExpr d traces K.major) := H.major ▸ former
  rcases good.form with ⟨_, _, _, _, body⟩ | ⟨_, _, _, _, body⟩ | ⟨_, _, _, _, _, _, _, _, shape, body⟩
  · exact lamPrefixKept body type trivial
  · refine lamPrefixKept body type ⟨major, ⟨trivial, trivial⟩, ?_⟩
    refine appsKept (H.head ▸ recursor) ?_
    intro y mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    trivial
  · rw [shape] at minor
    exact lamPrefixKept body type ⟨minor.1, trivial, trivial⟩

theorem foldPi_kept {ts : List VLean.Expr} {e : VLean.Expr} (all : ∀ t ∈ ts, Kept P t) (last : Kept P e) :
    Kept P (ts.foldr .pi e) := by
  induction ts with
  | nil => exact last
  | cons t ts ih => exact ⟨all t List.mem_cons_self, ih fun x mem => all x (List.mem_cons_of_mem _ mem)⟩

/-- **The terms of the direct member** name members of the block and
constants of the field types. -/
theorem member_kept (H : Header traces events d K q first nu ty recTy name recName large u)
    (whole : Whole traces events d K q first nu recTy rules name recName large items)
    (former : P (d.slot K.former)) (recursor : P (d.slot K.recursor))
    (slots : ∀ x ∈ items, P (d.slot x.slot)) (shift : Judgment.Projection.ReadsLInst d traces events)
    (domains : ∀ {ctor domain rank : F}, ((54, [K.former, ctor, domain, rank]), (1 : F)) ∈ events →
      Kept P (readExpr d traces domain)) :
    MemberKept P (Family.Constructors.member d traces nameOf K ty recTy name recName isK items) := by
  have form {x : Item} (mem : x ∈ items) :
      Kept P (readExpr d traces x.ty) ∧ Kept P (readExpr d traces x.minor) := by
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
    exact form_kept H former shift domains (slots x mem) (whole.good j x found)
  have major : Kept P (readExpr d traces K.major) := H.major ▸ former
  have type : Kept P (readExpr d traces recTy) := by
    rw [whole.type]
    refine ⟨⟨major, trivial⟩, foldPi_kept ?_ ⟨major, trivial, trivial⟩⟩
    intro t mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    exact (form inside).2
  refine ⟨?_, type, ?_⟩
  · change Kept P (readExpr d traces ty)
    rw [H.sort]
    trivial
  · intro c mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp inside
    exact ⟨(form inside).1, rule_kept H former recursor type (form inside).2 (whole.good j x found)⟩

/-! ### The batch -/

/-- The checks of the exported key beside `Layout` and those of the family rules. -/
structure Checks (key : OracleCircuit) : Prop where
  sets : AxiomSets.Checks key
  rows : checkInventory key = true

section Batch
variable {batch : History.Batch key params log} {ids : Assignment}
  (layout : Layout key) (setup : History.Setup params log) (families : History.Direct.Checks key)
  (checks : Checks key) (logged : SetupLogged params log) (signed : Union.EmptySigned params)
include layout setup families checks logged signed

/-- A direct block. Its slots come from the request that closes its loop. -/
theorem direct_raw (x : DirectBlock batch ids K q first) (bound : List J0.Digest) :
    let raw := (Decoded.direct x).raw
    (∀ e ∈ raw.entries, Within batch ids bound e.constant.index) ∧
      ∀ m ∈ raw.members, MemberKept (Within batch ids bound) m := by
  intro raw
  have set := families.direct.setting layout setup batch ids
  obtain ⟨H, whole, ⟨_, close⟩, _, _⟩ := x.decoded
  obtain ⟨_, sent⟩ := close.loop
  obtain ⟨entries, ends⟩ := members_of_loop set checks.rows checks.sets.inventory logged sent
  have some : Arrays.readArray (batch.localReader ids) batch.w.traces K.ctors ≠ [] :=
    List.length_pos_iff.mp H.nonempty
  obtain ⟨former, recursor⟩ := ends some
  have former := former.below (batch.localReader ids) bound
  have recursor := recursor.below (batch.localReader ids) bound
  have slots : ∀ y ∈ x.items, Within batch ids bound ((batch.localReader ids).slot y.slot) := by
    intro y mem
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨id, us, empty, eq⟩ := entries (readExpr (batch.localReader ids) batch.w.traces y.entry)
      (whole.entries ▸ List.mem_map_of_mem mem)
    rw [(VLean.Expr.const.inj ((whole.good j y found).entry.symm.trans eq)).1]
    exact empty.below _ bound
  constructor
  · intro e mem
    change e ∈ (Family.Constructors.block ..).entries at mem
    rw [Family.Constructors.entries_eq] at mem
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | ⟨⟨y, i⟩, inside, rfl⟩ | rfl
    · exact former
    · obtain ⟨z, listed, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx inside)
      exact slots z listed
    · exact recursor
  · intro m mem
    obtain rfl := List.mem_singleton.mp mem
    refine member_kept H whole former recursor slots
      (families.direct.constructors.shift batch.evaluated (batch.store ids layout setup)) ?_
    intro ctor domain rank field
    obtain ⟨_, _, _, _, _, _, _, ax, record, empty⟩ :=
      domain_of_request batch.evaluated checks.rows logged field
    exact Expression.kept_of_request batch.evaluated layout.judgments.expressions layout.exprSlots
      checks.sets.inventory checks.sets.order checks.sets.prefixes checks.sets.unions logged signed
      batch.logged setup.good record (empty.below bound)

omit layout setup signed in
/-- A block of the empty rule. Its recursor type names the former only. -/
theorem empty_raw (y : History.Batch.Package batch) (own : Family.Empty.IsRoute y.route)
    (bound : List J0.Digest) :
    let raw := (Decoded.empty (ids := ids) y own).raw
    (∀ e ∈ raw.entries, Within batch ids bound e.constant.index) ∧
      ∀ m ∈ raw.members, MemberKept (Within batch ids bound) m := by
  intro raw
  obtain ⟨former, recursor⟩ :=
    ends_of_empty batch.evaluated checks.rows checks.sets.inventory logged y.member y.active own
  have former := former.below (batch.localReader ids) bound
  have recursor := recursor.below (batch.localReader ids) bound
  have active := Decoded.active families y own
  have store : Judgment.Application.Store key params batch.w.publicValues _ batch.w.traces batch.events
      (batch.localReader ids) :=
    ⟨batch.evaluated, families.empty.expressions, families.empty.arrays,
      Arrays.agrees batch.evaluated families.empty.levels families.empty.arrays (batch.localReader ids)⟩
  constructor
  · intro e mem
    change e ∈ (Family.Empty.block ..).entries at mem
    rw [Family.Empty.entries_eq] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact former
    · exact recursor
  · intro m mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨?_, ?_, fun c none => absurd none List.not_mem_nil⟩
    · change Kept _ (readExpr _ _ (cell y.frame.cur 11))
      rw [Family.Empty.former_sort store active]
      trivial
    · change Kept _ (readExpr _ _ (cell y.frame.cur 38))
      rw [Family.Empty.recursor_shape (name := fun _ => .anonymous) batch.evaluated store rfl rfl
        families.empty.levels families.empty.levelParams active]
      exact ⟨⟨former, trivial⟩, former, trivial, trivial⟩

/-- Every bound contains the sets of the whole block and of its terms. -/
theorem supported (s : Decoded batch ids) (bound : List J0.Digest) :
    Supported batch ids bound ⟨s.block, []⟩ := by
  have raw : (∀ e ∈ s.raw.entries, Within batch ids bound e.constant.index) ∧
      ∀ m ∈ s.raw.members, MemberKept (Within batch ids bound) m := by
    cases s with
    | empty y own => exact empty_raw families checks logged y own bound
    | direct x => exact direct_raw layout setup families checks logged signed x bound
  refine supported_of_members ?_ ?_
  · intro e mem
    rw [Decoded.block, entries_named] at mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    exact raw.1 e inside
  · intro m mem
    obtain ⟨m, inside, rfl⟩ := List.mem_map.mp mem
    exact MemberKept.named _ (raw.2 m inside)

/-- **Axiom support of a direct family.** The premise on one member is not
used, because the sets of all members are empty. `families` is the field
`direct` of `Batch.PackageChecks`. -/
theorem _root_.VLean.K.AxiomSets.direct_familySupport (s : Decoded batch ids) :
    FamilySupport batch ids ⟨s.block, []⟩ :=
  fun _ _ _ => supported layout setup families checks logged signed s _

end Batch
end VLean.K.AxiomSets.DirectSupport

#print axioms VLean.K.AxiomSets.DirectSupport.supported
#print axioms VLean.K.AxiomSets.direct_familySupport
