import Proof.EndToEnd.Readback.Match.Data.Support
import Proof.EndToEnd.Readback.Match.Data.Record
import Proof.EndToEnd.Readback.Match.Info
import Proof.EndToEnd.Readback.Match.Relative
import Proof.EndToEnd.Readback.Match.Point
import Proof.EndToEnd.Readback.Permissions.Records.Block

/-! The formers and the constructors of a block that the consumer submitted
match the records of the translated history.

The caller identifies the block of the history and the positions of its
members, and gives the interface that each address exposes. The rest follows
from this interface. The consumer and the batch that published the block read
the same digest, so the types, the universe arities and the counts agree.
The names in a type agree because each reference is an entry of the history.

- `stored_signature`: the name, the arity and the type of any stored constant.
- `former_counts` and `constructor_counts`: the numbers in the interfaces.
- `former_match` and `constructor_match`: the records. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Match
open Swirl J0 K K.Expressions Core.Admission TermAdmission
open Core.Families (Constant Constructor Context)
open Core.Families.Nested (PublicBlock)
open Encoder (addressName inspectBlock BlockShape Addresses InfoOpening InfoReading)
open K.History (Assignment Batch Layout Admitted Retains IndAt CtorAt)
open K.History.Batch (PackageChecks)
open K.History.Reuse (Stored UnderRoot Placed Presents mem_constants)
open K.Slot.FamilyIds (Exposes)
open K.Family.DataFields (Describes)
open Permissions (entry_of_presents records_of_presents)
open private filled_type fillNames from Proof.EndToEnd.Readback.History
open private BlockShape.numIndices from Proof.EndToEnd.Encoder.Declaration

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {kept : List Declaration} {Γ : Context} {claim : Claim} {names : ConLeche.Name → ConLeche.Name}
  {bound info : J0.Digest} {cv : ConLeche.ConstantVal}

/-- The header of a context constant agrees with the constant that a batch
stores at its address. -/
theorem stored_signature (b : Batch key params log) (layout : Layout key)
    (setup : K.History.Setup params log) (checks : PackageChecks key)
    (shared : SharedNames log claim ids.slot kept names) {x : Constant} {u tag : Nat}
    {fields : List Nat} {digests : List J0.Digest}
    (entry : (x.index, x.name) ∈ historyEntries kept) (stored : Stored b ids x.index u x.type)
    (small : Core.exprLpb x.type ≤ u)
    (refs : References (fun i => ∃ n, (i, n) ∈ historyEntries kept) x.type)
    (context : ContextAddress log claim (ids.address x.index))
    (named : addressName log (ids.address x.index) = cv.name)
    (exposed : Exposes log (ids.address x.index) info)
    (under : UnderRoot log bound (ids.address x.index))
    (opening : InfoOpening log (relativeSlot log ids.slot bound)
      (fillNames log ids.slot kept (consumerNames kept names)) cv tag fields digests info) :
    Signature kept names x u cv := by
  obtain ⟨name, type, opened, _, read⟩ := opening.opened
  refine ⟨?_, opening.nodup, ?_, small, ?_⟩
  · rw [← stored.addressed] at entry
    exact (shared entry context).trans named
  · obtain ⟨v, arity, rfl⟩ := stored.count layout setup checks.reuse
    rw [arity.eq setup.good ⟨_, _, exposed, _, _, _, opened⟩]
    exact opening.arity
  · rw [stored_type b layout setup checks stored under exposed opened,
      filled_type log ids.slot refs] at read
    exact read

/-- The interface of a former holds the four counts of the history. -/
theorem indAt_opening (good : ¬Bad log) {slot : J0.Digest → Nat} {labels : CoreSoundness.Names}
    {i np ni nc flag np' ni' nc' flag' : Nat} {digests : List J0.Digest}
    (data : IndAt ids log i np ni nc flag) (exposed : Exposes log (ids.address i) info)
    (opening : InfoOpening log slot labels cv 68 [np', ni', nc', flag', 0, 0] digests info) :
    np = np' ∧ ni = ni' ∧ nc = nc' ∧ flag = flag' := by
  obtain ⟨_, _, _, _, described, rfl, rfl, rfl, rfl⟩ := data
  obtain ⟨_, _, opened, _⟩ := opening.opened
  have own : Describes log (ids.address i) 84
      [ofNat np', ofNat ni', ofNat nc', ofNat flag'] := ⟨_, exposed, _, _, opened⟩
  obtain ⟨_, same⟩ := described.eq good own
  simp only [K.Family.DataFields.header, List.cons_append, List.nil_append, List.cons.injEq] at same
  obtain ⟨_, _, rfl, rfl, rfl, rfl, _⟩ := same
  exact ⟨opening.small _ (by simp), opening.small _ (by simp), opening.small _ (by simp),
    opening.small _ (by simp)⟩

/-- The interface of a constructor holds its two counts in the history. -/
theorem ctorAt_opening (good : ¬Bad log) {slot : J0.Digest → Nat} {labels : CoreSoundness.Names}
    {i np nf np' nf' : Nat} {digests : List J0.Digest}
    (data : CtorAt ids log i np nf) (exposed : Exposes log (ids.address i) info)
    (opening : InfoOpening log slot labels cv 69 [np', nf', 0, 0, 0, 0] digests info) :
    np = np' ∧ nf = nf' := by
  obtain ⟨_, _, described, rfl, rfl⟩ := data
  obtain ⟨_, _, opened, _⟩ := opening.opened
  have own : Describes log (ids.address i) 85 [ofNat np', ofNat nf'] := ⟨_, exposed, _, _, opened⟩
  obtain ⟨_, same⟩ := described.eq good own
  simp only [K.Family.DataFields.header, List.cons_append, List.nil_append, List.cons.injEq] at same
  obtain ⟨_, _, rfl, rfl, _⟩ := same
  exact ⟨opening.small _ (by simp), opening.small _ (by simp)⟩

/-- A block of the history has the batch that published it. -/
theorem placed_of_presents {p : PublicBlock} {d : Declaration} (ok : Admitted ids log kept Γ)
    (retain : Retains key params ids log) (here : Presents p d) (mem : d ∈ kept) :
    ∃ b : Batch key params log, Placed b ids p := by
  have attached := ok.placements retain d mem
  cases here with
  | ordinary empty =>
    obtain ⟨B, aux⟩ := p
    dsimp only at empty attached
    subst empty
    exact attached
  | nested => exact attached

section Members
variable {p : PublicBlock} {d : Declaration} {s : Core.Families.Member} {c : Constructor}
  {ds : Array Digest} {b : BlockShape} {scope : Addresses} {m former : Encoder.Member}
  {slot : J0.Digest → Nat} {labels : CoreSoundness.Names}

/-- The numbers of a former in the parsed block are those of the history. -/
theorem former_counts (good : ¬Bad log) (ok : Admitted ids log kept Γ)
    (retain : Retains key params ids log) (here : Presents p d) (mem : d ∈ kept)
    (at_ : p.original.members[m.i]? = some s) {caps : ConLeche.IndCaps}
    (kind : m.record = .indInfo cv caps) (exposed : Exposes log (ids.address s.former.index) info)
    (reading : InfoReading log ds b scope slot labels m info) :
    BlockShape.numIndices b m.i = some s.numIndices ∧
      ∃ cs, b.constructors[m.i]? = some cs ∧ p.original.numParams = b.params ∧
        s.ctors.length = cs.length ∧ p.original.recursive = b.isRec := by
  obtain ⟨_, placed⟩ := placed_of_presents ok retain here mem
  simp only [InfoReading, kind] at reading
  obtain ⟨_, cs, indices, group, opening⟩ := reading
  obtain ⟨np, rfl, nc, flag⟩ := indAt_opening good
    (placed.shape.members.former s (List.mem_of_getElem? at_)) exposed opening
  refine ⟨indices, cs, group, np, nc, ?_⟩
  revert flag
  cases p.original.recursive <;> cases b.isRec <;> decide

/-- The numbers in the record of a constructor are those of the history. -/
theorem constructor_counts (good : ¬Bad log) (ok : Admitted ids log kept Γ)
    (retain : Retains key params ids log) (here : Presents p d) (mem : d ∈ kept)
    (at_ : p.original.members[m.i]? = some s) (child : s.ctors[m.j]? = some c)
    {numParams numFields : Nat} {parent : ConLeche.Name}
    (kind : m.record = .ctorInfo cv numParams numFields parent)
    (exposed : Exposes log (ids.address c.index) info)
    (reading : InfoReading log ds b scope slot labels m info) :
    p.original.numParams = numParams ∧ c.numFields = numFields := by
  obtain ⟨_, placed⟩ := placed_of_presents ok retain here mem
  simp only [InfoReading, kind] at reading
  exact ctorAt_opening good (placed.shape.members.ctor s (List.mem_of_getElem? at_) c
    (List.mem_of_getElem? child)) exposed reading

/-- The record of a former that the consumer submitted matches the record of
the former at the same position of a block of the history. The block is an
ordinary family with no auxiliary recursors or a nested block. The history can
use any internal names, and the capabilities are not compared. -/
theorem former_match (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (retain : Retains key params ids log)
    (ok : Admitted ids log kept Γ) (shared : SharedNames log claim ids.slot kept names)
    (here : Presents p d) (mem : d ∈ kept) (at_ : p.original.members[m.i]? = some s)
    {caps : ConLeche.IndCaps} (kind : m.record = .indInfo cv caps)
    (context : ContextAddress log claim (ids.address s.former.index))
    (named : addressName log (ids.address s.former.index) = m.cv.name)
    (exposed : Exposes log (ids.address s.former.index) info)
    (under : UnderRoot log bound (ids.address s.former.index))
    (reading : InfoReading log ds b scope (relativeSlot log ids.slot bound)
      (fillNames log ids.slot kept (consumerNames kept names)) m info) :
    ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src m.record := by
  obtain ⟨batch, placed⟩ := placed_of_presents ok retain here mem
  have inside := List.mem_of_getElem? at_
  have same : m.cv = cv := by rw [Encoder.Member.cv, kind]; rfl
  simp only [InfoReading, kind, same] at reading
  obtain ⟨_, _, _, _, opening⟩ := reading
  obtain ⟨small, refs⟩ := (block_support ok.reaches here mem).former s inside
  have signature : Signature kept names s.former p.original.numUniverses cv :=
    stored_signature batch layout setup checks shared
      (entry_of_presents here mem (mem_constants.mpr (.former at_)))
      (placed.slots.entries _ (List.mem_append_left _ (List.mem_append_left _ (former_entry at_))))
      small refs context (same ▸ named) exposed under opening
  obtain ⟨⟨_, source⟩, _⟩ := records_of_presents here mem inside
  rw [kind]
  exact ⟨_, source, signature.former _ _⟩

/-- The record of a constructor that the consumer submitted matches the record
of the constructor at the same position of a block of the history. The parent
is the former at the same index on both sides. Its address gives the name that
the record of the constructor mentions. -/
theorem constructor_match (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (retain : Retains key params ids log)
    (ok : Admitted ids log kept Γ) (shared : SharedNames log claim ids.slot kept names)
    (here : Presents p d) (mem : d ∈ kept) (at_ : p.original.members[m.i]? = some s)
    (child : s.ctors[m.j]? = some c)
    {records : List ConLeche.ConstantInfo} {n : Nat} {cs : List Encoder.Member}
    (inspected : inspectBlock records n = some b) (first : b.formers[m.i]? = some former)
    (group : b.constructors[m.i]? = some cs) (listed : cs[m.j]? = some m)
    {numParams numFields : Nat} {parent : ConLeche.Name}
    (kind : m.record = .ctorInfo cv numParams numFields parent)
    (parentContext : ContextAddress log claim (ids.address s.former.index))
    (parentNamed : addressName log (ids.address s.former.index) = former.cv.name)
    (context : ContextAddress log claim (ids.address c.index))
    (named : addressName log (ids.address c.index) = m.cv.name)
    (exposed : Exposes log (ids.address c.index) info)
    (under : UnderRoot log bound (ids.address c.index))
    (reading : InfoReading log ds b scope (relativeSlot log ids.slot bound)
      (fillNames log ids.slot kept (consumerNames kept names)) m info) :
    ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src m.record := by
  obtain ⟨batch, placed⟩ := placed_of_presents ok retain here mem
  have inside := List.mem_of_getElem? at_
  have ctor := List.mem_of_getElem? child
  obtain ⟨rfl, rfl⟩ := constructor_counts setup.good ok retain here mem at_ child kind exposed reading
  have same : m.cv = cv := by rw [Encoder.Member.cv, kind]; rfl
  simp only [InfoReading, kind, same] at reading
  obtain ⟨small, refs⟩ := (block_support ok.reaches here mem).ctor s inside c ctor
  have signature : Signature kept names c.toConstant p.original.numUniverses cv :=
    stored_signature batch layout setup checks shared
      (entry_of_presents here mem (mem_constants.mpr (.ctor at_ child)))
      (placed.slots.entries _
        (List.mem_append_left _ (List.mem_append_right _ (ctor_entry at_ child))))
      small refs context (same ▸ named) exposed under reading
  have owner : names s.former.name = parent := by
    have stored := placed.slots.entries _
      (List.mem_append_left _ (List.mem_append_left _ (former_entry at_)))
    have entry := entry_of_presents here mem (mem_constants.mpr (.former at_))
    rw [← stored.addressed] at entry
    exact ((shared entry parentContext).trans parentNamed).trans
      (inspected_parent inspected first group listed kind).symm
  rw [kind]
  exact ⟨_, (records_of_presents here mem inside).2.1 c ctor, signature.constructor owner⟩

end Members

end VLean.EndToEnd.Match

#print axioms VLean.EndToEnd.Match.stored_signature
#print axioms VLean.EndToEnd.Match.former_counts
#print axioms VLean.EndToEnd.Match.constructor_counts
#print axioms VLean.EndToEnd.Match.former_match
#print axioms VLean.EndToEnd.Match.constructor_match
