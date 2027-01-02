import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Member
import Proof.EndToEnd.Readback.Reserved.Roots

/-! A bound root read from a pin fixes all former and constructor fields
used by the reserved family comparison. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl J0 K K.History K.History.Reuse Core.Admission Core.Families
open Core.Families.Nested (PublicBlock)
open K.History.Batch (PackageChecks)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {bound addr : J0.Digest} {B : Core.Families.Block} {m : Member} {id : Reserved.FamilyIdentity}
  {b : K.History.Batch key params log} {arena : Nat → Vector F 8}

def AllNamed (ids : Assignment) : Reserved.History := fun i => some (ids.name i)

private theorem matches_type (layout : Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) {former header : J0.Digest}
    {ps : List ConLeche.Name} {entry : ConLeche.Name × ConLeche.Expr} {c : Constant}
    {role i j : F} (member : MemberSpec log ids former addr ps entry header)
    (parent : Absorb log J0.zero [address![54,0,0,0], bound] former)
    (own : Absorb log J0.zero [address![54,role,i,j], bound] addr)
    (stored : Stored b ids c.index B.numUniverses c.type) (index : c.index = ids.slot addr)
    (name : ids.name c.index = c.name) (arity : B.numUniverses = ps.length) :
    Reserved.matchesType (AllNamed ids) c B.numUniverses ⟨entry.1, ps, entry.2⟩ = true := by
  rw [index] at stored name
  have ty := member.matches parent own b layout setup checks stored
  change Reserved.namedTerm (AllNamed ids) ps c.type = entry.2 at ty
  simp only [Reserved.matchesType, name.symm.trans member.name, arity, ty,
    beq_self_eq_true, Bool.and_true]

private theorem former_mem (only : B.members = [m]) :
    (⟨m.former, .former 0, B.numUniverses⟩ : Core.Families.Entry) ∈ B.entries := by
  simp [Block.entries, Block.formers, only]

private theorem ctor_mem {j : Nat} {c : Constructor} (only : B.members = [m])
    (at_ : m.ctors[j]? = some c) :
    (⟨c.toConstant, .ctor 0 j, B.numUniverses⟩ : Core.Families.Entry) ∈ B.entries := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  apply List.mem_flatMap.mpr
  refine ⟨(m, 0), List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [only]; rfl), ?_⟩
  exact List.mem_map.mpr ⟨(c, j), List.mk_mem_zipIdx_iff_getElem?.mpr at_, rfl⟩

theorem Description.matched (desc : Description log ids bound id addr)
    (layout : Layout key) (setup : K.History.Setup params log) (checks : PackageChecks key)
    (placed : Placed b ids ⟨B, []⟩) (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    {x : Constant} (mem : x ∈ (PublicBlock.mk B []).constants)
    (under : UnderRoot log bound (ids.address x.index)) :
    Reserved.blockMatches (AllNamed ids) B = true := by
  obtain ⟨arity, np, m, only, former⟩ := desc.dimensions setup.good setup.functional placed.shape
    mem under
  have count := desc.count setup.good placed.shape only former
  obtain ⟨u, n, ni, nc, flag, _, info⟩ := desc.entry
  have fm := former_mem only
  have named : ids.name m.former.index = m.former.name := labels _ fm
  have title : m.former.name = id.former.1 := by rw [← named, former, info.name]
  have first := matches_type (B := B) (c := m.former) layout setup checks info desc.former
    desc.former (placed.slots.entries _ fm) former named arity
  have locals : (fun i => if i = m.former.index then some m.former.name else AllNamed ids i) =
      AllNamed ids := by
    funext i
    split
    · subst i; exact congrArg some named.symm
    · rfl
  have others : (m.ctors.zip id.constructors).all (fun (c, e) =>
      Reserved.matchesType (AllNamed ids) c.toConstant B.numUniverses
        ⟨e.1, id.levelParams, e.2⟩) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨c, e⟩ hit
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨get, expect⟩ := List.getElem?_zip_eq_some.mp at_
    obtain ⟨a, own, header, item⟩ := desc.constructors j e expect
    have pair := placed.shape.block.pairs m (by change m ∈ B.members; simp [only]) get
    rw [former, ids.address_slot] at pair
    have address : ids.address c.index = a := pair_child_unique setup.good setup.functional
      pair ⟨0, bound, desc.former, own⟩
    have cm := ctor_mem only get
    have same : c.index = ids.slot a := by
      rw [← address]
      exact (placed.slots.addressed c.toConstant
        (List.mem_append_left _ (List.mem_map.mpr ⟨_, cm, rfl⟩))).symm
    exact matches_type (B := B) (c := c.toConstant) layout setup checks item desc.former own
      (placed.slots.entries _ cm) same (labels _ cm) arity
  have identity : (Reserved.familyRecord m.former.name).orElse
      (fun _ => Reserved.generatedFamilies.lookup m.former.name) = some id := title.symm ▸ desc.identity
  simp only [Reserved.blockMatches, only, identity, locals, first, others, count, np, beq_self_eq_true,
    Bool.and_true]
  rfl

theorem authentic_of_placed (replay : ExportCore.SetupReplay arena params log)
    (layout : Layout key) (setup : K.History.Setup params log) (checks : PackageChecks key)
    (named : Pins.Named params ids)
    (records : ∀ n ∈ reservedRoots, described log ids (arena n).toList)
    (placed : Placed b ids ⟨B, []⟩) (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (e : Core.Families.Entry) (mem : e ∈ B.entries) (locked : e.constant.name ∈ Reserved.protectedNames) :
    Reserved.blockMatches (AllNamed ids) B = true := by
  have inside : e.constant ∈ (PublicBlock.mk B []).constants :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, mem, rfl⟩)
  obtain ⟨n, hn, under⟩ := root_of_name replay setup.good named placed inside (labels e mem) locked
  obtain ⟨id, addr, desc⟩ := records n hn
  exact desc.matched layout setup checks placed labels inside under

end VLean.EndToEnd.ReservedNames
