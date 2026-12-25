import Proof.EndToEnd.Readback.Reserved.Families
import Proof.K.History.Stage.DirectTypes.Root
import Proof.K.History.Reuse.Shapes

/-! Identify the singleton family and the length of its constructor list
from the occurrence of any one pinned name in the block. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl J0 K K.History K.History.Reuse Core.Admission Core.Families
open Core.Families.Nested (SourceGroup PublicBlock)
open K.Slot.Reserved (addressPin pinDigests_of_replay)
open K.Expressions (blocks blocks_of_absorb)
open K.Slot.CtorPositions (absorb_functional)
open private Shape.rooted_under from Proof.K.History.Stage.DirectTypes.Root
open private
  path613 path615 path617 path668 path669 path7030 path7056 path2996
  path7383 path3203 path3237 path3071 path7393 path2398 path4913 path5831
  path6172 path2422 path6797 path6482 path8132 path2445 path8330 path8336
  path8476 path8686 path8715 path8721 path8724 path8728 path8732 path8763
  path8773 path9649 path1265 path9655
  from Proof.EndToEnd.Readback.Pins.Address

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
  {bound addr d : J0.Digest} {B : Core.Families.Block} {m : Member} {id : Reserved.FamilyIdentity}

/-- The address leaf chooses the bound root, including the interface. -/
private theorem known {idx : Nat} {hdr : J0.Digest}
    (good : ¬Bad log) (under : UnderRoot log bound d)
    (path : blocks log d = [hdr, (arena idx).toList]) (mem : idx ∈ reservedRoots) :
    ∃ n ∈ reservedRoots, bound = (arena n).toList := by
  obtain ⟨_, _, _, opening⟩ := under
  have eq := (blocks_of_absorb good opening).symm.trans path
  exact ⟨_, mem, (List.cons.inj (List.cons.inj eq).2).1⟩

private theorem other {t : F} {xs : J0.Digest} {ys : List J0.Digest}
    (good : ¬Bad log) (under : UnderRoot log bound d)
    (path : blocks log d = (t :: xs) :: ys) (ne : t ≠ 54) : False := by
  obtain ⟨_, _, _, opening⟩ := under
  have eq := path.symm.trans (blocks_of_absorb good opening)
  exact ne (List.cons.inj (List.cons.inj eq).1).1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3000 in
theorem pin_root (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    {i : Pins.Index} (under : UnderRoot log bound (addressPin params i)) :
    ∃ n ∈ reservedRoots, bound = (arena n).toList := by
  rw [(pinDigests_of_replay replay i.isLt).2] at under
  fin_cases i
  · exact known good under (path613 replay good) (by decide)
  · exact known good under (path615 replay good) (by decide)
  · exact known good under (path617 replay good) (by decide)
  · exact known good under (path668 replay good) (by decide)
  · exact known good under (path669 replay good) (by decide)
  · exact known good under (path7030 replay good) (by decide)
  · exact (other good under (path7056 replay good) (by decide)).elim
  · exact known good under (path2996 replay good) (by decide)
  · exact (other good under (path7383 replay good) (by decide)).elim
  · exact known good under (path3203 replay good) (by decide)
  · exact known good under (path3237 replay good) (by decide)
  · exact known good under (path3071 replay good) (by decide)
  · exact (other good under (path7393 replay good) (by decide)).elim
  · exact (other good under (path2398 replay good) (by decide)).elim
  · exact (other good under (path4913 replay good) (by decide)).elim
  · exact (other good under (path5831 replay good) (by decide)).elim
  · exact (other good under (path6172 replay good) (by decide)).elim
  · exact (other good under (path2422 replay good) (by decide)).elim
  · exact (other good under (path6797 replay good) (by decide)).elim
  · exact (other good under (path6482 replay good) (by decide)).elim
  · exact (other good under (path8132 replay good) (by decide)).elim
  · exact (other good under (path2445 replay good) (by decide)).elim
  · exact (other good under (path8330 replay good) (by decide)).elim
  · exact (other good under (path8336 replay good) (by decide)).elim
  · exact (other good under (path8476 replay good) (by decide)).elim
  · exact (other good under (path8686 replay good) (by decide)).elim
  · exact (other good under (path8715 replay good) (by decide)).elim
  · exact (other good under (path8721 replay good) (by decide)).elim
  · exact (other good under (path8724 replay good) (by decide)).elim
  · exact (other good under (path8728 replay good) (by decide)).elim
  · exact (other good under (path8732 replay good) (by decide)).elim
  · exact (other good under (path8763 replay good) (by decide)).elim
  · exact (other good under (path8773 replay good) (by decide)).elim
  · exact (other good under (path9649 replay good) (by decide)).elim
  · exact (other good under (path1265 replay good) (by decide)).elim
  · exact (other good under (path9655 replay good) (by decide)).elim

theorem Description.dimensions (desc : Description log ids bound id addr)
    (good : ¬Bad log) (functional : Functional log) (shape : Shape ids log ⟨B, []⟩)
    {x : Constant} (mem : x ∈ (PublicBlock.mk B []).constants)
    (under : UnderRoot log bound (ids.address x.index)) :
    B.numUniverses = id.levelParams.length ∧ B.numParams = id.numParams ∧
      ∃ m, B.members = [m] ∧ m.former.index = ids.slot addr := by
  obtain ⟨root, interfaces, family, opened, _⟩ := Shape.rooted_under good shape mem under
  obtain ⟨_, _, spec, u, np, observed, header, univ, pars⟩ := desc.dims
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good observed)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨uEq, pEq, len⟩ := family.dims good (u := u) (np := np) (count := 1)
    (specs := [spec]) header
  change B.numUniverses = _ at uEq
  change B.numParams = _ at pEq
  change (SourceGroup.ofBlock B).members.length = 1 at len
  simp only [SourceGroup.ofBlock, List.length_map] at len
  obtain ⟨m, only⟩ := List.length_eq_one_iff.mp len
  refine ⟨uEq.trans univ.symm, pEq.trans pars.symm, m, only, ?_⟩
  obtain ⟨i, a, pos, ⟨_, rootAt, at_⟩, index⟩ := family.members (j := 0)
    (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩)
    (by simp only [SourceGroup.ofBlock, only]; rfl)
  have zero : i = 0 := Fin.ext pos
  subst i
  cases absorb_functional functional opened rootAt
  cases absorb_functional functional at_ desc.former
  exact index

theorem Description.count (desc : Description log ids bound id addr) (good : ¬Bad log)
    (shape : Shape ids log ⟨B, []⟩) (only : B.members = [m])
    (former : m.former.index = ids.slot addr) : m.ctors.length = id.constructors.length := by
  obtain ⟨u, np, ni, nc, flag, eq, recd⟩ := desc.entry
  obtain ⟨info, _, _, _, exposed, header, _⟩ := recd.reading
  have counts := shape.members.former m (by change m ∈ B.members; simp [only])
  have other : IndAt ids log m.former.index np.val ni.val nc.val flag.val := by
    refine ⟨np, ni, nc, flag, ?_, rfl, rfl, rfl, rfl⟩
    rw [former, ids.address_slot]
    exact ⟨info, exposed, u, _, header⟩
  exact (ctor_count_unique good rfl counts other).trans eq

theorem root_of_name (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    {key : OracleCircuit} {b : K.History.Batch key params log} (named : Pins.Named params ids)
    (placed : Placed b ids ⟨B, []⟩) {x : Constant} (mem : x ∈ (PublicBlock.mk B []).constants)
    (label : ids.name x.index = x.name) (locked : x.name ∈ Reserved.protectedNames) :
    ∃ n ∈ reservedRoots, UnderRoot log (arena n).toList (ids.address x.index) := by
  obtain ⟨m, hm, own⟩ := placed.shape.owner mem
  obtain ⟨bound, i, former⟩ := placed.shape.isFormer hm
  have under : UnderRoot log bound (ids.address x.index) := own.under good ⟨0,i,0,former⟩
  have keyName : ids.name (ids.slot (ids.address x.index)) ∈ Reserved.protectedNames := by
    rw [placed.slots.addressed x mem, label]
    exact locked
  obtain ⟨pin, eq⟩ := named.protected.mp keyName
  obtain ⟨n, hn, rfl⟩ := pin_root replay good (i := pin) (eq ▸ under)
  exact ⟨n, hn, under⟩

end VLean.EndToEnd.ReservedNames
