import Proof.J0.AddressHeader
import Proof.K.Nested.View.Collections
import Proof.K.GroupedExport.Opening
import Proof.K.Address

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions J0 Core.Families Core.Families.Nested
open Judgment.Application (Store)
open Judgment.Normal (record)
open GroupedExport (compressStep headerStep logged_compressStep)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "p" => Swirl.Expr.param
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- External declaration-table interpretation. Groups are keyed by the bound
root over a structural root and an interface root. The completed spec prefix
at the structural root gives the dimensions of the group. Address agreement
then identifies the indicated former in that group, using the bound root
actually opened by the row. This is the join with the authenticated family
history. -/
structure SourceGroupReads (log : Log) (events : List Event) (d : Decoders)
    (tables : Digest → SourceGroup) : Prop where
  completedPrefix : ∀ {root u np count interfaces bound},
    ((250, [u, np, count, count] ++ root), (1 : F)) ∈ events →
    Hash log 58 [root, interfaces] bound →
    (tables bound).numUniverses = u.val ∧ (tables bound).numParams = np.val ∧
      (tables bound).members.length = count.val
  memberAddress : ∀ {root u np count i id interfaces bound address},
    ((250, [u, np, count, count] ++ root), (1 : F)) ∈ events →
    Hash log 58 [root, interfaces] bound →
    Absorb log zero [address![54, 0, i, 0], bound] address →
    ((28, id :: address), (1 : F)) ∈ events →
    (∃ tail, ((7, id :: 4 :: u :: tail), (1 : F)) ∈ events) →
    i.val < count.val →
    ∃ m, (tables bound).members[i.val]? = some m ∧ m.former.index = d.slot id

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {log : Log}

private theorem firstCompression {r : Frame}
    (live : Judgment.Normal.Active params events blockType r)
    (logged : UnitCompressLogged log events)
    (signed : ∀ i < 8, cell params (273 + 2*i) = -cell params (272 + 2*i)) :
    (⟨ExportCore.paramDigest params 272, L.cols r.cur 119 8, L.cols r.cur 137 8⟩ : Call) ∈ log := by
  let raw := (List.range 8).map (fun i => cell params (273 + 2*i) + cell r.cur (137+i))
  have sent : ((2, ExportCore.paramDigest params 272 ++ L.cols r.cur 119 8 ++ raw), (1 : F)) ∈ events :=
    live.request (bus := 2) (message :=
      (List.range 8).map (fun i => p (272+2*i)) ++ (List.range' 119 8).map c ++
        (List.range 8).map (fun i => p (273+2*i) +ₑ c (137+i))) (by decide)
  have out := logged _ _ _ (by simp [ExportCore.paramDigest]) (by simp) (by simp [raw]) sent
  have feed : List.zipWith (· + ·) raw (ExportCore.paramDigest params 272) = L.cols r.cur 137 8 := by
    apply List.ext_getElem (by simp [raw, ExportCore.paramDigest])
    intro i hi _
    have hi' : i < 8 := by simpa [raw, ExportCore.paramDigest] using hi
    simp only [raw, ExportCore.paramDigest, L.cols, List.getElem_zipWith, List.getElem_map,
      List.getElem_range, List.getElem_range', Nat.one_mul, signed i hi']
    grind
  rwa [feed] at out

/-- A checked BlockType provider opens the actual bound former address
recorded in the batch, and selects member i of the authenticated source
group at the bound root that it publishes. -/
theorem blockType_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (logged : UnitCompressLogged log events)
    (boundSeed : (⟨zero, header 58, ExportCore.paramDigest params 272⟩ : Call) ∈ log)
    (signed : ∀ i < 8, cell params (273 + 2*i) = -cell params (272 + 2*i))
    {tables : Digest → SourceGroup} (groups : SourceGroupReads log events d tables) :
    BlockMembers events d tables := by
  intro root u np count i id width sent
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider batch checked (rows := bus249) (by simp [buses]) (by decide) sent
  have same : row = blockType := List.mem_singleton.mp among
  subst row
  have parts : L.cols r.cur 145 8 ++
      [cell r.cur 116, cell r.cur 113, cell r.cur 107, cell r.cur 110, cell r.cur 83] =
      root ++ [u, np, count, i, id] := msg
  obtain ⟨rfl, tail⟩ := List.append_inj parts (by simpa using width.symm)
  simp only [List.cons.injEq, and_true] at tail
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := tail
  have prefixReq : ((250, [cell r.cur 116, cell r.cur 113, cell r.cur 107, cell r.cur 107] ++
      L.cols r.cur 119 8), (1 : F)) ∈ events := live.request (bus := 250)
    (message := [c 116, c 113, c 107, c 107] ++ (List.range' 119 8).map c) (by decide)
  have addressReq : ((28, cell r.cur 83 :: L.cols r.cur 161 8), (1 : F)) ∈ events :=
    live.request (bus := 28) (message := c 83 :: (List.range' 161 8).map c) (by decide)
  have c1 := firstCompression live logged signed
  have c2 := logged_compressStep (gate := 59) (left := 137) (right := 129) (out := 145)
    logged live.live (live.send (by decide))
  have c3 := logged_compressStep (gate := 59) (left := 153) (right := 145) (out := 161)
    logged live.live (live.send (by decide))
  have headReq : ((2, zero ++ address![54, 0, cell r.cur 110, 0] ++ L.cols r.cur 153 8),
      (1 : F)) ∈ events :=
    live.request (bus := 2) (message := List.replicate 8 (k 0) ++
      addressExpr![k 54, k 0, c 110, k 0] ++ (List.range' 153 8).map c) (by decide)
  have c0 := logged _ _ _ (by decide) (by simp) (by simp) headReq
  have feed : List.zipWith (· + ·) (L.cols r.cur 153 8) zero = L.cols r.cur 153 8 := by
    apply List.ext_getElem (by simp [zero])
    intro j _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rw [feed] at c0
  have bound : Hash log 58 [L.cols r.cur 119 8, L.cols r.cur 129 8] (L.cols r.cur 145 8) :=
    .step boundSeed (.step c1 (.step c2 .done))
  have boundAddress : Absorb log zero [address![54, 0, cell r.cur 110, 0], L.cols r.cur 145 8]
      (L.cols r.cur 161 8) := .step c0 (.step c3 .done)
  have small := Range.lt28 (live.natBound (col := 110) (by decide))
    (live.natBound (col := 107) (by decide))
    (live.bound (s := splitAt 59 ((k (-1) +ₑ c 107) +ₑ (c 110 *ₑ k (-1))) 127)
      (by decide) live.live) (by simp only [splitAt, total]; grind)
  obtain ⟨hu, hn, hc⟩ := groups.completedPrefix prefixReq bound
  have slot := live.record (bus := 7) (start := 83) (width := 24) (by decide)
  change ((7, cell r.cur 83 :: cell r.cur 84 :: cell r.cur 85 :: _), (1 : F)) ∈ events at slot
  rw [show cell r.cur 84 = 4 from live.column (col := 84) (rhs := k 4) (by decide),
    show cell r.cur 85 = cell r.cur 116 from live.column (col := 85) (rhs := c 116) (by decide)] at slot
  exact ⟨hu, hn, hc, groups.memberAddress prefixReq bound boundAddress addressReq ⟨_, slot⟩ small.1⟩

end VLean.K.Nested.View
