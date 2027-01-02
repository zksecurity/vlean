import Proof.J0.AddressHeader
import Proof.K.Nested.View.Setup
import Proof.K.Nested.Formation.SourceGroup.Root

/-! What a block type row opens.

The only reader of a completed prefix is the block type row of the View,
selector 59 of AIR 239. For its request `(bound, u, np, count, i, id)` on bus
249 the row opens `bound` as the bound root over a structural root and an
interface root. It asks for the completed prefix at that structural root, opens
the address of the slot `id` as the address of the former at position `i` under
the same bound root, reads the slot as an inductive type with `u` universes,
and checks `i < count`. These are the premises of `View.SourceGroupReads`,
stated here for a request. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SourceGroup
open Swirl J0 Expressions
open View (blockType blockMessage viewProvider bus249 buses splitAt)
open GroupedExport (logged_compressStep)
open private firstCompression from Proof.K.Nested.View.BlockType

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `address` is the address of the former at position `i` of a block: it
hashes the address header with role 0 and index `i`, and the bound root of the
structural root `root` and the interface root `interfaces`. -/
def MemberAddress (log : Log) (root interfaces : Digest) (i : F) (address : Digest) : Prop :=
  ∃ bound, Hash log 58 [root, interfaces] bound ∧
    Absorb log zero [address![54, 0, i, 0], bound] address

/-- The facts behind one request for a block type at the bound root `bound`.
One structural root and one interface root serve the bound root, the completed
prefix and the member address. -/
structure RowOpens (log : Log) (events : List Event) (bound : Digest) (u np count i id : F) :
    Prop where
  opened : ∃ root interfaces address, Hash log 58 [root, interfaces] bound ∧
    ((250, [u, np, count, count] ++ root), (1 : F)) ∈ events ∧
    MemberAddress log root interfaces i address ∧ ((28, id :: address), (1 : F)) ∈ events
  slot : ∃ tail, ((7, id :: 4 :: u :: tail), (1 : F)) ∈ events
  below : i.val < count.val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}

theorem blockType_opens (batch : Batch key params pvs heights traces events)
    (checked : View.checkInventory key = true) (logged : UnitCompressLogged log events)
    (boundSeed : (⟨zero, header 58, ExportCore.paramDigest params 272⟩ : Call) ∈ log)
    (signed : ∀ i < 8, cell params (273 + 2*i) = -cell params (272 + 2*i))
    {bound : Digest} {u np count i id : F} (width : bound.length = 8)
    (sent : ((249, blockMessage bound u np count i id), (1 : F)) ∈ events) :
    RowOpens log events bound u np count i id := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider batch checked (rows := bus249) (by simp [buses]) (by decide) sent
  have same : row = blockType := List.mem_singleton.mp among
  subst row
  have parts : L.cols r.cur 145 8 ++
      [cell r.cur 116, cell r.cur 113, cell r.cur 107, cell r.cur 110, cell r.cur 83] =
      bound ++ [u, np, count, i, id] := msg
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
  have slot := live.record (bus := 7) (start := 83) (width := 24) (by decide)
  change ((7, cell r.cur 83 :: cell r.cur 84 :: cell r.cur 85 :: _), (1 : F)) ∈ events at slot
  rw [show cell r.cur 84 = 4 from live.column (col := 84) (rhs := k 4) (by decide),
    show cell r.cur 85 = cell r.cur 116 from live.column (col := 85) (rhs := c 116) (by decide)] at slot
  exact ⟨⟨_, _, _, bound, prefixReq, ⟨_, bound, boundAddress⟩, addressReq⟩, ⟨_, slot⟩, small.1⟩

set_option maxRecDepth 20000 in
/-- The same with the setup constants of the bound root read from the replay. -/
theorem blockType_opens_of_replay {arena : Nat → Vector F 8}
    (batch : Batch key params pvs heights traces events)
    (checked : View.checkInventory key = true)
    (replay : ExportCore.SetupReplay arena params log) (logged : UnitCompressLogged log events)
    {bound : Digest} {u np count i id : F} (width : bound.length = 8)
    (sent : ((249, blockMessage bound u np count i id), (1 : F)) ∈ events) :
    RowOpens log events bound u np count i id :=
  blockType_opens batch checked logged (View.blockInterfaceSeed_of_replay replay)
    (fun _ small => View.negativeParam_of_replay replay
      (show SetupData.roots[17]? = some 477 from rfl) small) width sent

end VLean.K.Nested.Formation.SourceGroup
