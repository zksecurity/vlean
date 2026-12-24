import Proof.K.Nested.View.Rows

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families
open Judgment.Application (Store)
open Judgment.Normal (record)
open Judgment.LiteralTyping
open LevelNorm (need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "p" => Swirl.Expr.param

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem lit_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    {before : Context} {b first kind id : F}
    (history : Prefix key params pvs traces events d before first.val)
    (nat : ReadsNatPin params d before.1 events)
    (ctors : ReadsNatCtorPins params d before.1 events)
    (strings : ReadsStringPins params d before.1 events)
    (types : ReadsSlotType before.1 d traces events)
    (sent : ((248, [b, first, kind, id]), (1 : F)) ∈ events) :
    (∃ type q, q < first.val ∧ before.1.constType (d.slot id) 0 type q) ∧
      ((kind = 0 ∧ before.1.natAddress (d.slot id) = true ∧ NatSlots before.1) ∨
       (kind = 1 ∧ before.1.stringAddress (d.slot id) = some .stringType ∧ StringSlots before.1)) := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus248) (by simp [buses]) (by decide) sent
  simp only [bus248, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    simp only [litNat, litStr, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
  · have atFirst : cell r.cur 192 = cell r.cur 114 :=
      live.column (col := 192) (rhs := c 114) (by decide)
    have earlierHistory : Prefix key params pvs traces events d before (cell r.cur 192).val :=
      atFirst.symm ▸ history
    have primary := constType_of_live store live (first := 192) earlierHistory
      (slot := 90) (ty := 165) (rank := 197) (lo := 198) (arity := k 0)
      (by decide) (by decide) (by decide)
    have primaryPin : ((28, cell r.cur 90 :: ExportCore.paramDigest params 528), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 90 :: (List.range 8).map (fun j => p (528 + 2*j))) (by decide)
    have primaryRole := nat.read primaryPin primary.2
    have zero := constType_of_live store live (first := 192) earlierHistory
      (slot := 141) (ty := 183) (rank := 200) (lo := 201) (arity := k 0)
      (by decide) (by decide) (by decide)
    have zeroPin : ((28, cell r.cur 141 :: ExportCore.paramDigest params 560), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 141 :: (List.range 8).map (fun j => p (560 + 2*j))) (by decide)
    have zeroRole := ctors.zero.read zeroPin zero.2
    have succ := constType_of_live store live (first := 192) earlierHistory
      (slot := 117) (ty := 174) (rank := 203) (lo := 204) (arity := k 0)
      (by decide) (by decide) (by decide)
    have succPin : ((28, cell r.cur 117 :: ExportCore.paramDigest params 592), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 117 :: (List.range 8).map (fun j => p (592 + 2*j))) (by decide)
    have succRole := ctors.succ.read succPin succ.2
    have support : NatSlots before.1 :=
      ⟨⟨_, _, _, zeroRole, zero.2⟩, ⟨_, _, _, succRole, succ.2⟩⟩
    refine ⟨⟨_, _, atFirst ▸ primary.1, primary.2⟩, ?_⟩
    exact .inl ⟨rfl, primaryRole, support⟩
  · have atFirst : cell r.cur 288 = cell r.cur 138 :=
      live.column (col := 288) (rhs := c 138) (by decide)
    have earlierHistory : Prefix key params pvs traces events d before (cell r.cur 288).val :=
      atFirst.symm ▸ history
    have primary := constType_of_live store live (first := 288) earlierHistory
      (slot := 90) (ty := 261) (rank := 293) (lo := 294) (arity := k 0)
      (by decide) (by decide) (by decide)
    have primaryPin : ((28, cell r.cur 90 :: ExportCore.paramDigest params 688), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 90 :: (List.range 8).map (fun j => p (688 + 2*j))) (by decide)
    have primaryRole := strings.string.read primaryPin primary.2
    have zero := constType_of_live store live (first := 288) earlierHistory
      (slot := 213) (ty := 279) (rank := 296) (lo := 297) (arity := k 0)
      (by decide) (by decide) (by decide)
    have zeroPin : ((28, cell r.cur 213 :: ExportCore.paramDigest params 560), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 213 :: (List.range 8).map (fun j => p (560 + 2*j))) (by decide)
    have zeroRole := ctors.zero.read zeroPin zero.2
    have succ := constType_of_live store live (first := 288) earlierHistory
      (slot := 189) (ty := 270) (rank := 299) (lo := 300) (arity := k 0)
      (by decide) (by decide) (by decide)
    have succPin : ((28, cell r.cur 189 :: ExportCore.paramDigest params 592), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 189 :: (List.range 8).map (fun j => p (592 + 2*j))) (by decide)
    have succRole := ctors.succ.read succPin succ.2
    have ofList := constType_of_live store live (first := 288) earlierHistory
      (slot := 237) (ty := 240) (rank := 302) (lo := 303) (arity := k 0)
      (by decide) (by decide) (by decide)
    have ofListPin : ((28, cell r.cur 237 :: ExportCore.paramDigest params 720), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 237 :: (List.range 8).map (fun j => p (720 + 2*j))) (by decide)
    have ofListRole := strings.ofList.read ofListPin ofList.2
    have ofListSlot := live.record (bus := 7) (start := 237) (width := 24) (by decide)
    change ((7, cell r.cur 237 :: cell r.cur 238 :: cell r.cur 239 :: cell r.cur 240 :: _),
      (1 : F)) ∈ events at ofListSlot
    have ofListType := types ofListSlot ofList.2
    have listNil := constType_of_live store live (first := 288) earlierHistory
      (slot := 165) (ty := 168) (rank := 305) (lo := 306) (arity := k 1)
      (by decide) (by decide) (by decide)
    have listNilPin : ((28, cell r.cur 165 :: ExportCore.paramDigest params 816), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 165 :: (List.range 8).map (fun j => p (816 + 2*j))) (by decide)
    have listNilRole := strings.listNil.read listNilPin listNil.2
    have listNilSlot := live.record (bus := 7) (start := 165) (width := 24) (by decide)
    change ((7, cell r.cur 165 :: cell r.cur 166 :: cell r.cur 167 :: cell r.cur 168 :: _),
      (1 : F)) ∈ events at listNilSlot
    have listNilType := types listNilSlot listNil.2
    have listCons := constType_of_live store live (first := 288) earlierHistory
      (slot := 141) (ty := 144) (rank := 308) (lo := 309) (arity := k 1)
      (by decide) (by decide) (by decide)
    have listConsPin : ((28, cell r.cur 141 :: ExportCore.paramDigest params 848), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 141 :: (List.range 8).map (fun j => p (848 + 2*j))) (by decide)
    have listConsRole := strings.listCons.read listConsPin listCons.2
    have listConsSlot := live.record (bus := 7) (start := 141) (width := 24) (by decide)
    change ((7, cell r.cur 141 :: cell r.cur 142 :: cell r.cur 143 :: cell r.cur 144 :: _),
      (1 : F)) ∈ events at listConsSlot
    have listConsType := types listConsSlot listCons.2
    have charOfNat := constType_of_live store live (first := 288) earlierHistory
      (slot := 114) (ty := 117) (rank := 311) (lo := 312) (arity := k 0)
      (by decide) (by decide) (by decide)
    have charOfNatPin : ((28, cell r.cur 114 :: ExportCore.paramDigest params 784), (1 : F)) ∈ events :=
      live.request (bus := 28) (message := c 114 :: (List.range 8).map (fun j => p (784 + 2*j))) (by decide)
    have charOfNatRole := strings.charOfNat.read charOfNatPin charOfNat.2
    have charOfNatSlot := live.record (bus := 7) (start := 114) (width := 24) (by decide)
    change ((7, cell r.cur 114 :: cell r.cur 115 :: cell r.cur 116 :: cell r.cur 117 :: _),
      (1 : F)) ∈ events at charOfNatSlot
    have charOfNatType := types charOfNatSlot charOfNat.2
    have support : NatSlots before.1 :=
      ⟨⟨_, _, _, zeroRole, zero.2⟩, ⟨_, _, _, succRole, succ.2⟩⟩
    refine ⟨⟨_, _, atFirst ▸ primary.1, primary.2⟩, ?_⟩
    exact .inr ⟨rfl, primaryRole, support,
      ⟨_, _, ofListRole, ofListType ▸ ofList.2⟩,
      ⟨_, _, listNilRole, listNilType ▸ listNil.2⟩,
      ⟨_, _, listConsRole, listConsType ▸ listCons.2⟩,
      ⟨_, _, charOfNatRole, charOfNatType ▸ charOfNat.2⟩⟩

end VLean.K.Nested.View
