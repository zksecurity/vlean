import Proof.K.Family.Constructors.Header
import Proof.K.ExportCore.Setup

/-! The declared name of the recursor. Both header rows of a direct block ask
for the compression that appends the string component `rec` to the name of the
former, and equate its result with the name in the slot of the recursor. The
meaning of that compression belongs to the name commitments. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions
open LevelNorm (eq need)
open Judgment.Normal (provider_of_request)
open ExportCore (paramDigest)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- The compression of the header at parameter 192 with the name at column 16.
Its result is at column `out`. The message carries the result with the first
operand subtracted, from the negated copies of the header at parameter 193. -/
def appendRec (sel out : Nat) : Interaction :=
  need sel 2 ((List.range 8).map (fun i => .param (192+2*i)) ++ (List.range 8).map (fun i => c (16+i)) ++
    (List.range 8).map (fun i => .param (193+2*i) +ₑ c (out+i)))

def nameRow (m : LevelNorm.Member) (out : Nat) : LevelNorm.Member :=
  { m with
    zeros := (List.range 8).map fun i => eq m.selector (56+i) (c (out+i))
    reads := [slot m.selector 8 9, slot m.selector 48 49, appendRec m.selector out]
    splits := [] }

def nameMembers : List LevelNorm.Member := [nameRow admDirect 155, nameRow admProp 157]

def checkRecName (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 52 nameMembers

/-- The unit request that names `out` as the extension of `name` by `rec`. -/
def AppendsRec (params : Array F) (events : List Event) (name out : List F) : Prop :=
  ((2, paramDigest params 192 ++ name ++ List.zipWith (· + ·) (paramDigest params 193) out), (1 : F)) ∈ events

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {K : Key} {q first nu ty recTy : F} {name recName : List F} {large : Bool} {u : Level}

theorem appendsRec_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkRecName key = true)
    (H : Header traces events d K q first nu ty recTy name recName large u) {rest : List F}
    (sent : ((52, K.fields ++ rest), (1 : F)) ∈ events) : AppendsRec params events name recName := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request set.store.batch checked (by decide : 52 ≠ 2) sent
  obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
  obtain ⟨_, recSlot, _⟩ := H.recursor
  simp only [nameMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    simp only [nameRow, admDirect, admProp, List.map_cons, total, Key.fields, List.cons_append,
      List.nil_append, List.cons.injEq] at message <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := message
  all_goals
    have names := ((slot_of_live live (id := 8) (start := 9) (by decide)).agree set.store
      H.former).2.2.2.2.2
    have recNames := ((slot_of_live live (id := 48) (start := 49) (by decide)).agree set.store
      recSlot).2.2.2.2.2
    rw [← names, ← recNames]
  · have out (i : Nat) (hi : i < 8) : cell r.cur (56+i) = cell r.cur (155+i) :=
      live.column (rhs := c (155+i)) (List.mem_map_of_mem (List.mem_range.mpr hi))
    have sent := live.request (bus := 2) (message := (appendRec 1 155).message)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    have o0 := out 0 (by decide); have o1 := out 1 (by decide); have o2 := out 2 (by decide)
    have o3 := out 3 (by decide); have o4 := out 4 (by decide); have o5 := out 5 (by decide)
    have o6 := out 6 (by decide); have o7 := out 7 (by decide)
    simp only [Nat.reduceAdd] at o0 o1 o2 o3 o4 o5 o6 o7
    simpa [AppendsRec, appendRec, need, paramDigest, L.cols, List.range_succ, total, List.range',
      o0, o1, o2, o3, o4, o5, o6, o7] using sent
  · have out (i : Nat) (hi : i < 8) : cell r.cur (56+i) = cell r.cur (157+i) :=
      live.column (rhs := c (157+i)) (List.mem_map_of_mem (List.mem_range.mpr hi))
    have sent := live.request (bus := 2) (message := (appendRec 2 157).message)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    have o0 := out 0 (by decide); have o1 := out 1 (by decide); have o2 := out 2 (by decide)
    have o3 := out 3 (by decide); have o4 := out 4 (by decide); have o5 := out 5 (by decide)
    have o6 := out 6 (by decide); have o7 := out 7 (by decide)
    simp only [Nat.reduceAdd] at o0 o1 o2 o3 o4 o5 o6 o7
    simpa [AppendsRec, appendRec, need, paramDigest, L.cols, List.range_succ, total, List.range',
      o0, o1, o2, o3, o4, o5, o6, o7] using sent

end VLean.K.Family.Constructors
