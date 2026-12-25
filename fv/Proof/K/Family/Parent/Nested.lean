import Proof.K.Family.Parent.Address
import Proof.K.Family.Parent.BlockDigest
import Proof.K.Nested.Publication

/-! The parent of a constructor of a nested block.

A constructor's row and the row of its inductive type publish entries of the
same header tables. Each row requests the root of the block on its own. The
root opens to the names and to the relative type digests of the tables. A slot
has one name and bus 55 gives one digest for each type, so both rows have the
same root. -/

set_option autoImplicit false
namespace VLean.K.Family.Parent
open Swirl J0 Expressions ExportCore
open Judgment.Normal (Active)
open Slot.CtorPositions (absorb_functional)
open Nested.Publication
open Nested.Header (Row hdr Recovers Tables MemData CtorData tables_of_read ofNat_val)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r ra : Frame} {arena : Nat → Vector F 8}

private theorem forall₂_unique {α β γ : Type} {R : α → β → Prop} {f : β → γ}
    (single : ∀ {x y y'}, R x y → R x y' → f y = f y') {xs : List α} {ys ys' : List β}
    (left : List.Forall₂ R xs ys) (right : List.Forall₂ R xs ys') : ys.map f = ys'.map f := by
  induction left generalizing ys' with
  | nil => cases right; rfl
  | cons head _ ih =>
    cases right with
    | cons head' tail' => rw [List.map_cons, List.map_cons, single head head', ih tail']

private theorem entry_ctor {T : Tables} {i n kind slot arity type : F}
    (h : Nested.Publication.Entry r T 1 i n kind slot arity type) : kind = 5 ∧ ∃ x, T.members[i.val]? = some x := by
  generalize role : (1 : F) = one at h
  cases h with
  | former | recursor => exact absurd role (by decide)
  | ctor at_ _ => exact ⟨rfl, _, at_⟩

private theorem entry_former {T : Tables} {i n kind slot arity type : F}
    (h : Nested.Publication.Entry r T 0 i n kind slot arity type) : kind = 4 := by
  generalize role : (0 : F) = zero at h
  cases h with
  | ctor | recursor => exact absurd role (by decide)
  | former => rfl

/-! ## The calls with full blocks

The hypotheses on the log hold for its calls whose blocks have eight elements.
In this part of the log the length of an absorbed name is known. -/

private def sized (log : Log) : Log := log.filter fun call => decide (call.right.length = 8)

private theorem sized_subset {call : Call} (mem : call ∈ sized log) : call ∈ log := List.mem_of_mem_filter mem

private theorem sized_logged (compress : UnitCompressLogged log events) : UnitCompressLogged (sized log) events :=
  fun a b raw ha hb hraw sent => List.mem_filter.mpr ⟨compress a b raw ha hb hraw sent, decide_eq_true hb⟩

private theorem sized_replay (replay : SetupReplay arena params log) : SetupReplay arena params (sized log) :=
  ⟨replay.literal, fun i left right at_ => List.mem_filter.mpr ⟨replay.step i left right at_, by simp⟩, replay.root⟩

private theorem absorb_full {start out : Digest} {bs : List Digest} (h : Absorb (sized log) start bs out) :
    Absorb log start bs out ∧ ∀ d ∈ bs, d.length = 8 := by
  induction h with
  | done => exact ⟨.done, by simp⟩
  | step call _ ih =>
    refine ⟨.step (sized_subset call) ih.1, fun d mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact of_decide_eq_true (List.mem_filter.mp call).2
    · exact ih.2 d mem

/-! ## The root of the block -/

section
variable (batch : Batch key params pvs heights traces events)
  (relative : BlockDigest.checkInventory key = true) (inv : Judgment.Inventory key)
  (replay : SetupReplay arena params log) (functional : Functional log)
  (compress : UnitCompressLogged log events)
include batch relative inv replay functional compress

private theorem blocks_unique {b kind slot type : F} {e e' : Commit} (len : e.name.length = 8)
    (len' : e'.name.length = 8) (left : Commits events b kind slot type e)
    (right : Commits events b kind slot type e') : e.blocks = e'.blocks := by
  obtain ⟨_, _, _, _, _, _, record⟩ := left.record
  obtain ⟨_, _, _, _, _, _, record'⟩ := right.record
  have same := record_agree batch (by decide) record record'
  simp only [List.cons.injEq] at same
  have names := (List.append_inj same.2.2.2.2.2.2.2 (len.trans len'.symm)).1
  have types := BlockDigest.block_unique batch relative inv replay functional compress left.relative right.relative
  rw [Commit.blocks, Commit.blocks, names, types]

private theorem member_unique {b : F} {x : MemData} {state state' : Digest × F}
    (left : MemberOpens (sized log) events b x state) (right : MemberOpens (sized log) events b x state') :
    state.1 = state'.1 := by
  obtain ⟨e, es, own, ctors, opened, _⟩ := left
  obtain ⟨e', es', own', ctors', opened', _⟩ := right
  obtain ⟨opened, full⟩ := absorb_full opened
  obtain ⟨opened', full'⟩ := absorb_full opened'
  have name {e : Commit} {es : List Commit} {head : Digest}
      (full : ∀ d ∈ head :: es.flatMap Commit.blocks, d.length = 8) (mem : e ∈ es) : e.name.length = 8 :=
    full _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, mem, List.mem_cons_self⟩))
  have blocks : ∀ {xs : List CtorData} {es es' : List Commit},
      List.Forall₂ (fun (y : CtorData) => Commits events b 5 y.slot y.type) xs es →
      List.Forall₂ (fun (y : CtorData) => Commits events b 5 y.slot y.type) xs es' →
      (∀ e ∈ es, e.name.length = 8) → (∀ e ∈ es', e.name.length = 8) →
      es.flatMap Commit.blocks = es'.flatMap Commit.blocks := by
    intro xs es es' left
    induction left generalizing es' with
    | nil => intro right; cases right; intros; rfl
    | cons head _ ih =>
      intro right
      cases right with
      | cons head' tail' =>
        intro all all'
        rw [List.flatMap_cons, List.flatMap_cons,
          blocks_unique batch relative inv replay functional compress (all _ List.mem_cons_self)
            (all' _ List.mem_cons_self) head head',
          ih tail' (fun e mem => all e (List.mem_cons_of_mem _ mem))
            (fun e mem => all' e (List.mem_cons_of_mem _ mem))]
  have first := blocks_unique batch relative inv replay functional compress (name full List.mem_cons_self)
    (name full' List.mem_cons_self) own own'
  have rest := blocks ctors ctors' (fun e mem => name full (List.mem_cons_of_mem _ mem))
    (fun e mem => name full' (List.mem_cons_of_mem _ mem))
  rw [List.flatMap_cons, first, rest, ← List.flatMap_cons] at opened
  exact absorb_functional functional opened opened'

/-- The tables of a header determine the root of the block. -/
private theorem root_unique {T : Tables} {root root' : Digest} {axioms axioms' : F}
    (left : RootOpens (sized log) events r T root axioms) (right : RootOpens (sized log) events r T root' axioms') :
    root = root' := by
  obtain ⟨states, members, opened, _⟩ := left
  obtain ⟨states', members', opened', _⟩ := right
  have same : states.map Prod.fst = states'.map Prod.fst :=
    forall₂_unique (R := MemberOpens (sized log) events (cell r.cur 56))
      (member_unique batch relative inv replay functional compress) members members'
  rw [same] at opened
  exact absorb_functional functional (absorb_full opened).1 (absorb_full opened').1

/-- The constructor of a nested block. -/
theorem nested_parent (checked : Nested.Publication.checkInventory key = true)
    (interface : checkInterface key = true) (live : Active params events publishCtor ra) :
    ∃ p, Paired log traces events (cell ra.cur 74) p (cell ra.cur 258) := by
  have header := header_checked checked
  obtain ⟨j, r, T, row, block, first, tables, _⟩ := tables_of_read batch header (live.request (bus := 222)
    (message := [c 67, c 116, c 179, c 173, c 158, c 140, c 137, c 161, c 143, c 167, c 146, c 155, c 164, c 170,
      c 236, c 251, c 131, c 239]) (List.mem_append_left _ (by decide)))
  obtain ⟨own, rank⟩ := original_ctor batch checked (sized_logged compress) (sized_replay replay) row tables live
    block.symm first.symm
  have entry := own.entry
  obtain ⟨_, _, _, _, at_, record, _⟩ := entry
  obtain ⟨rfl, _, at_⟩ := entry_ctor at_
  obtain ⟨rp, start⟩ := recursor_rows batch checked row tables
    (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 (members_le row tables))
  rw [ofNat_val] at start
  rcases start with ⟨parent, block', first', index⟩ | ⟨aux, block', first', index⟩
  · have former := original_former batch checked (sized_logged compress) (sized_replay replay) row tables
      inv.arrays inv.get parent block' first'
    obtain ⟨_, _, _, _, at', record', _⟩ := former.entry
    obtain rfl := entry_former at'
    obtain ⟨_, _, _, slot⟩ := slot_at live (start := 74) (List.mem_append_left _ (by decide))
    obtain ⟨_, _, _, slot'⟩ := slot_at parent (start := 74) (List.mem_append_left _ (by decide))
    have address : Address.read traces (cell ra.cur 74) = rowDigest ra 90 := by
      rw [Address.read_slot batch slot]; simp [rowDigest, List.range_succ]
    have address' : Address.read traces (cell rp.cur 74) = rowDigest rp 90 := by
      rw [Address.read_slot batch slot']; simp [rowDigest, List.range_succ]
    obtain ⟨root, _, opened, interfaces, bound, sent, payload, opens⟩ := own.opens
    obtain ⟨root', _, opened', interfaces', bound', sent', payload', opens'⟩ := former.opens
    obtain rfl := root_unique batch relative inv replay functional compress opened opened'
    obtain rfl := interface_unique batch interface header sent sent'
    obtain rfl := absorb_functional functional (absorb_full payload).1 (absorb_full payload').1
    obtain ⟨_, _, _, record⟩ := record
    obtain ⟨_, _, _, record'⟩ := record'
    refine ⟨cell rp.cur 74, ⟨_, _, _, _, _, _, rank ▸ record'⟩, ⟨_, _, _, _, _, _, rank ▸ record⟩, ?_⟩
    rw [index] at opens'
    exact ⟨cell ra.cur 128, cell ra.cur 134, bound, address' ▸ (absorb_full opens').1,
      address ▸ (absorb_full opens).1⟩
  · have above := (auxiliary_recursor batch checked (sized_logged compress) (sized_replay replay) row tables
      aux block' first').2.2
    have below := (List.getElem?_eq_some_iff.mp at_).1
    rw [index] at above
    omega

end

end VLean.K.Family.Parent
