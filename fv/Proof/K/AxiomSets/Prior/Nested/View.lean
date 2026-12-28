import Proof.K.AxiomSets.Prior.Nested.Infer
import Proof.K.AxiomSets.Prior.Direct.Field

/-! The slots that the view of a nested certificate provides. A source row
reads the type of its slot below the first rank of the certificate, so this
slot is complete before the block begins. A block row reads a member, a
constructor or a recursor of the header tables, and its slot is a constant of
the public block. There is no other row on bus 240. -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace VLean.K.AxiomSets.Prior.Nested
open Swirl Expressions Core.Families Core.Families.Nested
open Judgment.Application (Store)
open Judgment.Normal (Active)
open K.Nested
open K.Nested.Header (Row Recovers hdr)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The slot has a record with final rank below the last rank of the
certificate at the header row `r`, or it is a constant of its block. -/
def Known {key : OracleCircuit} {params : Array F} {log : J0.Log} (b : History.Batch key params log)
    (ids : History.Assignment) (H : Header.Tables) (r : Frame) (i : Nat) : Prop :=
  Prior b ids (cell r.cur 167).val i ∨ ∃ x ∈ (b.nestedBlock ids H r).constants, x.index = i

/-! ## The constants of the block -/

section Block
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {H : Header.Tables} (names : Nat → ConLeche.Name) (isK : Nat → Bool)

/-- The slot of each entry of the header tables is a constant of the block. -/
theorem constant_of_entry (store : Store key params pvs heights traces events d)
    (checked : Header.checkInventory key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (row : Row key params pvs traces events hdr j r)
    (base : Recovers key params pvs traces events r H) {role i n kind id arity type : F}
    (entry : Publication.Entry r H role i n kind id arity type) :
    ∃ x ∈ (H.publicBlock d traces r names isK).constants, x.index = d.slot id := by
  have le := Publication.members_le row base
  have original {e : Core.Families.Entry} (mem : e ∈ (H.publicBlock d traces r names isK).original.entries) :
      e.constant ∈ (H.publicBlock d traces r names isK).constants :=
    List.mem_append_left _ (List.mem_map_of_mem mem)
  have member {t : Nat} {x : Header.MemData} (at_ : H.members[t]? = some x) : ∃ y,
      H.recs[t]? = some y ∧ (Header.memberOf d traces names isK x y, t) ∈
        (H.publicBlock d traces r names isK).original.members.zipIdx := by
    have inside : t < H.recs.length := (List.getElem?_eq_some_iff.mp at_).1.trans_le le
    refine ⟨_, List.getElem?_eq_getElem inside, List.mem_zipIdx_iff_getElem?.mpr ?_⟩
    simp only [Header.Tables.publicBlock, List.getElem?_zipWith_eq_some]
    exact ⟨_, _, at_, List.getElem?_eq_getElem inside, rfl⟩
  cases entry with
  | former at_ =>
    obtain ⟨y, _, listed⟩ := member at_
    exact ⟨_, original (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem listed))), rfl⟩
  | @ctor _ _ x z at_ ctorAt =>
    obtain ⟨y, recAt, listed⟩ := member at_
    obtain ⟨_, mAt, _, count⟩ := (Header.rec_facts store checked get reader row base recAt).original
      (base.members_length ▸ (List.getElem?_eq_some_iff.mp at_).1)
    obtain rfl := Option.some.inj (at_.symm.trans mAt)
    have inside : n.val < y.rules.length := count ▸ (List.getElem?_eq_some_iff.mp ctorAt).1
    have nth : (Header.constructorOf d traces names z y.rules[n.val], n.val) ∈
        (Header.memberOf d traces names isK x y).ctors.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp only [Header.memberOf, List.getElem?_zipWith_eq_some]
      exact ⟨_, _, ctorAt, List.getElem?_eq_getElem inside, rfl⟩
    exact ⟨_, original (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, listed, List.mem_map_of_mem nth⟩))), rfl⟩
  | @recursor _ y at_ =>
    by_cases inside : i.val < H.members.length
    · obtain ⟨y', recAt, listed⟩ := member (List.getElem?_eq_getElem inside)
      obtain rfl := Option.some.inj (at_.symm.trans recAt)
      exact ⟨_, original (List.mem_append_right _
        (List.mem_map_of_mem listed)), rfl⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem
        (List.mem_of_getElem? (i := i.val - H.members.length) (a := y) ?_))), rfl⟩
      rw [List.getElem?_drop, Nat.add_sub_cancel' (Nat.le_of_not_lt inside)]
      exact at_

/-- Each constant of the block is an entry of the header tables. -/
theorem entry_of_constant (base : Recovers key params pvs traces events r H)
    {x : Constant} (mem : x ∈ (H.publicBlock d traces r names isK).constants) :
    ∃ role i n kind id arity type : F, Publication.Entry r H role i n kind id arity type ∧
      x.type = readExpr d traces type := by
  have member {t : Nat} {m : Member}
      (at_ : (H.publicBlock d traces r names isK).original.members[t]? = some m) :
      ∃ x y, H.members[(ofNat t).val]? = some x ∧ H.recs[(ofNat t).val]? = some y ∧
        m = Header.memberOf d traces names isK x y := by
    simp only [Header.Tables.publicBlock, List.getElem?_zipWith_eq_some] at at_
    obtain ⟨x, y, memAt, recAt, rfl⟩ := at_
    have index : (ofNat t).val = t := Header.val_ofNat (i := cell r.cur 99) (by
      rw [← base.members_length]
      exact (List.getElem?_eq_some_iff.mp memAt).1)
    exact ⟨x, y, by rwa [index], by rwa [index], rfl⟩
  rcases List.mem_append.mp mem with own | aux
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp own
    rcases List.mem_append.mp he with others | recursor
    · rcases List.mem_append.mp others with former | ctor
      · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp former
        obtain ⟨x, y, memAt, _, rfl⟩ := member (List.mem_zipIdx_iff_getElem?.mp listed)
        exact ⟨_, _, _, _, _, _, _, .former memAt, rfl⟩
      · obtain ⟨⟨m, i⟩, listed, inside⟩ := List.mem_flatMap.mp ctor
        obtain ⟨⟨z, n⟩, nth, rfl⟩ := List.mem_map.mp inside
        obtain ⟨x, y, memAt, _, rfl⟩ := member (List.mem_zipIdx_iff_getElem?.mp listed)
        have at_ := List.mem_zipIdx_iff_getElem?.mp nth
        simp only [Header.memberOf, List.getElem?_zipWith_eq_some] at at_
        obtain ⟨z, _, ctorAt, _, rfl⟩ := at_
        obtain ⟨count, len, _⟩ := (base.members memAt).row
        have index : (ofNat n).val = n := Header.val_ofNat (i := count) (by
          rw [len]
          exact (List.getElem?_eq_some_iff.mp ctorAt).1)
        exact ⟨_, _, _, _, _, _, _, .ctor (n := ofNat n) memAt (by rwa [index]), rfl⟩
    · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp recursor
      obtain ⟨x, y, _, recAt, rfl⟩ := member (List.mem_zipIdx_iff_getElem?.mp listed)
      exact ⟨_, _, _, _, _, _, _, .recursor recAt, rfl⟩
  · simp only [Header.Tables.publicBlock, List.mem_map] at aux
    obtain ⟨_, ⟨y, inside, rfl⟩, rfl⟩ := aux
    obtain ⟨i, recAt⟩ := List.getElem?_of_mem (List.mem_of_mem_drop inside)
    have index : (ofNat i).val = i := Header.val_ofNat (i := cell r.cur 124) (by
      rw [← base.recs_length]
      exact (List.getElem?_eq_some_iff.mp recAt).1)
    exact ⟨_, _, _, _, _, _, _, .recursor (i := ofNat i) (by rwa [index]), rfl⟩

end Block

/-! ## The rows on bus 240 -/

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {ids : History.Assignment} {r : Frame} {j : Nat} {H : Header.Tables}

/-- **The view of a certificate.** Its slots are complete before the last rank
of the certificate, or they are constants of the block. -/
theorem known_of_viewed (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key)
    (row : Row key params b.w.publicValues b.w.traces b.events hdr j r)
    (base : Recovers key params b.w.publicValues b.w.traces b.events r H)
    (certified : Publication.Certified b.events r) {i : Nat}
    (viewed : Viewed b.events (b.localReader ids) (cell r.cur 56) (cell r.cur 80) i) :
    Known b ids H r i := by
  have inv := layout.judgments
  have facts := b.store ids layout setup
  have store : Store key params b.w.publicValues b.w.heights b.w.traces b.events (b.localReader ids) :=
    ⟨b.evaluated, inv.expressions, inv.arrays, facts.agrees⟩
  have header := Publication.header_checked checks.parents.publication
  have order := (Spans.staged_bounds b.evaluated checks.nested.members.spans certified.span).2.1
  -- A type read by a source row ends before the first rank.
  have source {m : LevelNorm.Member} {f : Frame} (live : Active params b.events m f)
      {slot ty rank col lo : Nat} {arity : Swirl.Expr}
      (sent : LevelNorm.need m.selector 24 [c slot, arity, c ty, c rank] ∈ m.reads)
      (gap : View.splitAt m.selector ((k (-1) +ₑ c col) +ₑ (c rank *ₑ k (-1))) lo ∈ m.splits)
      (first : cell f.cur col = cell r.cur 80) :
      Known b ids H r ((b.localReader ids).slot (cell f.cur slot)) := by
    have request := live.request sent
    simp only [List.map_cons, List.map_nil, total] at request
    obtain ⟨bound, provider⟩ := Judgment.Constants.declaration_rank b.evaluated
      (Bool.and_eq_true_iff.mp inv.constants).2 request
    have below := View.earlier live gap bound
    simp only [total, first] at below
    obtain ⟨kind, value, hasValue, ax, last, tail, record, available⟩ :=
      Slot.type_of_provider b.evaluated inv.declarations.types provider
    exact .inl ⟨_, kind, _, _, value, hasValue, ax, last, tail, rfl, record,
      (last_lt_of_span checks.nested.members certified.span available below).trans order⟩
  have entry {role i n kind id arity type : F} (listed : Publication.Entry r H role i n kind id arity type) :
      Known b ids H r ((b.localReader ids).slot id) :=
    .inr (constant_of_entry ids.name (fun _ => false) store header inv.get facts.levels row base listed)
  obtain ⟨lvl, slot, arity, ty, sent, rfl⟩ := viewed
  obtain ⟨m, among, f, live, message⟩ :=
    View.viewProvider b.evaluated checks.nested.certificate.formation.members.typing.view
      (rows := View.bus240) (by simp [View.buses]) (by decide) sent
  simp only [View.bus240, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [View.srcThm, View.srcIndAny, View.srcCtorAny, View.srcAliasAny, View.srcDefnAny,
      View.blkFormer, View.blkCtor, View.genRec, View.member, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at message
    obtain ⟨block, first, _, rfl, _, _⟩ := message
  · exact source live (slot := 90) (ty := 117) (rank := 134) (col := 129) (lo := 135) (arity := c 126)
      (by decide) (by decide) ((live.column (col := 129) (rhs := c 114) (by decide)).trans first)
  · exact source live (slot := 97) (ty := 149) (rank := 174) (col := 161) (lo := 175) (arity := c 158)
      (by decide) (by decide) ((live.column (col := 161) (rhs := c 131) (by decide)).trans first)
  · exact source live (slot := 126) (ty := 156) (rank := 181) (col := 168) (lo := 182) (arity := c 165)
      (by decide) (by decide) ((live.column (col := 168) (rhs := c 93) (by decide)).trans first)
  · exact source live (slot := 90) (ty := 130) (rank := 177) (col := 172) (lo := 178) (arity := k 0)
      (by decide) (by decide) ((live.column (col := 172) (rhs := c 114) (by decide)).trans first)
  · exact source live (slot := 90) (ty := 117) (rank := 143) (col := 138) (lo := 144) (arity := c 126)
      (by decide) (by decide) ((live.column (col := 138) (rhs := c 114) (by decide)).trans first)
  · have read := live.request (bus := 226)
      (message := [c 83, c 90, c 175, c 144, c 111, c 108, c 178, c 187]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first] at read
    obtain ⟨x, at_, same, _⟩ := base.member_read b.evaluated header row read
    exact same ▸ entry (.former at_)
  · have read := live.request (bus := 227)
      (message := [c 83, c 90, c 175, c 96, c 144, c 111, c 178, c 187]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first] at read
    obtain ⟨x, y, at_, ctorAt, same, _⟩ := base.ctor_read b.evaluated header row read
    exact same ▸ entry (.ctor at_ ctorAt)
  · have read := live.request (bus := 228)
      (message := [c 83, c 93, c 150, c 159, c 120, c 190, c 132, c 193, c 90, c 96]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first] at read
    obtain ⟨x, at_, same, _⟩ := base.rec_read b.evaluated header row read
    exact same ▸ entry (.recursor at_)

end VLean.K.AxiomSets.Prior.Nested
