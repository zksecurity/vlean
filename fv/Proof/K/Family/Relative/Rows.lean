import Proof.K.Family.Relative.Inventory
import Proof.K.Family.RuleFields.Chain
import Proof.K.Family.Parent.ExprDigest

/-! What a request on bus 136 hashes.

A provider row gives one constructor of the term store. It requests the digests
of the children on bus 136 at its own rank, and it reads each reference as the
rule rows of the interface do: `RuleFields.Reference` is the same relation. -/

set_option autoImplicit false
namespace VLean.K.Family.Relative
open Swirl J0 Expressions ExportCore
open LevelNorm (Member on eq need)
open Judgment.Normal (Active provider_of_request)
open Nested.Publication (digest digest_total headerCall opened logged_header)
open Family.Direct (setupStep shifted Header open_setup)
open Slot.FamilyIds (absorb absorbed same)
open RuleFields (Reference)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {arena : Nat → Vector F 8} {r : Frame} {m : Member}

/-- The hash and the requests behind the digest `d` of the term `id` with this
record, at the rank `q`. -/
inductive Form (traces : List (Option Trace)) (events : List Event) (log : Log) (q id : F) (d : Digest) :
    (tag x y z : F) → Prop
  | leaf {tag x y z : F} : tag ∈ ([0, 2, 9, 10] : List F) → ((29, id :: d), (1 : F)) ∈ events →
      Form traces events log q id d tag x y z
  | const {x y z : F} {ref levels : Digest} : Reference traces events log q x ref →
      ((31, y :: levels), (1 : F)) ∈ events → Hash log 18 [ref, levels] d →
      Form traces events log q id d 3 x y z
  | binary {tag x y z : F} {left right : Digest} : tag ∈ ([4, 5, 6] : List F) →
      ((136, q :: x :: left), (1 : F)) ∈ events → ((136, q :: y :: right), (1 : F)) ∈ events →
      Hash log (15 + tag) [left, right] d → Form traces events log q id d tag x y z
  | letE {x y z : F} {type value body : Digest} : ((136, q :: x :: type), (1 : F)) ∈ events →
      ((136, q :: y :: value), (1 : F)) ∈ events → ((136, q :: z :: body), (1 : F)) ∈ events →
      Hash log 22 [type, value, body] d → Form traces events log q id d 7 x y z
  | proj {x y z : F} {ref target : Digest} : Reference traces events log q x ref →
      ((136, q :: z :: target), (1 : F)) ∈ events →
      Absorb log zero [23 :: y :: List.replicate 6 0, ref, target] d →
      Form traces events log q id d 8 x y z

/-! ## The reference -/

/-- A row with the reference columns refers to the slot by its coordinates or by
its address. -/
theorem reference_row (batch : Batch key params pvs heights traces events)
    (addresses : Address.checkInventory key = true) (compress : UnitCompressLogged log events)
    (h : Active params events m r) (gate : m.selector = 0) (zeros : ∀ e ∈ referenceZeros, e ∈ m.zeros)
    (reads : ∀ it ∈ referenceReads, it ∈ m.reads) :
    Reference traces events log (cell r.cur 1) (cell r.cur 4) (reference.map (total params r)) := by
  have live : cell r.cur 0 = 1 := by
    have on := h.live
    rwa [gate] at on
  have record := h.send (reads (need 0 7 (c 4 :: (List.range' 11 23).map c)) (by decide))
  have shape : (c 4 :: (List.range' 11 23).map c).map (total params r) =
      cell r.cur 4 :: cell r.cur 11 :: cell r.cur 12 :: cell r.cur 13 :: cell r.cur 14 :: cell r.cur 15 ::
        cell r.cur 16 :: cell r.cur 17 :: L.cols r.cur 18 16 := rfl
  simp only [emit, need, total, live] at record
  rw [shape] at record
  have product := h.zero (zeros (on 0 (.mul (.add (c 1) (.mul (c 17) (k (-1)))) (c 34))) (by decide))
  have inverse := h.zero (zeros (on 0 (.sub (.mul (.add (c 1) (.mul (c 17) (k (-1)))) (c 35))
    (.add (k 1) (.mul (c 34) (k (-1)))))) (by decide))
  have copy := h.zero (zeros (.sub (.mul (c 0) (c 34)) (c 36)) (by decide))
  have feed : ∀ n < 8, cell r.cur 36 * (cell r.cur (40 + n) + cell r.cur (48 + n) * (-1)) -
      cell r.cur (56 + n) = 0 := fun n hn =>
    h.zero (e := .sub (.mul (c 36) (.add (c (40 + n)) (.mul (c (48 + n)) (k (-1))))) (c (56 + n)))
      (zeros _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hn))))
  have words : reference.map (total params r) =
      (List.range 8).map fun n => cell r.cur (48 + n) + cell r.cur (56 + n) := by
    simp only [reference, shifted, List.map_map, Function.comp_def, total]
  simp only [on, total, live, Fin.one_mul] at product inverse copy
  refine ⟨_, _, _, _, _, _, _, _, record, ?_⟩
  by_cases same : cell r.cur 1 = cell r.cur 17
  · have on : cell r.cur 36 = 1 := by
      rw [same] at inverse
      grind
    refine .inl ⟨same.symm, cell r.cur 37, cell r.cur 38, cell r.cur 39, ?_, ?_⟩
    · have asked := h.send (reads coordinatesTake (by decide))
      simpa only [emit, coordinatesTake, List.map_cons, List.map_nil, total, on] using asked
    · have call := logged_header (sel := 36) (state := 40)
        (fields := [k 60, c 37, c 38, c 39, k 0, k 0, k 0, k 0]) rfl compress on
        (h.send (reads localHash (by decide)))
      have eq : reference.map (total params r) = rowDigest r 40 := by
        rw [words]
        refine List.map_congr_left fun n hn => ?_
        have z := feed n (List.mem_range.mp hn)
        rw [on] at z
        grind
      rw [eq]
      exact .step call .done
  · have off : cell r.cur 36 = 0 := by
      have z := ((babyBear_mul_eq_zero _ _).mp product).resolve_left (fun z => same (by grind))
      rw [z] at copy
      grind
    refine .inr ⟨fun eq => same eq.symm, ?_⟩
    have sent := h.send (reads addressTake (by decide))
    have one : (1 : F) + 0 * (-1) = 1 := by decide
    simp only [emit, addressTake, List.map_cons, digest_total, total, live, off, one] at sent
    rw [Address.read_address batch addresses sent, words]
    refine List.map_congr_left fun n hn => ?_
    have z := feed n (List.mem_range.mp hn)
    rw [off] at z
    grind

/-! ## The rows -/

private theorem seed_header (replay : SetupReplay arena params log) (i : ClosedExpr.SeedIndex) :
    Header params log (4 + i.val) (header (ClosedExpr.seedTag i)) := by
  have seed := ClosedExpr.seeds_of_replay replay i
  exact ⟨seed.start, fun n hn => by
    simpa only [ClosedExpr.seedSlot, show 16 * (4 + i.val) + (2 * n + 1) = 16 * (4 + i.val) + 1 + 2 * n by omega]
      using seed.negative n hn⟩

/-- Every provider has the record of its term, with the tag of its constructor. -/
private theorem row_record {air out : Nat} {tag q id : F} {d : Digest} {zeros : List Swirl.Expr}
    {reads : List Interaction} (live : Active params events (row air tag out zeros reads) r)
    (msg : (row air tag out zeros reads).message.map (total params r) = q :: id :: d) :
    cell r.cur 1 = q ∧ cell r.cur 2 = id ∧ rowDigest r out = d ∧
      ((3, id :: tag :: cell r.cur 4 :: cell r.cur 5 :: cell r.cur 6 :: (List.range' 7 4).map (cell r.cur)),
        (1 : F)) ∈ events := by
  simp only [row, List.map_cons, digest_total, total, List.cons_append, List.nil_append,
    List.cons.injEq] at msg
  obtain ⟨rfl, rfl, rfl⟩ := msg
  have own := live.request (bus := 3) (message := c 2 :: (List.range' 3 8).map c) List.mem_cons_self
  have kind : cell r.cur 3 = tag := by
    by_cases zero : tag = 0
    · subst zero
      exact live.poly (e := c 3) (by simp [row])
    · exact live.column (col := 3) (rhs := k tag) (by simp [row, zero])
  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, total, kind, Nat.reduceAdd] at own ⊢
  exact ⟨trivial, trivial, trivial, own⟩

private theorem child_row (live : Active params events m r) (gate : m.selector = 0) {id at_ : Nat} {q : F}
    (mem : child id at_ ∈ m.reads) (rank : cell r.cur 1 = q) :
    ((136, q :: cell r.cur id :: rowDigest r at_), (1 : F)) ∈ events := by
  have sent := live.request (bus := 136) (message := [c 1, c id] ++ digest at_) (by rw [gate]; exact mem)
  simpa only [List.map_append, List.map_cons, List.map_nil, digest_total, total, rank, List.cons_append,
    List.nil_append] using sent

/-- The compression of the owner of a projection. -/
private theorem owner_step (live : Active params events m r) (gate : m.selector = 0)
    (compress : UnitCompressLogged log events) (mem : ownerHash ∈ m.reads) :
    (⟨rowDigest r 72, reference.map (total params r), rowDigest r 80⟩ : Call) ∈ log := by
  have sent := live.request (bus := 2) (message := digest 72 ++ reference ++
    (List.range 8).map fun i => .add (c (80 + i)) (.mul (c (72 + i)) (k (-1)))) (by rw [gate]; exact mem)
  let raw := (List.range 8).map fun i => cell r.cur (80 + i) + cell r.cur (72 + i) * (-1)
  have event : ((2, rowDigest r 72 ++ reference.map (total params r) ++ raw), (1 : F)) ∈ events := by
    simpa only [List.map_append, digest_total, List.map_map, Function.comp_def, total, raw] using sent
  have call := compress _ _ _ (by simp [rowDigest]) (by simp [reference, shifted]) (by simp [raw]) event
  have restored : List.zipWith (· + ·) raw (rowDigest r 72) = rowDigest r 80 := by
    apply List.ext_getElem (by simp [raw, rowDigest])
    intro i _ _
    simp only [List.getElem_zipWith, raw, rowDigest, List.getElem_map, List.getElem_range]
    grind
  rwa [restored] at call

/-- A request on bus 136 has the form of the requested term. -/
theorem form_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (addresses : Address.checkInventory key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events) {q id : F} {d : Digest}
    (sent : ((136, q :: id :: d), (1 : F)) ∈ events) :
    ∃ tag x y z tail, ((3, id :: tag :: x :: y :: z :: tail), (1 : F)) ∈ events ∧
      Form traces events log q id d tag x y z := by
  obtain ⟨m, among, r, live, msg⟩ := provider_of_request batch checked (by decide) sent
  simp only [terms, leaves, binaries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
  iterate 4
    · obtain ⟨_, own, out, record⟩ := row_record live msg
      have closed := live.request (bus := 29) (message := c 2 :: digest 11) (by simp [leaf, row])
      simp only [List.map_cons, digest_total, total, own, out] at closed
      exact ⟨_, _, _, _, _, record, .leaf (by decide) closed⟩
  case inl.inr.inl | inl.inr.inr.inl | inl.inr.inr.inr =>
    obtain ⟨rank, own, out, record⟩ := row_record live msg
    have left := child_row live rfl (id := 4) (at_ := 11) (by simp [binary, row]) rank
    have right := child_row live rfl (id := 5) (at_ := 19) (by simp [binary, row]) rank
    have last := absorbed live (left := 27) (right := 19) (next := 35) compress (by simp [binary, row])
    refine ⟨_, _, _, _, _, record, .binary (by decide) left right ?_⟩
    rw [← out]
    first
    | have first := open_setup (count := c 0) (seed_header replay 2) compress (by simp [digest, Limbs.exprs]) live.live
        (live.send (it := setupStep (c 0) 6 (digest 11) 27) (by simp [binary, row]))
      rw [digest_total] at first
      exact Literals.absorb_snoc first last
    | have first := open_setup (count := c 0) (seed_header replay 3) compress (by simp [digest, Limbs.exprs]) live.live
        (live.send (it := setupStep (c 0) 7 (digest 11) 27) (by simp [binary, row]))
      rw [digest_total] at first
      exact Literals.absorb_snoc first last
    | have first := open_setup (count := c 0) (seed_header replay 4) compress (by simp [digest, Limbs.exprs]) live.live
        (live.send (it := setupStep (c 0) 8 (digest 11) 27) (by simp [binary, row]))
      rw [digest_total] at first
      exact Literals.absorb_snoc first last
  · obtain ⟨rank, own, out, record⟩ := row_record live msg
    have ref := reference_row batch addresses compress live rfl
      (fun _ mem => List.mem_cons_of_mem _ mem)
      (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem))
    have levels := live.request (bus := 31) (message := c 5 :: digest 64) (by simp [constant, row])
    simp only [List.map_cons, total, digest_total] at levels
    have first := open_setup (count := c 0) (seed_header replay 1) compress (by simp [reference, shifted]) live.live
      (live.send (it := setupStep (c 0) 5 reference 72) (by simp [constant, row]))
    have last := absorbed live (left := 72) (right := 64) (next := 80) compress (by simp [constant, row])
    rw [rank] at ref
    rw [← out]
    exact ⟨_, _, _, _, _, record, .const ref levels (Literals.absorb_snoc first last)⟩
  · obtain ⟨rank, own, out, record⟩ := row_record live msg
    have type := child_row live rfl (id := 4) (at_ := 11) (by simp [letE, row]) rank
    have value := child_row live rfl (id := 5) (at_ := 19) (by simp [letE, row]) rank
    have body := child_row live rfl (id := 6) (at_ := 27) (by simp [letE, row]) rank
    have first := open_setup (count := c 0) (seed_header replay 5) compress (by simp [digest, Limbs.exprs]) live.live
      (live.send (it := setupStep (c 0) 9 (digest 11) 35) (by simp [letE, row]))
    have next := absorbed live (left := 35) (right := 19) (next := 43) compress (by simp [letE, row])
    have last := absorbed live (left := 43) (right := 27) (next := 51) compress (by simp [letE, row])
    rw [digest_total] at first
    rw [← out]
    exact ⟨_, _, _, _, _, record, .letE type value body
      (Literals.absorb_snoc (Literals.absorb_snoc first next) last)⟩
  · obtain ⟨rank, own, out, record⟩ := row_record live msg
    have ref := reference_row batch addresses compress live rfl
      (fun _ mem => List.mem_cons_of_mem _ mem)
      (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem))
    have target := child_row live rfl (id := 6) (at_ := 64) (by simp [proj, row]) rank
    have first := opened live (state := 72) compress
      (fields := [k 23, c 5, k 0, k 0, k 0, k 0, k 0, k 0]) rfl (by simp [proj, row])
    have next := owner_step live rfl compress (by simp [proj, row])
    have last := absorbed live (left := 80) (right := 64) (next := 88) compress (by simp [proj, row])
    rw [rank] at ref
    rw [← out]
    exact ⟨_, _, _, _, _, record, .proj ref target (.step first (.step next (.step last .done)))⟩

end VLean.K.Family.Relative
