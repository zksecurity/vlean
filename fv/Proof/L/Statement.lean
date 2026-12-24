import Proof.L.Routing
import Proof.L.Link

set_option autoImplicit false
namespace VLean.L
open Swirl J0

theorem cols_append (a b : Digest) (start width : Nat)
    (ha : a.length = start) (hb : b.length = width) (tail : Digest) :
    cols (a ++ b ++ tail).toArray start width = b := by
  apply List.ext_getElem (by simp [hb])
  intro i hi hiB
  simp only [cols, List.getElem_map, List.getElem_range', Nat.one_mul, cell,
    List.getElem?_toArray, List.append_assoc]
  rw [List.getElem?_append_right (by omega), show start + i - a.length = i by omega,
    List.getElem?_append_left (by omega)]
  rw [List.getElem?_eq_getElem hiB]
  rfl

theorem setup_cols {s : Setup} (size : s.Sized) :
    cols s.params 0 8 = s.accumulator.node ∧ cols s.params 8 8 = s.accumulator.empty ∧
    cols s.params 16 8 = s.coreHeader ∧ cols s.params 24 8 = s.leafHeader ∧
    cols s.params 32 8 = s.exportNodeHeader ∧ cols s.params 40 8 = s.exportEmpty := by
  obtain ⟨⟨hn, he⟩, hc, hl, hN, hE⟩ := size
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Setup.params
  · simpa only [List.append_assoc, List.nil_append] using
      cols_append [] s.accumulator.node 0 8 rfl hn
        (s.accumulator.empty ++ s.coreHeader ++ s.leafHeader ++ s.exportNodeHeader ++ s.exportEmpty)
  · simpa only [List.append_assoc] using
      cols_append s.accumulator.node s.accumulator.empty 8 8 hn he
        (s.coreHeader ++ s.leafHeader ++ s.exportNodeHeader ++ s.exportEmpty)
  · simpa only [List.append_assoc] using
      cols_append (s.accumulator.node ++ s.accumulator.empty) s.coreHeader 16 8
        (by simp [hn, he]) hc (s.leafHeader ++ s.exportNodeHeader ++ s.exportEmpty)
  · simpa only [List.append_assoc] using
      cols_append (s.accumulator.node ++ s.accumulator.empty ++ s.coreHeader) s.leafHeader 24 8
        (by simp [hn, he, hc]) hl (s.exportNodeHeader ++ s.exportEmpty)
  · simpa only [List.append_assoc] using
      cols_append (s.accumulator.node ++ s.accumulator.empty ++ s.coreHeader ++ s.leafHeader)
        s.exportNodeHeader 32 8 (by simp [hn, he, hc, hl]) hN s.exportEmpty
  · simpa only [List.append_nil] using
      cols_append (s.accumulator.node ++ s.accumulator.empty ++ s.coreHeader ++ s.leafHeader ++
        s.exportNodeHeader) s.exportEmpty 40 8 (by simp [hn, he, hc, hl, hN]) hE []

def unpack (a b c : F) : F := a + b * 256 + c * 65536

theorem unpack_val {a b c : F} (ha : a.val < 256) (hb : b.val < 256) (hc : c.val < 256) :
    (unpack a b c).val = a.val + b.val * 256 + c.val * 65536 := by
  have h256 : (256 : F).val = 256 := rfl
  have h65536 : (65536 : F).val = 65536 := rfl
  simp only [unpack, Fin.val_add, Fin.val_mul, h256, h65536]
  omega

def compress (left right result : List Expr) (flag : Expr) : Interaction :=
  ⟨2, left ++ right ++ List.zipWith Expr.sub result left, flag, 1⟩

def registers (f : Nat → Expr) (start : Nat) : List Expr := (List.range' start 8).map f

private theorem map_sub (params : Array F) (r : Frame) (a b : List Expr) :
    (List.zipWith Expr.sub a b).map (total params r) =
      List.zipWith (· - ·) (a.map (total params r)) (b.map (total params r)) := by
  induction a generalizing b with
  | nil => rfl
  | cons a as ih => cases b <;> simp [total, ih]

theorem emit_compress (params : Array F) (r : Frame) (left right result : List Expr) (flag : Expr) :
    emit params r (compress left right result flag) =
      ((2, left.map (total params r) ++ right.map (total params r) ++
        raw (left.map (total params r)) (result.map (total params r))), total params r flag) := by
  simp only [compress, emit, List.map_append, map_sub, raw]

theorem emit_cols (params : Array F) (r : Frame) (start : Nat) :
    ((registers .cur start).map (total params r) = cols r.cur start 8) ∧
    ((registers .pv start).map (total params r) = cols r.pv start 8) ∧
    ((registers .param start).map (total params r) = cols params start 8) := by
  exact ⟨by simp [registers, cols, List.map_map, Function.comp_def, total],
    by simp [registers, cols, List.map_map, Function.comp_def, total],
    by simp [registers, cols, List.map_map, Function.comp_def, total]⟩

private def pvInteraction (air : F) (start j : Nat) : Interaction :=
  ⟨15, [.lit 0, .lit air, .lit (ofNat j), .cur (start + j)], .neg (.cur 0), 1⟩

private theorem statement_read {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {heights : List (Option Nat)} {imports exports preHash : Vector F 8} {events es : List Event}
    (route : Routed s p parent log heights imports exports preHash events es)
    (r : EvaluatedRow s.params events Generated.air1) (live : cell r.frame.cur 0 = 1)
    (air : F) (start : Nat) (val : Vector F 8)
    (port : (air = 2 ∧ val = imports) ∨ (air = 3 ∧ val = exports))
    (reg : ∀ j < 8, pvInteraction air start j ∈ Generated.air1.interactions) :
    cols r.frame.cur start 8 = val.toList := by
  apply List.ext_getElem (by simp)
  intro j hj hv
  have hj : j < 8 := by simpa using hv
  have recv := route.local_included _ (r.included _ (row_emit r.success (reg j hj)))
  have read : Received es 15 [0, air, ofNat j, cell r.frame.cur (start + j)] := by
    simpa [Received, emit, pvInteraction, total, live] using recv
  have matched := route.read _ read
  simp only [Sent, childEvents, List.mem_append, List.mem_singleton] at matched
  rcases matched with (h | h) | h
  · obtain ⟨⟨value, k⟩, hm, eq⟩ := List.mem_map.mp h
    change ((15, [0, 2, ofNat k, value]), (1 : F)) =
      ((15, [0, air, ofNat j, cell r.frame.cur (start + j)]), (1 : F)) at eq
    have msg := congrArg (fun e : Event => e.1.2) eq
    simp only [List.cons.injEq, true_and, and_true] at msg
    obtain ⟨rfl, hjk, hval⟩ := msg
    have hk := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    have bound : k < 8 := by simpa using hk.choose
    have equal : k = j := by
      have hv := congrArg Fin.val hjk
      change k % 2013265921 = j % 2013265921 at hv
      omega
    subst k
    have : val = imports := by
      rcases port with h | h
      · exact h.2
      · exact ((by decide : (2 : F) ≠ 3) h.1).elim
    simp only [cols, List.getElem_map, List.getElem_range', Nat.one_mul, ← hval]
    subst val
    exact hk.choose_spec.symm
  · obtain ⟨⟨value, k⟩, hm, eq⟩ := List.mem_map.mp h
    change ((15, [0, 3, ofNat k, value]), (1 : F)) =
      ((15, [0, air, ofNat j, cell r.frame.cur (start + j)]), (1 : F)) at eq
    have msg := congrArg (fun e : Event => e.1.2) eq
    simp only [List.cons.injEq, true_and, and_true] at msg
    obtain ⟨rfl, hjk, hval⟩ := msg
    have hk := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    have bound : k < 8 := by simpa using hk.choose
    have equal : k = j := by
      have hv := congrArg Fin.val hjk
      change k % 2013265921 = j % 2013265921 at hv
      omega
    subst k
    have : val = exports := by
      rcases port with h | h
      · exact ((by decide : (3 : F) ≠ 2) h.1).elim
      · exact h.2
    simp only [cols, List.getElem_map, List.getElem_range', Nat.one_mul, ← hval]
    subst val
    exact hk.choose_spec.symm
  · have : (15 : Nat) = 36 := congrArg (fun e : Event => e.1.1) h
    omega

theorem statement_live {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air1 params r = some out) (first : r.first = true) :
    cell r.cur 0 = 1 := by
  have z := row_zero h (e := .mul .first (.sub (.cur 0) (.lit 1))) (by decide)
  simp only [total, first, ite_true, one_mul] at z
  grind

/-- The first statement row demands the verified K profile through bus 80
and reads both K digests through the actual public-value registers. -/
theorem statement_inputs {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {heights : List (Option Nat)} {imports exports preHash : Vector F 8} {events es : List Event}
    (route : Routed s p parent log heights imports exports preHash events es)
    (r : EvaluatedRow s.params events Generated.air1) (first : r.frame.first = true) :
    preHash = p.kernelPre ∧ cols r.frame.cur 8 8 = imports.toList ∧
      cols r.frame.cur 16 8 = exports.toList := by
  have live := statement_live r.success first
  have sent := row_emit r.success (i := ⟨80, [.lit 0, .lit 0, .lit 0], .cur 0, 1⟩)
    (by decide +kernel)
  refine ⟨route.key (route.local_included _ (r.included _ (by simpa [emit, total, live] using sent))),
    statement_read route r live 2 8 imports (.inl ⟨rfl, rfl⟩) (by decide +kernel),
    statement_read route r live 3 16 exports (.inr ⟨rfl, rfl⟩) (by decide +kernel)⟩

theorem authenticated_preHash {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {stock : List Event}
    {imports exports preHash : Vector F 8} (setup : s.Logged log)
    (sat : Accepted s log p imports exports preHash parent heights witness stock) :
    preHash = p.kernelPre := by
  obtain ⟨_, route⟩ := routing setup sat
  obtain ⟨r, first, _⟩ := route.statement
  exact (statement_inputs route r first).1

private theorem gated_cols {a : Air} {params : Array F} {r : Frame} {out : List Event}
    {flag : Expr} {src : Nat → Expr} {arr : Array F} {start offset : Nat}
    (h : row a params r = some out) (live : total params r flag = 1)
    (srcCell : ∀ i, total params r (src i) = cell arr i)
    (mem : ∀ j < 8, .mul flag (.sub (.cur (start + j)) (src (offset + j))) ∈ a.zeros) :
    cols r.cur start 8 = cols arr offset 8 := by
  apply List.ext_getElem (by simp)
  intro j hj _
  have eq := row_zero h (mem j (by simpa using hj))
  simp only [total, live, one_mul, srcCell] at eq
  simp only [cols, List.getElem_map, List.getElem_range', Nat.one_mul]
  grind

/-- The semantic obligations emitted by the first StatementAir row. -/
theorem statement_links {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {heights : List (Option Nat)} {imports exports preHash : Vector F 8} {events es : List Event}
    (route : Routed s p parent log heights imports exports preHash events es)
    (size : s.Sized) (outSize : parent.Sized) (setup : s.Logged log) :
    preHash = p.kernelPre ∧
    Sent es 81 (parent.before ++ imports.toList) ∧
    ∃ anchor image graft : Digest, ∃ path : Path,
      Fold log anchor path parent.before ∧ Fold log graft path parent.after ∧
      (graft = image ∨ Node log anchor image graft) ∧
      (ExportImage log exports.toList image ∨
        ∃ n : F, Sent es 83 ([0, n] ++ exports.toList ++ image)) := by
  obtain ⟨r, first, pv⟩ := route.statement
  obtain ⟨auth, importsEq, exportsEq⟩ := statement_inputs route r first
  have v := statement_live r.success first
  have b : cell r.frame.cur 1 = 0 ∨ cell r.frame.cur 1 = 1 := row_bit r.success (e := .cur 1) (by decide)
  have app : cell r.frame.cur 6 = 0 ∨ cell r.frame.cur 6 = 1 := row_bit r.success (e := .cur 6) (by decide)
  obtain ⟨node, empty, _, _, _, exportEmpty⟩ := setup_cols size
  have beforeEq : cols r.frame.pv 0 8 = parent.before := by
    rw [pv]
    simpa [Roots.values] using cols_append [] parent.before 0 8 rfl outSize.1 parent.after
  have afterEq : cols r.frame.pv 8 8 = parent.after := by
    rw [pv]
    simpa [Roots.values] using cols_append parent.before parent.after 8 8 outSize.1 outSize.2 []
  have emitHere (i : Interaction) (mem : i ∈ Generated.air1.interactions) :
      emit s.params r.frame i ∈ es := route.local_included _ (r.included _ (row_emit r.success mem))
  have hend := emitHere ⟨81, registers .pv 0 ++ registers .cur 8, .cur 0, 1⟩ (by decide)
  have endSent : Sent es 81 (parent.before ++ imports.toList) := by
    simpa only [Sent, emit, List.map_append, (emit_cols _ _ _).1, (emit_cols _ _ _).2,
      beforeEq, importsEq, total, v] using hend
  let c := r.frame.cur
  let anchor := cols c 32 8
  let image := cols c 24 8
  let mid := cols c 40 8
  let graft := cols c 48 8
  have hd := emitHere ⟨84, [.cur 7] ++ registers .cur 32 ++ registers .cur 48 ++
    registers .pv 0 ++ registers .pv 8, .cur 0, 1⟩ (by decide)
  have hd : Sent es 84 ([cell c 7] ++ anchor ++ graft ++ parent.before ++ parent.after) := by
    simpa only [Sent, emit, List.map_append, List.map_cons, List.map_nil, total, v,
      (emit_cols _ _ _).1, (emit_cols _ _ _).2, beforeEq, afterEq, c, anchor, graft] using hd
  obtain ⟨path, _, _, oldFold, newFold⟩ := route.doubles _ _ _ _ _
    (by simp [anchor]) (by simp [graft]) outSize.1 outSize.2 hd
  refine ⟨auth, endSent, anchor, image, graft, path, oldFold, newFold, ?_, ?_⟩
  · rcases app with a | a
    · left
      apply gated_cols (flag := .sub (.cur 0) (.cur 6)) (src := .cur) r.success
      · simp [total, v, a]
      · intro i; rfl
      · decide +kernel
    · right
      have h1 := emitHere (compress (registers .param 0) (registers .cur 32)
        (registers .cur 40) (.cur 6)) (by decide)
      have h2 := emitHere (compress (registers .cur 40) (registers .cur 24)
        (registers .cur 48) (.cur 6)) (by decide)
      simp only [emit_compress, (emit_cols _ _ _).1, (emit_cols _ _ _).2.2, node,
        total, a] at h1 h2
      exact setup.1.node
        (route.hashes s.accumulator.node anchor mid size.1.1 (by simp [anchor]) (by simp [mid]) h1)
        (route.hashes mid image graft (by simp [mid]) (by simp [image]) (by simp [graft]) h2)
  · rcases b with b | b
    · left
      have zero : total s.params r.frame (.sub (.cur 0) (.cur 1)) = 1 := by
        simp [total, v, b]
      have h1 : cols c 16 8 = cols s.params 40 8 :=
        gated_cols (src := .param) r.success zero (fun _ => rfl) (by decide +kernel)
      have h2 : image = cols s.params 8 8 :=
        gated_cols (src := .param) r.success zero (fun _ => rfl) (by decide +kernel)
      rw [← exportsEq, h1, exportEmpty, h2, empty]
      exact .empty (.step setup.2.2.2.2 .done) setup.1.empty
    · right
      refine ⟨unpack (cell c 3) (cell c 4) (cell c 5), ?_⟩
      have ht := emitHere ⟨83, [.lit 0, .add (.add (.cur 3) (.mul (.cur 4) (.lit 256)))
        (.mul (.cur 5) (.lit 65536))] ++ registers .cur 16 ++ registers .cur 24, .cur 1, 1⟩
        (by decide)
      simpa only [Sent, emit, List.map_append, List.map_cons, List.map_nil, total,
        b, (emit_cols _ _ _).1, exportsEq, c, image, unpack] using ht

#print axioms authenticated_preHash

end VLean.L
