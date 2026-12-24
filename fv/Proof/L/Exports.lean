import Proof.L.Statement

set_option autoImplicit false
namespace VLean.L
open Swirl J0

theorem logged_compress {a : Air} {params : Array F} {r : Frame} {out es : List Event} {log : Log}
    (h : row a params r = some out) (sub : ∀ e ∈ out, e ∈ es) (hash : HashOK log es)
    {left right result : List Expr} {flag : Expr}
    (mem : compress left right result flag ∈ a.interactions) (live : total params r flag = 1)
    (hl : left.length = 8) (hr : right.length = 8) (ho : result.length = 8) :
    (⟨left.map (total params r), right.map (total params r), result.map (total params r)⟩ : Call)
      ∈ log := by
  apply hash _ _ _ (by simpa) (by simpa) (by simpa)
  have he := sub _ (row_emit h mem)
  simpa only [Sent, emit_compress, live] using he

theorem receive_register {a : Air} {params : Array F} {r : Frame} {out : List Event}
    {bus : Nat} {msg : List F} {recv : Interaction} {flag : Expr}
    (h : row a params r = some out) (received : Received out bus msg)
    (specific : ∀ i ∈ a.interactions, i.bus = bus → i = recv ∨ i.count = flag)
    (bit : total params r flag = 0 ∨ total params r flag = 1) :
    emit params r recv = ((bus, msg), -1) := by
  rw [Received, (row_total h).2] at received
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp received
  have hb : i.bus = bus := congrArg (fun e : Event => e.1.1) eq
  rcases specific i hi hb with rfl | hc
  · exact eq
  · have hm := congrArg Prod.snd eq
    change total params r i.count = -1 at hm
    rw [hc] at hm
    rcases bit with b | b <;> rw [b] at hm <;> exact (by decide : ¬ _) hm |>.elim

private theorem tree_msg {i j n m : F} {ex im ex' im' : Digest} (h : ex.length = ex'.length)
    (eq : [i, n] ++ ex ++ im = [j, m] ++ ex' ++ im') :
    i = j ∧ n = m ∧ ex = ex' ∧ im = im' := by
  have eq := List.cons.inj (List.cons.inj eq).2
  obtain ⟨e, t⟩ := List.append_inj eq.2 h
  exact ⟨(List.cons.inj ‹[i,n] ++ ex ++ im = [j,m] ++ ex' ++ im'›).1, eq.1, e, t⟩

private def treeInt (i n : Expr) (ex im : Nat) (count : Expr) : Interaction :=
  ⟨83, [i, n] ++ registers .cur ex ++ registers .cur im, count, 1⟩

private theorem emit_tree (params : Array F) (r : Frame) (i n : Expr) (ex im : Nat) (m : Expr) :
    emit params r (treeInt i n ex im m) =
      ((83, [total params r i, total params r n] ++ cols r.cur ex 8 ++ cols r.cur im 8),
        total params r m) := by
  simp only [treeInt, emit, List.map_append, List.map_cons, List.map_nil, (emit_cols _ _ _).1]

private theorem leaf_image {s : Setup} {log : Log} {out es : List Event} {r : Frame}
    {i n : F} {ex im : Digest} (size : s.Sized) (logged : s.Logged log) (hash : HashOK log es)
    (h : row Generated.air44 s.params r = some out) (hs : ∀ e ∈ out, e ∈ es)
    (recv : Received out 83 ([i,n] ++ ex ++ im)) (hex : ex.length = 8) :
    ExportImage log ex im := by
  have bit : cell r.cur 0 = 0 ∨ cell r.cur 0 = 1 := row_bit h (e := .cur 0) (by decide)
  have eq := receive_register h recv
    (recv := treeInt (.cur 1) (.lit 1) 42 50 (.neg (.cur 0)))
    (flag := .cur 0) (by decide +kernel) bit
  rw [emit_tree] at eq
  have matchDigest := tree_msg (by simp [hex]) (congrArg (fun e : Event => e.1.2) eq)
  have live : cell r.cur 0 = 1 := by
    have cnt := congrArg Prod.snd eq
    change -cell r.cur 0 = -1 at cnt
    grind
  obtain ⟨_, _, paramCore, paramLeaf, _, _⟩ := setup_cols size
  have look {left right result} (mem : compress left right result (.cur 0) ∈
      Generated.air44.interactions) (hl : left.length = 8) (hr : right.length = 8)
      (ho : result.length = 8) :=
    logged_compress h hs hash mem live hl hr ho
  have hc1 := look (left := registers .param 16) (right := registers .cur 2)
    (result := registers .cur 26) (by decide) (by decide) (by decide) (by decide)
  have hc2 := look (left := registers .cur 26) (right := registers .cur 10)
    (result := registers .cur 34) (by decide) (by decide) (by decide) (by decide)
  have hc3 := look (left := registers .cur 34) (right := registers .cur 18)
    (result := registers .cur 42) (by decide) (by decide) (by decide) (by decide)
  have hx := look (left := registers .param 24) (right := registers .cur 42)
    (result := registers .cur 50) (by decide) (by decide) (by decide) (by decide)
  simp only [(emit_cols _ _ _).1, (emit_cols _ _ _).2.2, paramCore, paramLeaf] at hc1 hc2 hc3 hx
  rw [← matchDigest.2.2.1, ← matchDigest.2.2.2]
  exact .leaf (.step logged.2.1 (.step hc1 (.step hc2 (.step hc3 .done))))
    (.step logged.2.2.1 (.step hx .done))

def unpackExpr (j : Nat) : Expr :=
  .add (.add (.cur j) (.mul (.cur (j + 1)) (.lit 256))) (.mul (.cur (j + 2)) (.lit 65536))

private theorem emit_unpack (params : Array F) (r : Frame) (j : Nat) :
    total params r (unpackExpr j) =
      unpack (cell r.cur j) (cell r.cur (j + 1)) (cell r.cur (j + 2)) := rfl

private theorem exponent_size {e m : F} (he : e.val < 32)
    (byte : ((23 : F) - e).val < 256) (pow : m = (2 : F) ^ e.val) :
    0 < m.val ∧ m.val ≤ 2 ^ 23 := by
  have he23 : e.val ≤ 23 := by
    have hv := byte
    rw [Fin.val_sub] at hv
    change (2013265921 - e.val + 23) % 2013265921 < 256 at hv
    omega
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) he23
  have hpow (k : Nat) : ((2 : F) ^ k).val = (2 ^ k) % 2013265921 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Fin.val_mul, ih, Nat.pow_succ]; simp [Nat.mod_mul_mod]
  rw [pow, hpow, Nat.mod_eq_of_lt (by omega)]
  exact ⟨Nat.two_pow_pos _, bound⟩

private theorem split_sizes {n m gap : F} (hn : n.val < 2 ^ 24) (hg : gap.val < 2 ^ 24)
    (hm : 0 < m.val ∧ m.val ≤ 2 ^ 23) (eq : gap = n - m - 1) :
    m.val < n.val ∧ (n - m).val < n.val := by
  have hev := congrArg Fin.val eq
  simp only [Fin.val_sub] at hev
  change gap.val = (2013265921 - 1 + (2013265921 - m.val + n.val) % 2013265921) %
    2013265921 at hev
  constructor
  · omega
  · rw [Fin.val_sub]
    omega

private theorem branch_image {s : Setup} {log : Log} {out es : List Event} {r : Frame}
    {i n : F} {ex im : Digest} (size : s.Sized) (logged : s.Logged log)
    (hash : HashOK log es) (bytes : ByteOK es)
    (powers : ∀ msg, Sent es 18 msg → ∃ x : F, msg = [x, (2 : F) ^ x.val] ∧ x.val < 32)
    (h : row Generated.air45 s.params r = some out) (hs : ∀ e ∈ out, e ∈ es)
    (recv : Received out 83 ([i,n] ++ ex ++ im)) (hex : ex.length = 8)
    (child : ∀ j k (x y : Digest), k.val < n.val → x.length = 8 →
      Sent es 83 ([j,k] ++ x ++ y) → ExportImage log x y) :
    ExportImage log ex im := by
  let c := r.cur
  let e := cell c 2
  let m := cell c 3
  let count := unpack (cell c 4) (cell c 5) (cell c 6)
  let gap := unpack (cell c 7) (cell c 8) (cell c 9)
  have bit : cell c 0 = 0 ∨ cell c 0 = 1 := row_bit h (e := .cur 0) (by decide)
  have eq := receive_register h recv
    (recv := treeInt (.cur 1) (unpackExpr 4) 61 69 (.neg (.cur 0)))
    (flag := .cur 0) (by decide +kernel) bit
  simp only [emit_tree, emit_unpack, total] at eq
  obtain ⟨_, nEq, exEq, imEq⟩ := tree_msg (by simp [hex]) (congrArg (fun e : Event => e.1.2) eq)
  have live : cell r.cur 0 = 1 := by
    have cnt := congrArg Prod.snd eq
    change -cell c 0 = -1 at cnt
    grind
  have lookupByte (z : Expr) (mem : (⟨17, [z, .lit 8], .cur 0, 1⟩ : Interaction) ∈
      Generated.air45.interactions) : (total s.params r z).val < 256 := by
    apply bytes
    simpa only [Sent, emit, List.map_cons, List.map_nil, total, live] using hs _ (row_emit h mem)
  have byteCols : ∀ j, 4 ≤ j → j ≤ 9 → (cell c j).val < 256 := by
    have mem : ∀ j < 10, 4 ≤ j →
        (⟨17, [.cur j, .lit 8], .cur 0, 1⟩ : Interaction) ∈ Generated.air45.interactions :=
      by decide +kernel
    intro j lo hi
    exact lookupByte (.cur j) (mem j (by omega) lo)
  have byteE : ((23 : F) - e).val < 256 := lookupByte (.sub (.lit 23) (.cur 2)) (by decide)
  have powSent : Sent es 18 [e,m] := by
    have ev := hs _ (row_emit h (i := ⟨18, [.cur 2, .cur 3], .cur 0, 1⟩) (by decide))
    simpa only [Sent, emit, List.map_cons, List.map_nil, total, live] using ev
  obtain ⟨v, hKey, hv⟩ := powers _ powSent
  obtain ⟨rfl, hpow⟩ := List.cons.inj hKey
  have hm := exponent_size hv byteE (List.cons.inj hpow).1
  have hcount : count.val < 2 ^ 24 := by
    rw [unpack_val (byteCols 4 (by decide) (by decide)) (byteCols 5 (by decide) (by decide))
      (byteCols 6 (by decide) (by decide))]
    have a := byteCols 4 (by decide) (by decide)
    have b := byteCols 5 (by decide) (by decide)
    have d := byteCols 6 (by decide) (by decide)
    omega
  have hgap : gap.val < 2 ^ 24 := by
    rw [unpack_val (byteCols 7 (by decide) (by decide)) (byteCols 8 (by decide) (by decide))
      (byteCols 9 (by decide) (by decide))]
    have a := byteCols 7 (by decide) (by decide)
    have b := byteCols 8 (by decide) (by decide)
    have d := byteCols 9 (by decide) (by decide)
    omega
  have gapEq : gap = count - m - 1 := by
    have hz := row_zero h
      (e := .mul (.cur 0) (.sub (unpackExpr 7) (.sub (.sub (unpackExpr 4) (.cur 3)) (.lit 1))))
      (by decide)
    change cell r.cur 0 * (gap - (count - m - 1)) = 0 at hz
    rw [live, one_mul] at hz
    grind
  obtain ⟨leftLt, rightLt⟩ := split_sizes hcount hgap hm gapEq
  have left := hs _ (row_emit h (i := treeInt (.cur 1) (.cur 3) 13 29 (.cur 0)) (by decide))
  have right := hs _ (row_emit h (i := treeInt (.add (.cur 1) (.cur 3))
    (.sub (unpackExpr 4) (.cur 3)) 21 37 (.cur 0)) (by decide))
  rw [emit_tree] at left right
  have leftImage := child (cell c 1) m (cols c 13 8) (cols c 29 8)
    (nEq ▸ leftLt) (by simp) (by simpa only [Sent, total, live] using left)
  have rightImage := child (cell c 1 + m) (count - m) (cols c 21 8) (cols c 37 8)
    (by simpa only [← nEq] using rightLt) (by simp)
    (by simpa only [Sent, emit_unpack, total, live] using right)
  obtain ⟨paramNode, _, _, _, paramExport, _⟩ := setup_cols size
  have look {left right result} (mem : compress left right result (.cur 0) ∈
      Generated.air45.interactions) (hl : left.length = 8) (hr : right.length = 8)
      (ho : result.length = 8) :=
    logged_compress h hs hash mem live hl hr ho
  have ex1 := look (left := registers .param 32) (right := registers .cur 13)
    (result := registers .cur 45) (by decide) (by decide) (by decide) (by decide)
  have ex2 := look (left := registers .cur 45) (right := registers .cur 21)
    (result := registers .cur 61) (by decide) (by decide) (by decide) (by decide)
  have im1 := look (left := registers .param 0) (right := registers .cur 29)
    (result := registers .cur 53) (by decide) (by decide) (by decide) (by decide)
  have im2 := look (left := registers .cur 53) (right := registers .cur 37)
    (result := registers .cur 69) (by decide) (by decide) (by decide) (by decide)
  simp only [(emit_cols _ _ _).1, (emit_cols _ _ _).2.2, paramNode, paramExport] at ex1 ex2 im1 im2
  rw [← exEq, ← imEq]
  exact .node leftImage rightImage (.step logged.2.2.2.1 (.step ex1 (.step ex2 .done)))
    (logged.1.node im1 im2)

theorem export_tree_sound {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {heights : List (Option Nat)} {imports exports preHash : Vector F 8} {events es : List Event}
    (route : Routed s p parent log heights imports exports preHash events es)
    (size : s.Sized) (logged : s.Logged log) {i n : F} {ex im : Digest}
    (hex : ex.length = 8) (sent : Sent es 83 ([i,n] ++ ex ++ im)) : ExportImage log ex im := by
  have descend (rank : Nat) : ∀ (i n : F) (ex im : Digest), n.val = rank → ex.length = 8 →
      Sent es 83 ([i,n] ++ ex ++ im) → ExportImage log ex im := by
    induction rank using Nat.strong_induction_on with
    | ind rank ih =>
      intro i n ex im hn hex sent
      rcases route.treeRow _ sent with ⟨r, recv⟩ | ⟨r, recv⟩
      · exact leaf_image size logged route.hashes r.success
          (fun e he => route.local_included e (r.included e he)) recv hex
      · exact branch_image size logged route.hashes route.bytes route.powers r.success
          (fun e he => route.local_included e (r.included e he)) recv hex
          (fun j k x y hk hx h => ih k.val (hn ▸ hk) j k x y rfl hx h)
  exact descend n.val i n ex im rfl hex sent

#print axioms export_tree_sound

end VLean.L
