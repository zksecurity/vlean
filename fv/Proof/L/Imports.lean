import Proof.L.Exports

set_option autoImplicit false
namespace VLean.L
open Swirl J0

private def endInteraction : Interaction :=
  ⟨81, registers .cur 5 ++ registers .cur 13, .neg (.cur 1), 1⟩

private theorem next_frame {rows : Trace} {pv : Array F} {i : Nat} (hi : i + 1 < rows.size) :
    (frameAt rows pv i).next = (frameAt rows pv (i + 1)).cur := by
  simp only [frameAt, Nat.mod_eq_of_lt hi]

private theorem not_last {rows : Trace} {pv : Array F} {i : Nat} (hi : i + 1 < rows.size) :
    (frameAt rows pv i).last = false := by
  simp only [frameAt_last, beq_eq_false_iff_ne]
  omega

private theorem live_back {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air42 params r = some out) (last : r.last = false)
    (next : cell r.next 0 + cell r.next 1 = 1) : cell r.cur 0 = 1 := by
  have z := row_zero h (e := .mul .transition (.sub (.add (.next 0) (.next 1)) (.cur 0)))
    (by decide)
  simp only [total, last, Bool.false_eq_true, ite_false, one_mul, next] at z
  grind

private theorem import_step {s : Setup} {log : Log} {r : Frame} {out es : List Event}
    (size : s.Sized) (logged : s.Logged log) (hash : HashOK log es) (paths : PathOK log es)
    (h : row Generated.air42 s.params r = some out) (sub : ∀ event ∈ out, event ∈ es)
    (item : cell r.cur 0 = 1) (last : r.last = false) :
    (⟨cols r.cur 13 8, cols r.cur 21 8, cols r.next 13 8⟩ : Call) ∈ log ∧
    Under log (cols r.cur 21 8) (cols r.cur 5 8) ∧
    cols r.next 5 8 = cols r.cur 5 8 ∧
    cell r.next 3 = cell r.cur 3 + 1 ∧ cell r.next 2 = cell r.cur 2 := by
  have z := row_zero h
    (e := .mul .transition (.mul (.cur 0) (.sub (.next 3) (.add (.cur 3) (.lit 1)))))
    (by decide)
  have zt := row_zero h
    (e := .mul .transition (.mul (.cur 0) (.sub (.next 2) (.cur 2)))) (by decide)
  simp only [total, last, Bool.false_eq_true, ite_false, item, one_mul] at z zt
  have equate (start source : Nat) (mem : ∀ j < 8,
      .mul .transition (.mul (.cur 0) (.sub (.next (start + j)) (.cur (source + j)))) ∈
        Generated.air42.zeros) : cols r.next start 8 = cols r.cur source 8 := by
    apply List.ext_getElem (by simp)
    intro j hj _
    have hj : j < 8 := by simpa using hj
    have eq := row_zero h (mem j hj)
    simp only [total, last, Bool.false_eq_true, ite_false, item, one_mul] at eq
    simp only [cols, List.getElem_map, List.getElem_range', Nat.one_mul]
    grind
  have inheritRoot := equate 5 5 (by decide +kernel)
  have inheritFold := equate 13 29 (by decide +kernel)
  have h1 := logged_compress h sub hash
    (left := registers .cur 13) (right := registers .cur 21) (result := registers .cur 29)
    (flag := .cur 0) (by decide) item (by decide) (by decide) (by decide)
  have h2 := logged_compress h sub hash
    (left := registers .param 24) (right := registers .cur 21) (result := registers .cur 37)
    (flag := .cur 0) (by decide) item (by decide) (by decide) (by decide)
  have hs := sub _ (row_emit h (i := ⟨82, [.cur 3, .cur 4] ++ registers .cur 37 ++
    registers .cur 5, .cur 0, 1⟩) (by decide))
  have hs : Sent es 82 ([cell r.cur 3, cell r.cur 4] ++ cols r.cur 37 8 ++ cols r.cur 5 8) := by
    simpa only [Sent, emit, List.map_append, List.map_cons, List.map_nil, (emit_cols _ _ _).1,
      total, item] using hs
  obtain ⟨path, _, _, fold⟩ := paths _ _ _ _ (by simp) (by simp) hs
  simp only [(emit_cols _ _ _).1, (emit_cols _ _ _).2.2, (setup_cols size).2.2.2.1] at h1 h2
  exact ⟨inheritFold.symm ▸ h1, ⟨_, path, .step logged.2.2.1 (.step h2 .done), fold⟩,
    inheritRoot, by grind, by grind⟩

private theorem header_call {params : Array F} {log : Log} {r : Frame} {out es : List Event}
    (hash : HashOK log es) (h : row Generated.air42 params r = some out)
    (sub : ∀ event ∈ out, event ∈ es) (first : r.first = true) :
    (⟨zero, importsHeader (cell r.cur 2), cols r.cur 13 8⟩ : Call) ∈ log := by
  have eq := row_zero h (e := .mul .first (.sub (.cur 45) (.lit 1))) (by decide)
  simp only [total, first, ite_true, one_mul] at eq
  have live : cell r.cur 45 = 1 := by grind
  have lookup := sub _ (row_emit h (i := ⟨2,
    List.replicate 8 (.lit 0) ++ [.lit 87, .cur 2] ++ List.replicate 6 (.lit 0) ++
      registers .cur 13, .cur 45, 1⟩) (by decide))
  have rawZero : raw (List.replicate 8 0) (cols r.cur 13 8) = cols r.cur 13 8 := by
    have zipZero : ∀ l : Digest, raw (List.replicate l.length 0) l = l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simpa [raw, List.replicate_succ] using congrArg (List.cons x) ih
    simpa only [cols_length] using zipZero (cols r.cur 13 8)
  apply hash _ _ _ (by decide) (by simp [importsHeader]) (by simp)
  simpa only [Sent, emit, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    total, live, zero, importsHeader, List.cons_append, List.nil_append, List.append_assoc,
    (emit_cols _ _ _).1, rawZero] using lookup

theorem import_stream_sound {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {heights : List (Option Nat)} {imports exports preHash : Vector F 8} {events es : List Event}
    (route : Routed s p parent log heights imports exports preHash events es)
    (size : s.Sized) (outSize : parent.Sized) (logged : s.Logged log)
    (sent : Sent es 81 (parent.before ++ imports.toList)) :
    ∃ cores, Imports log cores imports.toList ∧ ∀ core ∈ cores, Under log core parent.before := by
  obtain ⟨c, recv⟩ := route.importTable _ sent
  obtain ⟨evs, eq, hrs⟩ := (table_facts _ _ _ _ _ _ _ c.success).rows
  rw [Received, eq] at recv
  obtain ⟨stop, hstop, hrecv⟩ := List.mem_flatMap.mp recv
  let rows := c.trace.getD #[]
  let r (i : Nat) := frameAt rows c.pv i
  have hstop : stop < rows.size := List.mem_range.mp hstop
  have hrow (i : Nat) (hi : i < rows.size) : row Generated.air42 s.params (r i) = some (evs i) :=
    hrs i hi
  have sub (j : Nat) (hj : j < rows.size) (event : Event) (he : event ∈ evs j) : event ∈ es := by
    apply route.local_included
    apply c.included
    rw [eq, List.mem_flatMap]
    exact ⟨j, List.mem_range.mpr hj, he⟩
  have bit (j : Nat) (hj : j < rows.size) :
      cell (r j).cur 0 + cell (r j).cur 1 = 0 ∨ cell (r j).cur 0 + cell (r j).cur 1 = 1 :=
    row_bit (hrow j hj) (e := .add (.cur 0) (.cur 1)) (by decide)
  have endBit : cell (r stop).cur 1 = 0 ∨ cell (r stop).cur 1 = 1 :=
    row_bit (hrow stop hstop) (e := .cur 1) (by decide)
  have matched := receive_register (hrow stop hstop) hrecv (recv := endInteraction)
    (flag := .cur 1) (by decide +kernel) endBit
  have msg := congrArg (fun event : Event => event.1.2) matched
  simp only [emit, endInteraction, List.map_append, (emit_cols _ _ _).1] at msg
  obtain ⟨rootEq, stateEq⟩ := List.append_inj msg (by simpa using outSize.1.symm)
  have endLive : cell (r stop).cur 1 = 1 := by
    have cnt := congrArg Prod.snd matched
    change -cell (r stop).cur 1 = -1 at cnt
    grind
  have endCount : cell (r stop).cur 3 = cell (r stop).cur 2 := by
    have hz := row_zero (hrow stop hstop)
      (e := .mul (.cur 1) (.sub (.cur 3) (.cur 2))) (by decide)
    simp only [total, endLive, one_mul] at hz
    grind
  have liveValue (a b : F) (ha : a = 1 ∨ b = 1) (hb : a + b = 0 ∨ a + b = 1)
      (ba : a = 0 ∨ a = 1) (bb : b = 0 ∨ b = 1) : a + b = 1 := by
    rcases ba with rfl | rfl <;> rcases bb with rfl | rfl <;> simp_all
  have live (j : Nat) (hj : j ≤ stop) : cell (r j).cur 0 + cell (r j).cur 1 = 1 := by
    induction d : stop - j using Nat.strong_induction_on generalizing j with
    | ind d ih =>
      have bits := bit j (by omega)
      have ba : cell (r j).cur 0 = 0 ∨ cell (r j).cur 0 = 1 :=
        row_bit (hrow j (by omega)) (e := .cur 0) (by decide)
      have bb : cell (r j).cur 1 = 0 ∨ cell (r j).cur 1 = 1 :=
        row_bit (hrow j (by omega)) (e := .cur 1) (by decide)
      apply liveValue _ _ _ bits ba bb
      by_cases last : j = stop
      · exact .inr (last ▸ endLive)
      · left
        have hn := ih (stop - (j + 1)) (by omega) (j + 1) (by omega) rfl
        have next := next_frame (pv := c.pv) (by omega : j + 1 < rows.size)
        apply live_back (hrow j (by omega)) (not_last (by omega : j + 1 < rows.size))
        change (r j).next = (r (j + 1)).cur at next
        rw [next]
        exact hn
  have suffix (j : Nat) (hj : j ≤ stop) :
      ∃ cores, cores.length = stop - j ∧
        Absorb log (cols (r j).cur 13 8) cores imports.toList ∧
        (∀ core ∈ cores, Under log core (cols (r j).cur 5 8)) ∧
        cols (r j).cur 5 8 = parent.before ∧
        cell (r j).cur 3 + ofNat (stop - j) = cell (r j).cur 2 := by
    induction d : stop - j using Nat.strong_induction_on generalizing j with
    | ind d ih =>
      by_cases same : j = stop
      · subst j
        simp only [Nat.sub_self] at d
        refine ⟨[], d, ?_, by simp, rootEq, ?_⟩
        · rw [stateEq]
          exact .done
        · rw [← d, show ofNat 0 = (0 : F) from rfl, add_zero, endCount]
      · have ht : j + 1 < rows.size := by omega
        have next := next_frame (pv := c.pv) ht
        change (r j).next = (r (j + 1)).cur at next
        have item : cell (r j).cur 0 = 1 :=
          live_back (hrow j (by omega)) (not_last ht) (by rw [next]; exact live (j + 1) (by omega))
        obtain ⟨loggedStep, opened, prevRoot, index, total⟩ :=
          import_step size logged route.hashes route.paths (hrow j (by omega)) (sub j (by omega))
            item (not_last ht)
        rw [next] at loggedStep prevRoot index total
        obtain ⟨cores, len, folded, all, root, counter⟩ :=
          ih (stop - (j + 1)) (by omega) (j + 1) (by omega) rfl
        refine ⟨cols (r j).cur 21 8 :: cores, by simp only [List.length_cons, len]; omega,
          .step loggedStep folded, ?_, prevRoot.symm.trans root, ?_⟩
        · intro core mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact opened
          · rw [← prevRoot]
            exact all core mem
        · rw [index, total, add_assoc] at counter
          have addOne : 1 + ofNat (stop - (j + 1)) = ofNat (stop - j) := by
            apply Fin.ext
            have he : 1 + (stop - (j + 1)) = stop - j := by omega
            simp only [ofNat, Fin.val_add, Fin.val_one, Fin.val_ofNat]
            rw [Nat.add_mod_mod, he]
          simpa only [addOne, d] using counter
  obtain ⟨cores, len, folded, all, root, counter⟩ := suffix 0 (Nat.zero_le _)
  have first : (r 0).first = true := rfl
  have startZero : cell (r 0).cur 3 = 0 := by
    have hz := row_zero (hrow 0 (by omega))
      (e := .mul .first (.mul (.add (.cur 0) (.cur 1)) (.cur 3))) (by decide)
    simp only [total, first, ite_true, one_mul, live 0 (Nat.zero_le _)] at hz
    exact hz
  have header := header_call route.hashes (hrow 0 (by omega)) (sub 0 (by omega)) first
  rw [startZero, zero_add, ← len] at counter
  rw [← counter] at header
  exact ⟨cores, .step header folded, fun core mem => root ▸ all core mem⟩

#print axioms import_stream_sound

end VLean.L
