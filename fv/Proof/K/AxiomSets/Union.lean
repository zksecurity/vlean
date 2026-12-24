import Proof.K.AxiomSets.Union.Subset

/-! Backwards membership semantics of the checked `AxiomUnion` request.
The digest shortcuts reuse the logged empty or destination opening, even
for opaque records. A non-shortcut check uses the full open source length. -/

set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] VLean.K.setupParams
namespace VLean.K.AxiomSets.Union

open Swirl LevelMax Expressions ExportCore

local notation "c" => Swirl.Expr.cur

def AxiomUnion (events : List Event) (out a b d : F) : Prop :=
  ((38, [out, a, b, d]), (1 : F)) ∈ events

/-- The negative slots used by the union AIR's empty digest comparison. -/
def EmptySigned (params : Array F) : Prop :=
  ∀ i < 8, cell params (353 + 2 * i) = -cell params (352 + 2 * i)

theorem empty_signed_of_run {p : Equiv.Perm EndToEnd.Block} {params : Array F}
    {start finish seen : Finset EndToEnd.Block}
    (run : (some params, finish) ∈ support ((simulateQ (EndToEnd.forward p) setupParams).run start))
    (le : finish ⊆ seen) : EmptySigned params := by
  obtain ⟨_, signed, _⟩ := setupParams_header80_zero_of_mem_support run le
  intro i hi
  have slots := signed ⟨i, hi⟩
  have index : 353 + 2 * i = 16 * 22 + 2 * i + 1 := by omega
  simp [index, cell, slots.1, slots.2]

/-- An opening of the actual record for an ID, with members in the bound. -/
def OpensBelow (events : List Event) (log : J0.Log) (id : F) (bound : List J0.Digest) : Prop :=
  ∃ len flag digest addresses, Reads events id len flag digest ∧
    Opens log addresses digest ∧ addresses.Pairwise (· < ·) ∧ addresses ⊆ bound

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {r : Frame}

private theorem remaining_succ (base j : Nat) (hj : j < 4) :
    remaining base (j + 1) = minus (remaining base j) (c (comparisonBase base j + 23)) := by
  interval_cases j <;> rfl

private theorem comparison_sound {base j : Nat}
    (zeros : ∀ i < 8, ∀ e ∈ comparisonZeros base j i, total params r e = 0)
    (ne : cell r.cur (comparisonBase base j + 23) ≠ 0) :
    ∀ i < 8, total params r (difference base j i) = 0 := by
  have checked (n : Nat) (active : cell r.cur (comparisonBase base j + 3 * n + 2) ≠ 0)
      (hn : n < 8) : ∀ i ≤ n, total params r (difference base j i) = 0 := by
    induction n with
    | zero =>
      intro i hi
      have : i = 0 := by omega
      subst i
      have test := zeros 0 hn _ (List.mem_append_left _ List.mem_cons_self)
      have product := zeros 0 hn _ (List.mem_append_right _ List.mem_cons_self)
      simp only [Nat.mul_zero, Nat.add_zero, ite_true, total] at test product active
      have nz : total params r (remaining base j) * cell r.cur (comparisonBase base j) ≠ 0 := by
        intro h
        rw [h] at product
        exact active (by grind)
      have factors := not_or.mp (mt (babyBear_mul_eq_zero _ _).mpr nz)
      exact ((babyBear_mul_eq_zero _ _).mp (((babyBear_mul_eq_zero _ _).mp test).resolve_left factors.1)).resolve_right factors.2
    | succ n ih =>
      let slot := comparisonBase base j + 3 * (n + 1)
      have test := zeros (n + 1) hn _ (List.mem_append_left _ List.mem_cons_self)
      have product := zeros (n + 1) hn _ (List.mem_append_right _ List.mem_cons_self)
      simp only [Nat.succ_ne_zero, ite_false, total] at test product
      change cell r.cur (slot - 1) * cell r.cur slot - cell r.cur (slot + 2) = 0 at product
      have nz : cell r.cur (slot - 1) * cell r.cur slot ≠ 0 := by
        intro h
        rw [h] at product
        exact active (by grind)
      have factors := not_or.mp (mt (babyBear_mul_eq_zero _ _).mpr nz)
      intro i hi
      by_cases last : i = n + 1
      · subst i
        exact ((babyBear_mul_eq_zero _ _).mp (((babyBear_mul_eq_zero _ _).mp test).resolve_left factors.1)).resolve_right factors.2
      · have idx : slot - 1 = comparisonBase base j + 3 * n + 2 := by dsimp [slot]; omega
        exact ih (idx ▸ factors.1) (by omega) i (by omega)
  intro i hi
  exact checked 7 ne (by decide) i (by omega)

private theorem comparison_digest {base j : Nat} (signed : EmptySigned params)
    (zeros : ∀ i < 8, ∀ e ∈ comparisonZeros base j i, total params r e = 0)
    (ne : cell r.cur (comparisonBase base j + 23) ≠ 0) :
    rowDigest r (base + 2) =
      if j = 0 then paramDigest params 352 else rowDigest r (base + 2 + 34 * j) := by
  have diff := comparison_sound zeros ne
  by_cases zero : j = 0
  · subst j
    rw [ite_eq_left rfl]
    apply List.ext_getElem (by simp [rowDigest, paramDigest])
    intro i hi _
    have small : i < 8 := by simpa [rowDigest] using hi
    have eq := diff i small
    change cell params (353 + 2 * i) + cell r.cur (base + 2 + i) = 0 at eq
    rw [signed i small] at eq
    simp only [rowDigest, paramDigest, List.getElem_map, List.getElem_range]
    grind
  · rw [ite_eq_right zero]
    apply List.ext_getElem (by simp [rowDigest])
    intro i hi _
    have small : i < 8 := by simpa [rowDigest] using hi
    have eq := diff i small
    simp only [difference, ite_eq_right zero, minus, total] at eq
    simp only [rowDigest, List.getElem_map, List.getElem_range]
    grind

private theorem block_read {base : Nat} {id : Swirl.Expr}
    (row : Live events unionRow params r) (listed : recordRead id base ∈ unionRow.requests) :
    Reads events (total params r id) (cell r.cur base) (cell r.cur (base + 1)) (rowDigest r (base + 2)) := by
  have active : cell r.cur 0 = 1 := row.selected
  simpa only [Reads, recordRead, List.map_cons, total, words_eval] using row.request listed active

private theorem block_semantics {base : Nat} {source a b d : Swirl.Expr}
    (row : Live events unionRow params r) (signed : EmptySigned params)
    (site : (base, source, a, b, d) ∈ unionBlocks) :
    rowDigest r (base + 2) = paramDigest params 352 ∨
    rowDigest r (base + 2) = rowDigest r (base + 36) ∨
    rowDigest r (base + 2) = rowDigest r (base + 70) ∨
    rowDigest r (base + 2) = rowDigest r (base + 104) ∨
    cell r.cur (base + 1) = 1 ∧ AxiomSubset events (total params r source)
      (total params r a) (total params r b) (total params r d) (cell r.cur base) := by
  classical
  by_cases sameEmpty : rowDigest r (base + 2) = paramDigest params 352
  · exact .inl sameEmpty
  by_cases sameA : rowDigest r (base + 2) = rowDigest r (base + 36)
  · exact .inr (.inl sameA)
  by_cases sameB : rowDigest r (base + 2) = rowDigest r (base + 70)
  · exact .inr (.inr (.inl sameB))
  by_cases sameD : rowDigest r (base + 2) = rowDigest r (base + 104)
  · exact .inr (.inr (.inr (.inl sameD)))
  have off (j : Nat) (hj : j < 4) : cell r.cur (comparisonBase base j + 23) = 0 := by
    by_contra active
    have eq := comparison_digest signed (fun i hi e he => row.zero e
      (List.mem_flatMap.mpr ⟨_, site, List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨j, List.mem_range.mpr hj, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, he⟩⟩)⟩)) active
    interval_cases j
    · exact sameEmpty eq
    · exact sameA (by simpa using eq)
    · exact sameB (by simpa using eq)
    · exact sameD (by simpa using eq)
  have active (j : Nat) (hj : j ≤ 4) : total params r (remaining base j) = 1 := by
    induction j with
    | zero => exact row.selected
    | succ j ih =>
      rw [remaining_succ base j (by omega)]
      simp only [minus, total, ih (by omega), off j (by omega)]
      decide
  have opened := row.zero _ (List.mem_flatMap.mpr ⟨_, site, List.mem_cons_self⟩)
  change total params r (requiresOpen base) = 0 at opened
  simp only [requiresOpen, total, active 4 (by decide), Fin.one_mul] at opened
  have req := row.request (by
    exact List.mem_flatMap.mpr ⟨_, site, by simp⟩ :
    subsetRead base source a b d ∈ unionRow.requests) (active 4 (by decide))
  exact .inr (.inr (.inr (.inr ⟨by grind, by simpa only [AxiomSubset, subsetRead,
    List.map_cons, List.map_nil, total] using req⟩)))

private theorem source_of_block {base : Nat} {source a b d : Swirl.Expr} {bound : List J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : checkPrefixOrder key = true) (requests : checkRequests key = true)
    (setup : SetupLogged params log) (signed : EmptySigned params) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (row : Live events unionRow params r)
    (site : (base, source, a, b, d) ∈ unionBlocks)
    (ha : OpensBelow events log (total params r a) bound)
    (hb : OpensBelow events log (total params r b) bound)
    (hd : OpensBelow events log (total params r d) bound) :
    OpensBelow events log (total params r source) bound := by
  have sourceRead := block_read row (List.mem_flatMap.mpr ⟨_, site, List.mem_cons_self⟩)
  have aRead := block_read row (List.mem_flatMap.mpr ⟨_, site, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have bRead := block_read row (List.mem_flatMap.mpr ⟨_, site,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have dRead := block_read row (List.mem_flatMap.mpr ⟨_, site,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
  obtain ⟨_, _, da, as, ha, ao, asorted, amem⟩ := ha
  obtain ⟨_, _, db, bs, hb, bo, bsorted, bmem⟩ := hb
  obtain ⟨_, _, dd, ds, hd, do_, dsorted, dmem⟩ := hd
  have ae : da = rowDigest r (base + 36) := (reads_agree batch inventory order ha aRead).2.2
  have be : db = rowDigest r (base + 70) := (reads_agree batch inventory order hb bRead).2.2
  have de : dd = rowDigest r (base + 104) := (reads_agree batch inventory order hd dRead).2.2
  rcases block_semantics row signed site with empty | same | same | same | ⟨opened, sent⟩
  · exact ⟨_, _, _, [], sourceRead, empty ▸ setup.empty, .nil, by simp⟩
  · exact ⟨_, _, _, as, sourceRead, (same.trans ae.symm) ▸ ao, asorted, amem⟩
  · exact ⟨_, _, _, bs, sourceRead, (same.trans be.symm) ▸ bo, bsorted, bmem⟩
  · exact ⟨_, _, _, ds, sourceRead, (same.trans de.symm) ▸ do_, dsorted, dmem⟩
  have full : Reads events (total params r source) (cell r.cur base) 1 (rowDigest r (base + 2)) :=
    opened ▸ sourceRead
  obtain ⟨addresses, opening, sorted, mem⟩ :=
    subset_of_request batch inventory order prefixOrder requests setup compress good full sent
      (fun _ h => amem (member_of_opening batch inventory order prefixOrder requests compress good ha ao h))
      (fun _ h => bmem (member_of_opening batch inventory order prefixOrder requests compress good hb bo h))
      (fun _ h => dmem (member_of_opening batch inventory order prefixOrder requests compress good hd do_ h))
  exact ⟨_, _, _, addresses, full, opening, sorted, mem⟩

/-- An opening of the actual union output bounds a logged opening of each
input. Equality shortcuts also cover closed inputs and a closed output. -/
theorem union_of_request {out a b d len flag : F} {digest : J0.Digest} {bound : List J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : checkPrefixOrder key = true) (requests : checkRequests key = true)
    (setup : SetupLogged params log) (signed : EmptySigned params) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (sent : AxiomUnion events out a b d)
    (read : Reads events out len flag digest) (opening : Opens log bound digest)
    (sorted : bound.Pairwise (· < ·)) :
    OpensBelow events log a bound ∧ OpensBelow events log b bound ∧ OpensBelow events log d bound := by
  obtain ⟨r, row, eq⟩ := receive_single batch (by decide : 38 ≠ 2) (Bool.and_eq_true_iff.mp requests).2 sent
  simp only [unionRow, List.map_cons, List.map_nil, total, List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := eq
  have upper : OpensBelow events log (cell r.cur 1) bound :=
    ⟨len, flag, digest, bound, read, opening, sorted, fun _ h => h⟩
  have zeroRead := block_read row (by decide : recordRead (.lit 0) 73 ∈ unionRow.requests)
  have empty : OpensBelow events log 0 bound :=
    ⟨_, _, _, [], zeroRead, (empty_of_read batch inventory setup zeroRead).2, .nil, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · exact source_of_block (base := 5)
      batch inventory order prefixOrder requests setup signed compress good row
      (by decide : (5, c 2, c 1, .lit 0, .lit 0) ∈ unionBlocks) upper empty empty
  · exact source_of_block (base := 141)
      batch inventory order prefixOrder requests setup signed compress good row
      (by decide : (141, c 3, c 1, .lit 0, .lit 0) ∈ unionBlocks) upper empty empty
  · exact source_of_block (base := 277)
      batch inventory order prefixOrder requests setup signed compress good row
      (by decide : (277, c 4, c 1, .lit 0, .lit 0) ∈ unionBlocks) upper empty empty

/-- The fourth comparison checks the converse inclusion. With a logged
output opening, membership is exactly membership in one of the inputs. -/
theorem union_exact_of_request {out a b d len flag : F} {digest : J0.Digest}
    {bound : List J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : checkPrefixOrder key = true) (requests : checkRequests key = true)
    (setup : SetupLogged params log) (signed : EmptySigned params) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (sent : AxiomUnion events out a b d)
    (read : Reads events out len flag digest) (opening : Opens log bound digest)
    (sorted : bound.Pairwise (· < ·)) :
    ∃ (as bs ds : List J0.Digest) (al af bl bf dl df : F) (ad bd dd : J0.Digest),
      Reads events a al af ad ∧ Opens log as ad ∧ as.Pairwise (· < ·) ∧
      Reads events b bl bf bd ∧ Opens log bs bd ∧ bs.Pairwise (· < ·) ∧
      Reads events d dl df dd ∧ Opens log ds dd ∧ ds.Pairwise (· < ·) ∧
      ∀ x, x ∈ bound ↔ x ∈ as ∨ x ∈ bs ∨ x ∈ ds := by
  obtain ⟨⟨al, af, ad, as, ar, ao, asorted, amem⟩,
    ⟨bl, bf, bd, bs, br, bo, bsorted, bmem⟩, ⟨dl, df, dd, ds, dr, do_, dsorted, dmem⟩⟩ :=
    union_of_request batch inventory order prefixOrder requests setup signed compress good sent read opening sorted
  obtain ⟨r, row, eq⟩ :=
    receive_single batch (by decide : 38 ≠ 2) (Bool.and_eq_true_iff.mp requests).2 sent
  simp only [unionRow, List.map_cons, List.map_nil, total, List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := eq
  have ha : OpensBelow events log (cell r.cur 2) (as ++ bs ++ ds) :=
    ⟨al, af, ad, as, ar, ao, asorted, fun _ h => List.mem_append_left _ (List.mem_append_left _ h)⟩
  have hb : OpensBelow events log (cell r.cur 3) (as ++ bs ++ ds) :=
    ⟨bl, bf, bd, bs, br, bo, bsorted, fun _ h => List.mem_append_left _ (List.mem_append_right _ h)⟩
  have hd : OpensBelow events log (cell r.cur 4) (as ++ bs ++ ds) :=
    ⟨dl, df, dd, ds, dr, do_, dsorted, fun _ h => List.mem_append_right _ h⟩
  obtain ⟨_, _, outDigest, addresses, outRead, outOpening, _, covers⟩ :=
    source_of_block batch inventory order prefixOrder requests setup signed compress good row
      (by decide : (413, c 1, c 2, c 3, c 4) ∈ unionBlocks) ha hb hd
  have same := (reads_agree batch inventory order read outRead).2.2
  have sameList := opening.unique good (same.symm ▸ outOpening)
  refine ⟨as, bs, ds, al, af, bl, bf, dl, df, ad, bd, dd,
    ar, ao, asorted, br, bo, bsorted, dr, do_, dsorted, fun x => ⟨?_, ?_⟩⟩
  · intro mem
    have inside : x ∈ as ++ bs ++ ds := covers (sameList ▸ mem)
    simpa only [List.mem_append, or_assoc] using inside
  · rintro (mem | mem | mem)
    · exact amem mem
    · exact bmem mem
    · exact dmem mem

end VLean.K.AxiomSets.Union
