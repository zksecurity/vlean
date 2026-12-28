import Proof.K.Range.Counts
import Batteries.Tactic.OpenPrivate

/-! An index of all interactions by bus. Most static checks walk over every
interaction of the key and test only those on one bus. They also ask whether
an interaction's count is a bit, which searches the constraints of its AIR.
The index answers both questions once. -/

set_option autoImplicit false

namespace VLean.K.Load
open Swirl
open private bitProduct gatedBitProduct directBit from Proof.K.Compression.Counts
open private withoutOne gatedComplementBit from Proof.K.Range.Counts

/-- One interaction, with the answers to the two count tests. -/
structure Site where
  air : Air
  register : Nat
  interaction : Interaction
  request : Bool
  single : Bool

/-- The site that belongs to an interaction. -/
def Site.of (a : Air) (n : Nat) (it : Interaction) : Site :=
  ⟨a, n, it, Range.requestCountBit a.zeros it.count, Compression.countBit a.zeros it.count⟩

/-! ## Count tests

A search of the constraints is replaced by the position of its result. -/

private theorem any_at {zeros : List Expr} {p : Expr → Bool} (i : Nat)
    (h : (zeros[i]?).any p = true) : zeros.any p = true := by
  obtain ⟨z, get, hz⟩ := (Option.any_eq_true _ _).mp h
  exact List.any_eq_true.mpr ⟨z, List.mem_of_getElem? get, hz⟩

theorem single_direct {zeros : List Expr} {count : Expr} (i : Nat)
    (h : (zeros[i]?).any (bitProduct count) = true) : Compression.countBit zeros count = true := by
  simp only [Compression.countBit, directBit, any_at i h, Bool.true_or]

theorem single_gated {zeros : List Expr} {col : Nat} {count : Expr} (i j : Nat)
    (hi : (zeros[i]?).any (bitProduct (.cur col)) = true)
    (hj : (zeros[j]?).any (gatedBitProduct (.cur col) count) = true) :
    Compression.countBit zeros (.mul (.cur col) count) = true := by
  simp only [Compression.countBit, Compression.gatedBit, directBit, any_at i hi, any_at j hj,
    Bool.and_self, Bool.or_true]

theorem request_single {zeros : List Expr} {count : Expr} (h : Compression.countBit zeros count = true) :
    Range.requestCountBit zeros count = true := by
  simp only [Range.requestCountBit, h, Bool.or_true, Bool.true_or]

theorem request_complement {zeros : List Expr} {gate count : Expr} (i : Nat)
    (h : Compression.countBit zeros gate = true)
    (hi : (zeros[i]?).any (fun z => decide (z = .mul gate (.mul count (withoutOne count)))) = true) :
    Range.requestCountBit zeros (.mul gate count) = true := by
  have mem : .mul gate (.mul count (withoutOne count)) ∈ zeros := by
    obtain ⟨z, get, hz⟩ := (Option.any_eq_true _ _).mp hi
    exact of_decide_eq_true hz ▸ List.mem_of_getElem? get
  simp only [Range.requestCountBit, gatedComplementBit, h, mem, decide_true, Bool.and_self, Bool.or_true]

theorem request_one (zeros : List Expr) (one : F) (h : Nat.beq one.val 1 = true) :
    Range.requestCountBit zeros (.lit one) = true := by
  have : one = 1 := Fin.ext (Nat.beq_eq.mp h)
  subst this
  simp [Range.requestCountBit]

/-! ## The index -/

/-- `sites` lists the interactions `its` of `a`, which start at register `n`. -/
inductive Listed (a : Air) : Nat → List Interaction → List Site → Prop
  | nil (n : Nat) : Listed a n [] []
  | cons {n bus : Nat} {message : List Expr} {count : Expr} {weight : Nat} {request single : Bool}
      {its : List Interaction} {sites : List Site}
      (requested : Range.requestCountBit a.zeros count = request)
      (counted : Compression.countBit a.zeros count = single)
      (rest : Listed a (Nat.succ n) its sites) :
      Listed a n (⟨bus, message, count, weight⟩ :: its)
        (⟨a, n, ⟨bus, message, count, weight⟩, request, single⟩ :: sites)

theorem Listed.append {a : Air} {n k m : Nat} {xs ys : List Interaction} {ss ts : List Site}
    (first : Listed a n xs ss) (length : List.length xs = k) (next : n + k = m)
    (second : Listed a m ys ts) : Listed a n (xs ++ ys) (ss ++ ts) := by
  subst length next
  induction first with
  | nil n => exact second
  | cons r c _ ih =>
    refine .cons r c (ih ?_)
    rw [List.length_cons, Nat.add_comm (List.length _), ← Nat.add_assoc] at second
    exact second

theorem Listed.mem {a : Air} {n : Nat} {its : List Interaction} {sites : List Site}
    (listed : Listed a n its sites) {i : Nat} {it : Interaction} (get : its[i]? = some it) :
    Site.of a (n + i) it ∈ sites := by
  induction listed generalizing i with
  | nil => simp at get
  | @cons n bus message count weight request single its sites r c _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst get r c
      exact List.mem_cons_self
    | succ i =>
      refine List.mem_cons_of_mem _ ?_
      have := ih (i := i) (by simpa using get)
      rwa [Nat.succ_add, ← Nat.add_succ] at this

/-- `sites` lists all interactions of the AIRs. -/
inductive ListedAll : List Air → List Site → Prop
  | nil : ListedAll [] []
  | cons {a : Air} {airs : List Air} {ss ts : List Site} (first : Listed a 0 a.interactions ss)
      (rest : ListedAll airs ts) : ListedAll (a :: airs) (ss ++ ts)

theorem ListedAll.mem {airs : List Air} {sites : List Site} (listed : ListedAll airs sites)
    {a : Air} (inside : a ∈ airs) {i : Nat} {it : Interaction} (get : a.interactions[i]? = some it) :
    Site.of a i it ∈ sites := by
  induction listed with
  | nil => cases inside
  | cons first _ ih =>
    rcases List.mem_cons.mp inside with rfl | inside
    · exact List.mem_append_left _ (by simpa using first.mem get)
    · exact List.mem_append_right _ (ih inside)

/-- The sites of one bus. -/
abbrev Group := Nat × List Site

/-- Every site is in the group of its bus. -/
def Covers (sites : List Site) (groups : List Group) : Prop :=
  ∀ s ∈ sites, ∃ g ∈ groups, s.interaction.bus = g.1 ∧ s ∈ g.2

theorem Covers.bus {sites : List Site} (b : Nat)
    (same : (sites.all fun s => Nat.beq s.interaction.bus b) = true) : Covers sites [(b, sites)] :=
  fun s h => ⟨_, List.mem_cons_self, Nat.beq_eq.mp (List.all_eq_true.mp same s h), h⟩

theorem Covers.split {sites low high : List Site} {gs hs : List Group} (m : Nat)
    (below : sites.filter (fun s => Nat.ble s.interaction.bus m) = low)
    (above : sites.filter (fun s => Bool.not (Nat.ble s.interaction.bus m)) = high)
    (first : Covers low gs) (second : Covers high hs) : Covers sites (gs ++ hs) := by
  intro s h
  subst below above
  cases le : Nat.ble s.interaction.bus m with
  | true =>
    obtain ⟨g, hg, found⟩ := first s (List.mem_filter.mpr ⟨h, le⟩)
    exact ⟨g, List.mem_append_left _ hg, found⟩
  | false =>
    obtain ⟨g, hg, found⟩ := second s (List.mem_filter.mpr ⟨h, by rw [le]; rfl⟩)
    exact ⟨g, List.mem_append_right _ hg, found⟩

/-- Every interaction of the AIRs is in the group of its bus. -/
def Indexed (airs : List Air) (groups : List Group) : Prop :=
  ∀ a ∈ airs, ∀ n it, a.interactions[n]? = some it →
    ∃ g ∈ groups, it.bus = g.1 ∧ Site.of a n it ∈ g.2

theorem ListedAll.indexed {airs : List Air} {sites : List Site} {groups : List Group}
    (listed : ListedAll airs sites) (covers : Covers sites groups) : Indexed airs groups :=
  fun _ ha _ _ get => covers _ (listed.mem ha get)

/-! ## Scans -/

/-- A test of an interaction, given its register and the two count tests. -/
abbrev Test := Air → Nat → Interaction → Bool → Bool → Bool

/-- Run a test on the buses that it does not skip. -/
def scan (groups : List Group) (skip : Nat → Bool) (test : Test) : Bool :=
  groups.all fun g => skip g.1 ||
    g.2.all fun s => test s.air s.register s.interaction s.request s.single

section
variable {airs : List Air} {groups : List Group} {skip : Nat → Bool} {test : Test}

private theorem scan_sound (indexed : Indexed airs groups)
    (idle : ∀ a n it r k, skip it.bus = true → test a n it r k = true)
    (pass : scan groups skip test = true) {a : Air} (inside : a ∈ airs) {n : Nat} {it : Interaction}
    (get : a.interactions[n]? = some it) :
    test a n it (Range.requestCountBit a.zeros it.count) (Compression.countBit a.zeros it.count) = true := by
  obtain ⟨g, hg, bus, mem⟩ := indexed a inside n it get
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp pass g hg) with skipped | run
  · exact idle _ _ _ _ _ (bus ▸ skipped)
  · exact List.all_eq_true.mp run _ mem

theorem scan_all {t : Air → Interaction → Bool → Bool → Bool} (indexed : Indexed airs groups)
    (idle : ∀ a it r k, skip it.bus = true → t a it r k = true)
    (pass : scan groups skip (fun a _ => t a) = true) :
    (airs.all fun a => a.interactions.all fun it =>
      t a it (Range.requestCountBit a.zeros it.count) (Compression.countBit a.zeros it.count)) = true := by
  refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun it hi => ?_
  obtain ⟨n, get⟩ := List.getElem?_of_mem hi
  exact scan_sound indexed (fun a _ => idle a) pass ha get

/-- The same scan for a check that exempts some AIRs. -/
theorem scan_except {t : Air → Interaction → Bool → Bool → Bool} {exempt : Air → Bool}
    (indexed : Indexed airs groups) (idle : ∀ a it r k, skip it.bus = true → t a it r k = true)
    (pass : scan groups skip (fun a _ it r k => exempt a || t a it r k) = true) :
    (airs.all fun a => exempt a || a.interactions.all fun it =>
      t a it (Range.requestCountBit a.zeros it.count) (Compression.countBit a.zeros it.count)) = true := by
  refine List.all_eq_true.mpr fun a ha => ?_
  cases h : exempt a with
  | true => rfl
  | false =>
    refine List.all_eq_true.mpr fun it hi => ?_
    obtain ⟨n, get⟩ := List.getElem?_of_mem hi
    have := scan_sound indexed (test := fun a _ it r k => exempt a || t a it r k)
      (fun a _ it r k s => by rw [idle a it r k s, Bool.or_true]) pass ha get
    simpa only [h, Bool.false_or] using this

theorem scan_zip (indexed : Indexed airs groups)
    (idle : ∀ a n it r k, skip it.bus = true → test a n it r k = true)
    (pass : scan groups skip test = true) :
    (airs.all fun a => a.interactions.zipIdx.all fun x =>
      test a x.2 x.1 (Range.requestCountBit a.zeros x.1.count) (Compression.countBit a.zeros x.1.count)) =
        true := by
  refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun x hx => ?_
  exact scan_sound indexed idle pass ha (List.mem_zipIdx_iff_getElem?.mp hx)

end

end VLean.K.Load
