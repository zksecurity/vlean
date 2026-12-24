import Proof.K.AxiomSets.Layout

set_option autoImplicit false
namespace VLean.K.AxiomSets

open Swirl LevelMax ExportCore Expressions

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def Reads (events : List Event) (id len opened : F) (digest : J0.Digest) : Prop :=
  ((34, id :: len :: opened :: digest), (1 : F)) ∈ events

def ReadsPrefix (events : List Event) (id index : F) (last digest : J0.Digest) : Prop :=
  ((35, id :: index :: last ++ digest), (1 : F)) ∈ events

theorem words_eval (params : Array F) (r : Frame) (start : Nat) :
    (words start).map (total params r) = rowDigest r start :=
  read_row params r start

theorem equalWords_sound {params : Array F} {r : Frame} {gate : Swirl.Expr}
    {start : Nat} {rhs : Nat → Swirl.Expr}
    (on : total params r gate = 1)
    (zeros : ∀ poly ∈ equalWords gate start rhs, total params r poly = 0) :
    rowDigest r start = (List.range 8).map (fun i => total params r (rhs i)) := by
  apply List.ext_getElem (by simp [rowDigest])
  intro i hi _
  have small : i < 8 := by simpa [rowDigest] using hi
  have eq := zeros _ (List.mem_map.mpr ⟨i, List.mem_range.mpr small, rfl⟩)
  simp only [total, on, Fin.one_mul] at eq
  simp only [rowDigest, List.getElem_map, List.getElem_range]
  grind

theorem zeroTest_sound {params : Array F} {r : Frame} {gate x : Swirl.Expr}
    {indicator inverse : Nat} (on : total params r gate = 1)
    (zeros : ∀ poly ∈ zeroTest gate x indicator inverse, total params r poly = 0) :
    cell r.cur indicator = if total params r x = 0 then 1 else 0 := by
  have a := zeros _ (List.mem_cons_self (a := gate *ₑ (x *ₑ c indicator)))
  have b := zeros _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [total, minus, on, Fin.one_mul] at a b
  split
  · next eq => rw [eq] at b; grind
  · next ne => exact ((babyBear_mul_eq_zero _ _).mp a).resolve_left ne

theorem read_event {events : List Event} {m : Member} {params : Array F} {r : Frame}
    (row : Live events m params r) {id len opened digest : Nat}
    (listed : setRead id len opened digest ∈ m.requests) (live : cell r.cur 0 = 1) :
    Reads events (cell r.cur id) (cell r.cur len) (cell r.cur opened) (rowDigest r digest) := by
  simpa only [Reads, setRead, List.map_cons, total, words_eval] using row.request listed live

theorem receive_single {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {m : Member} {msg : List F}
    (batch : Batch key params pvs heights traces events) (internal : bus ≠ 2)
    (inv : checkBus key bus [m] = true) (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ r, Live events m params r ∧ msg = m.message.map (total params r) := by
  obtain ⟨_, listed, r, row, eq⟩ := receive batch internal inv sent
  cases List.mem_singleton.mp listed
  exact ⟨r, row, eq⟩

/-- An open store ends at the prefix of its declared length. A closed
record carries an opaque digest and has length zero in the store. -/
structure StoreFacts (events : List Event) (params : Array F) (id len opened : F)
    (digest : J0.Digest) : Prop where
  idBound : id.val < 2 ^ 28
  lenBound : len.val < 2 ^ 28
  flag : opened = 0 ∨ opened = 1
  closedLength : opened = 0 → len = 0
  zeroId : id = 0 → digest = paramDigest params 352
  openEmpty : opened = 1 → len = 0 → digest = paramDigest params 352
  openNonempty : opened = 1 → len ≠ 0 → ∃ last, ReadsPrefix events id len last digest ∧ last.length = 8

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {id len opened index : F} {digest last : J0.Digest}

theorem store_of_read (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (sent : Reads events id len opened digest) :
    StoreFacts events params id len opened digest := by
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inv).1).1
  obtain ⟨r, row, eq⟩ := receive_single batch (by decide : 34 ≠ 2) inv sent
  simp only [store, setRead, List.map_cons, total, words_eval, List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  have live : cell r.cur 0 = 1 := row.selected
  have flag : cell r.cur 10 = 0 ∨ cell r.cur 10 = 1 := by
    have z := row.gated (poly := c 10 *ₑ predExpr (c 10)) (by decide)
    simp only [total, predExpr, babyBear_mul_eq_zero] at z
    grind
  have openGate : cell r.cur 19 = cell r.cur 10 := by
    have z := row.zero _ (by decide : (c 0 *ₑ c 10 -ₑ c 19) ∈ store.zeros)
    simp only [total, live, Fin.one_mul] at z
    grind
  have emptyId := zeroTest_sound (x := c 1) (indicator := 20) (inverse := 21)
    (params := params) (r := r) (gate := c 0) live
    (fun p hp => row.zero p (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))))))))
  have zeroLen (on : cell r.cur 10 = 1) :
      cell r.cur 23 = if cell r.cur 7 = 0 then 1 else 0 := by
    apply zeroTest_sound (gate := c 19) (x := c 7) (inverse := 24)
    · simpa only [total, openGate] using on
    · intro p hp
      exact row.zero _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hp))))
  have nonempty : cell r.cur 25 = cell r.cur 19 * (1 - cell r.cur 23) := by
    have z := row.zero _ (by decide : (c 19 *ₑ minus (k 1) (c 23) -ₑ c 25) ∈ store.zeros)
    simp only [total, minus] at z
    grind
  have toEmpty (gate : Swirl.Expr) (on : total params r gate = 1)
      (listed : ∀ p ∈ equalWords gate 11 (fun i => .param (352 + 2 * i)), p ∈ store.zeros) :
      rowDigest r 11 = paramDigest params 352 :=
    equalWords_sound on (fun p hp => row.zero p (listed p hp))
  refine ⟨row.bound (value := c 1) (lo := 3) (hi := 4) List.mem_cons_self,
    row.bound (value := c 7) (lo := 8) (hi := 9) (List.mem_cons_of_mem _ List.mem_cons_self), flag, ?_, ?_, ?_, ?_⟩
  · intro off
    have z := row.zero _ (by decide : (minus (c 0) (c 19) *ₑ c 7) ∈ store.zeros)
    simpa [total, minus, live, openGate, off] using z
  · intro h
    apply toEmpty (c 22)
    · have z := row.zero _ (by decide : (c 0 *ₑ c 20 -ₑ c 22) ∈ store.zeros)
      simp only [total, live, Fin.one_mul, h] at z emptyId ⊢
      simp only [ite_true] at emptyId
      grind
    · intro p hp
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))))
  · intro on h
    have zero := zeroLen on
    rw [ite_eq_left h] at zero
    have no : cell r.cur 25 = 0 := by rw [nonempty, zero]; grind
    apply toEmpty (minus (c 19) (c 25))
    · simp [total, minus, openGate, on, no]
    · intro p hp
      exact List.mem_append_left _ (List.mem_append_right _ hp)
  · intro on h
    have yes : cell r.cur 25 = 1 := by
      rw [nonempty, zeroLen on, ite_eq_right h, openGate, on]
      decide
    have eq : rowDigest r 11 = rowDigest r 34 := equalWords_sound (params := params) (r := r) (gate := c 25) (start := 11)
      (rhs := fun i => c (34 + i)) yes (fun p hp => row.zero p (List.mem_append_right _ hp))
    refine ⟨rowDigest r 26, ?_, by simp [rowDigest]⟩
    rw [eq]
    have request := row.request (by decide : storePrefix ∈ store.requests) yes
    simp only [List.map_cons, List.map_append, total, words_eval] at request
    exact request

/-- Recover a logged feed-forward call from the exported difference limbs. -/
theorem step_logged {m : Member} {r : Frame} {left : Limbs} {right out : Nat}
    {gate : Swirl.Expr} (row : Live events m params r)
    (listed : stepRegister left right out gate ∈ m.requests)
    (on : total params r gate = 1) (compress : UnitCompressLogged log events)
    (negative : ∀ start, left = .params start →
      ∀ i < 8, cell params (start + 2 * i + 1) = -cell params (start + 2 * i)) :
    (⟨left.read params r, rowDigest r right, rowDigest r out⟩ : J0.Call) ∈ log := by
  let raw := (List.range 8).map (fun i => total params r (match left with
    | .row start => minus (c (out + i)) (c (start + i))
    | .params start => .add (.param (start + 2 * i + 1)) (c (out + i))))
  have sent : ((2, left.read params r ++ rowDigest r right ++ raw), (1 : F)) ∈ events := by
    have request := row.request listed on
    simp only [List.map_append, words_eval, List.map_map, Function.comp_def] at request
    exact request
  have width : (left.read params r).length = 8 := by cases left <;> simp [Limbs.read, Limbs.exprs]
  have restored : List.zipWith (· + ·) raw (left.read params r) = rowDigest r out := by
    apply List.ext_getElem (by simp [width, raw, rowDigest])
    intro i hi _
    have bound : i < 8 := by simpa [width, raw] using hi
    cases left with
    | row start =>
      simp only [read_row, raw, rowDigest, List.getElem_zipWith, List.getElem_map, List.getElem_range,
        total, minus]
      grind
    | params start =>
      simp only [read_params, raw, rowDigest, paramDigest, List.getElem_zipWith, List.getElem_map,
        List.getElem_range, total, negative start rfl i bound]
      grind
  rw [← restored]
  exact compress _ _ _ width (by simp [rowDigest]) (by simp [raw]) sent

end VLean.K.AxiomSets
