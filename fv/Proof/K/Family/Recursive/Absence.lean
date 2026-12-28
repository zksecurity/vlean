import Proof.K.Family.Recursive.Closing
import Proof.Families.RecursiveWalkUniform

/-! Unit requests on LocalAbsent (162), LocalArrayAbsent (163) and
LocalsArrayAbsent (164): the listed locals do not occur in the listed terms.
The separation of recursive fields in docs/rules.md §9.3 uses them. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl Core Core.Families Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Judgment.Stuck (array_nil array_snoc)
open LevelNorm (on)
open Nested.Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : LevelNorm.Member}

/-- A zero test whose two equations hold only under a second gate. Its
products are held in columns of their own. -/
theorem gated_test (live : Active params events m r) {gate p q b b' : Nat} {v : Swirl.Expr}
    (on : cell r.cur gate = 1)
    (zero : c m.selector *ₑ c gate *ₑ c p ∈ m.zeros)
    (one : c m.selector *ₑ c gate *ₑ (c q -ₑ (k 1 +ₑ c b *ₑ k (-1))) ∈ m.zeros)
    (left : LevelNorm.on m.selector (v *ₑ c b -ₑ c p) ∈ m.zeros)
    (right : LevelNorm.on m.selector (v *ₑ c b' -ₑ c q) ∈ m.zeros) :
    (total params r v = 0 → cell r.cur b = 1) ∧ (total params r v ≠ 0 → cell r.cur b = 0) := by
  have z := live.zero zero
  have o := live.zero one
  have l := live.poly left
  have g := live.poly right
  simp only [total, live.live, on, Fin.one_mul] at z o l g
  constructor
  · intro same
    rw [same] at g
    grind
  · intro ne
    rw [z, sub_zero] at l
    exact ((babyBear_mul_eq_zero _ _).mp l).resolve_left ne

/-- The same test on a tag. -/
theorem gated_tag (live : Active params events m r) {gate p q b b' col : Nat} {tag : F}
    (on : cell r.cur gate = 1)
    (zero : c m.selector *ₑ c gate *ₑ c p ∈ m.zeros)
    (one : c m.selector *ₑ c gate *ₑ (c q -ₑ (k 1 +ₑ c b *ₑ k (-1))) ∈ m.zeros)
    (left : LevelNorm.on m.selector ((k (-tag) +ₑ c col) *ₑ c b -ₑ c p) ∈ m.zeros)
    (right : LevelNorm.on m.selector ((k (-tag) +ₑ c col) *ₑ c b' -ₑ c q) ∈ m.zeros) :
    (cell r.cur col = tag → cell r.cur b = 1) ∧ (cell r.cur col ≠ tag → cell r.cur b = 0) := by
  have test := gated_test live on zero one left right
  simp only [total] at test
  exact ⟨fun same => test.1 (by rw [same]; grind), fun ne => test.2 (by grind)⟩

/-- A request whose count is the row's selector times a gate. -/
theorem gated_request (live : Active params events m r) {bus : Nat} {message : List Swirl.Expr}
    {gate : Swirl.Expr} (mem : ⟨bus, message, c m.selector *ₑ gate, 1⟩ ∈ m.reads)
    (on : total params r gate = 1) : ((bus, message.map (total params r)), (1 : F)) ∈ events := by
  have sent := live.send mem
  simp only [emit, total, live.live, on] at sent
  exact sent

def ReadsLocalAbsent (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {x e : F}, ((162, [x, e]), (1 : F)) ∈ events → usesLocal x.val (readExpr d traces e) = false

/-- With the term's bound above the depth, the row tests every kind that
could hold the local and asks for its parts. -/
theorem localAbsent_open (store : Store key params pvs heights traces events d)
    (live : Active params events localAbsent r) (inner : cell r.cur 21 = 1)
    (below : ∀ {x e : F}, sizeOf (readExpr d traces e) < sizeOf (readExpr d traces (cell r.cur 6)) →
      ((162, [x, e]), (1 : F)) ∈ events → usesLocal x.val (readExpr d traces e) = false) :
    usesLocal (cell r.cur 3).val (readExpr d traces (cell r.cur 6)) = false := by
  have fvar := gated_tag live (gate := 21) (p := 45) (q := 46) (b := 22) (b' := 23)
    (col := 7) (tag := 1) inner (by decide) (by decide) (by decide) (by decide)
  have app := gated_tag live (gate := 21) (p := 49) (q := 50) (b := 27) (b' := 28)
    (col := 7) (tag := 4) inner (by decide) (by decide) (by decide) (by decide)
  have lam := gated_tag live (gate := 21) (p := 51) (q := 52) (b := 30) (b' := 31)
    (col := 7) (tag := 5) inner (by decide) (by decide) (by decide) (by decide)
  have pi := gated_tag live (gate := 21) (p := 53) (q := 54) (b := 33) (b' := 34)
    (col := 7) (tag := 6) inner (by decide) (by decide) (by decide) (by decide)
  have letE := gated_tag live (gate := 21) (p := 55) (q := 56) (b := 36) (b' := 37)
    (col := 7) (tag := 7) inner (by decide) (by decide) (by decide) (by decide)
  have proj := gated_tag live (gate := 21) (p := 57) (q := 58) (b := 39) (b' := 40)
    (col := 7) (tag := 8) inner (by decide) (by decide) (by decide) (by decide)
  have mfvar := live.poly (e := c 21 *ₑ c 22 -ₑ c 24) (by decide)
  have mapp := live.poly (e := c 21 *ₑ c 27 -ₑ c 29) (by decide)
  have mlam := live.poly (e := c 21 *ₑ c 30 -ₑ c 32) (by decide)
  have mpi := live.poly (e := c 21 *ₑ c 33 -ₑ c 35) (by decide)
  have mlet := live.poly (e := c 21 *ₑ c 36 -ₑ c 38) (by decide)
  have mproj := live.poly (e := c 21 *ₑ c 39 -ₑ c 41) (by decide)
  simp only [total, inner, Fin.one_mul] at mfvar mapp mlam mpi mlet mproj
  have mapp : cell r.cur 29 = cell r.cur 27 := by grind
  have mlam : cell r.cur 32 = cell r.cur 30 := by grind
  have mpi : cell r.cur 35 = cell r.cur 33 := by grind
  have mlet : cell r.cur 38 = cell r.cur 36 := by grind
  have mproj : cell r.cur 41 = cell r.cur 39 := by grind
  have first (on : cell r.cur 29 + cell r.cur 32 + cell r.cur 35 + cell r.cur 38 = 1) :
      ((162, [cell r.cur 3, cell r.cur 8]), (1 : F)) ∈ events :=
    gated_request live (message := [c 3, c 8]) (gate := c 29 +ₑ c 32 +ₑ c 35 +ₑ c 38) (by decide) on
  have second (on : cell r.cur 29 + cell r.cur 32 + cell r.cur 35 + cell r.cur 38 = 1) :
      ((162, [cell r.cur 3, cell r.cur 9]), (1 : F)) ∈ events :=
    gated_request live (message := [c 3, c 9]) (gate := c 29 +ₑ c 32 +ₑ c 35 +ₑ c 38) (by decide) on
  have third (on : cell r.cur 38 + cell r.cur 41 = 1) :
      ((162, [cell r.cur 3, cell r.cur 10]), (1 : F)) ∈ events :=
    gated_request live (message := [c 3, c 10]) (gate := c 38 +ₑ c 41) (by decide) on
  rw [mapp, mlam, mpi, mlet] at first second
  rw [mlet, mproj] at third
  obtain ⟨row, entry, ht, hx, hy, hz⟩ := Nested.Apps.expr_at store live (start := 6) (by decide)
  change cell row 9 = cell r.cur 7 at ht
  change cell row 10 = cell r.cur 8 at hx
  change cell row 11 = cell r.cur 9 at hy
  change cell row 12 = cell r.cur 10 at hz
  unfold construct at entry
  simp only [ht, hx, hy, hz] at entry
  split at entry
  case h_2 tag =>
    have tag : cell r.cur 7 = 1 := Fin.ext tag
    rw [fvar.1 tag] at mfvar
    have on : cell r.cur 24 = 1 := by grind
    have test := gated_test live (gate := 24) (p := 47) (q := 48) (b := 25) (b' := 26)
      (v := c 3 *ₑ k (-1) +ₑ c 8) on (by decide) (by decide) (by decide) (by decide)
    have off := live.zero (e := c 0 *ₑ c 24 *ₑ c 25) (by decide)
    have sel : cell r.cur 0 = 1 := live.live
    simp only [total, on, sel, Fin.one_mul] at test off
    have apart : cell r.cur 3 ≠ cell r.cur 8 := by
      intro same
      have hit := test.1 (by rw [same]; grind)
      exact (by decide : (0 : F) ≠ 1) (off.symm.trans hit)
    rw [entry]
    simp only [usesLocal, beq_eq_false_iff_ne]
    exact fun same => apart (Fin.ext same)
  case h_5 tag =>
    have tag : cell r.cur 7 = 4 := Fin.ext tag
    have app := app.1 tag
    have lam := lam.2 (by rw [tag]; decide)
    have pi := pi.2 (by rw [tag]; decide)
    have letE := letE.2 (by rw [tag]; decide)
    rw [app, lam, pi, letE] at first second
    rw [entry]
    simp only [usesLocal, Bool.or_eq_false_iff]
    exact ⟨below (by rw [entry]; simp +arith) (first (by decide)),
      below (by rw [entry]; simp +arith) (second (by decide))⟩
  case h_6 tag =>
    have tag : cell r.cur 7 = 5 := Fin.ext tag
    have lam := lam.1 tag
    have app := app.2 (by rw [tag]; decide)
    have pi := pi.2 (by rw [tag]; decide)
    have letE := letE.2 (by rw [tag]; decide)
    rw [app, lam, pi, letE] at first second
    rw [entry]
    simp only [usesLocal, Bool.or_eq_false_iff]
    exact ⟨below (by rw [entry]; simp +arith) (first (by decide)),
      below (by rw [entry]; simp +arith) (second (by decide))⟩
  case h_7 tag =>
    have tag : cell r.cur 7 = 6 := Fin.ext tag
    have pi := pi.1 tag
    have app := app.2 (by rw [tag]; decide)
    have lam := lam.2 (by rw [tag]; decide)
    have letE := letE.2 (by rw [tag]; decide)
    rw [app, lam, pi, letE] at first second
    rw [entry]
    simp only [usesLocal, Bool.or_eq_false_iff]
    exact ⟨below (by rw [entry]; simp +arith) (first (by decide)),
      below (by rw [entry]; simp +arith) (second (by decide))⟩
  case h_8 tag =>
    have tag : cell r.cur 7 = 7 := Fin.ext tag
    have letE := letE.1 tag
    have app := app.2 (by rw [tag]; decide)
    have lam := lam.2 (by rw [tag]; decide)
    have pi := pi.2 (by rw [tag]; decide)
    have proj := proj.2 (by rw [tag]; decide)
    rw [app, lam, pi, letE] at first second
    rw [letE, proj] at third
    rw [entry]
    simp only [usesLocal, Bool.or_eq_false_iff]
    exact ⟨⟨below (by rw [entry]; simp +arith) (first (by decide)),
      below (by rw [entry]; simp +arith) (second (by decide))⟩,
      below (by rw [entry]; simp +arith) (third (by decide))⟩
  case h_9 tag =>
    have tag : cell r.cur 7 = 8 := Fin.ext tag
    have proj := proj.1 tag
    have letE := letE.2 (by rw [tag]; decide)
    rw [letE, proj] at third
    rw [entry]
    simp only [usesLocal]
    exact below (by rw [entry]; simp +arith) (third (by decide))
  case h_10 =>
    rw [entry]
    generalize (d.readNat _ _ _).val = lit
    cases lit
    rfl
  all_goals
    rw [entry]
    rfl

theorem readsLocalAbsent (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) : ReadsLocalAbsent d traces events := by
  intro x e sent
  induction size : sizeOf (readExpr d traces e) using Nat.strong_induction_on generalizing x e with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 162) (members := [localAbsent]) (by simp [rules]))
      (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    subst among
    have payload : [cell r.cur 3, cell r.cur 6] = [x, e] := payload
    simp only [List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl⟩ := payload
    have bool := live.poly (e := c 16 *ₑ (k (-1) +ₑ c 16)) (by decide)
    have same := live.column (col := 15) (rhs := c 16) (by decide)
    have gate := live.column (col := 15) (rhs := c 21) (by decide)
    simp only [total] at bool same gate
    rcases babyBear_bit (cell r.cur 16) (by grind) with off | on
    · have attr := attributes_read store (live.expr (start := 6) (by decide))
      have small := (Arrays.entry_bounds store.batch store.expressions
        (live.expr (start := 6) (by decide)).fields).2
      have diff := live.bound (s := ⟨c 0 *ₑ (k 1 +ₑ c 16 *ₑ k (-1)), c 3 +ₑ c 12 *ₑ k (-1), 19, 20⟩)
        (by decide) (by simp [total, off, show cell r.cur 0 = 1 from live.live])
      apply localClearAbove
      rw [attr.2.1]
      exact le28 small diff (by simp only [total]; grind)
    · exact localAbsent_open store live (gate.symm.trans (same.trans on))
        fun smaller request => ih _ (size ▸ smaller) request rfl

theorem readsArrayAbsent (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) {x xs : F}
    (sent : ((163, [x, xs]), (1 : F)) ∈ events) :
    ∀ a ∈ Arrays.readArray d traces xs, usesLocal x.val a = false := by
  induction n : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
    generalizing x xs with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 163) (members := [localArrayAbsent]) (by simp [rules]))
      (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    subst among
    simp only [localArrayAbsent, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at payload
    obtain ⟨rfl, rfl⟩ := payload
    have bool := live.poly (e := c 13 *ₑ (k (-1) +ₑ c 13)) (by decide)
    have same := live.column (col := 7) (rhs := c 13) (by decide)
    simp only [total] at bool same
    rcases babyBear_bit (cell r.cur 13) (by grind) with off | on
    · rw [array_nil live store (start := 6) (by decide) (same.trans off)]
      simp
    · have snoc := array_snoc live store (start := 6) (prior := 8) (entry := 9) (by decide)
        (same.trans on) rfl rfl
      have prior := ih _ (by rw [← n, snoc]; simp [total])
        (gated_request live (message := [c 3, c 8]) (gate := c 13) (by decide) on) rfl
      have last := readsLocalAbsent store checked
        (gated_request live (message := [c 3, c 9]) (gate := c 13) (by decide) on)
      rw [snoc]
      intro a mem
      rcases List.mem_append.mp mem with before | new
      · exact prior a before
      · rw [List.mem_singleton] at new
        subst new
        exact last

/-- No listed local occurs in a listed term. -/
def ClearLocals (locals xs : List VLean.Expr) : Prop :=
  ∀ depth A, .fvar depth A ∈ locals → ∀ a ∈ xs, usesLocal depth a = false

def ReadsClearLocals (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {locals xs : F}, ((164, [locals, xs]), (1 : F)) ∈ events →
    ClearLocals (Arrays.readArray d traces locals) (Arrays.readArray d traces xs)

theorem readsClearLocals (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) : ReadsClearLocals d traces events := by
  intro locals xs sent
  induction n : (Arrays.readArray d traces locals).length using Nat.strong_induction_on
    generalizing locals xs with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 164) (members := [localsArrayAbsent]) (by simp [rules]))
      (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    subst among
    simp only [localsArrayAbsent, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at payload
    obtain ⟨rfl, rfl⟩ := payload
    have bool := live.poly (e := c 17 *ₑ (k (-1) +ₑ c 17)) (by decide)
    have same := live.column (col := 4) (rhs := c 17) (by decide)
    simp only [total] at bool same
    rcases babyBear_bit (cell r.cur 17) (by grind) with off | on
    · rw [array_nil live store (start := 3) (by decide) (same.trans off)]
      exact fun _ _ mem => (List.not_mem_nil mem).elim
    · have snoc := array_snoc live store (start := 3) (prior := 5) (entry := 6) (by decide)
        (same.trans on) rfl rfl
      have prior := ih _ (by rw [← n, snoc]; simp [total])
        (gated_request live (message := [c 5, c 10]) (gate := c 17) (by decide) on) rfl
      have last := readsArrayAbsent store checked
        (gated_request live (message := [c 19, c 10]) (gate := c 17) (by decide) on)
      have fields := gated_request live (bus := 3)
        (message := [c 6, c 18, c 19, c 20, c 21, c 22, c 23, c 24, c 25]) (gate := c 17)
        (by decide) on
      have kind := live.zero (e := c 2 *ₑ c 17 *ₑ (c 18 -ₑ k 1)) (by decide)
      have sel : cell r.cur 2 = 1 := live.live
      simp only [total, sel, on, Fin.one_mul] at kind
      have kind : cell r.cur 18 = 1 := by grind
      obtain ⟨row, entry, ht, hx, hy⟩ := store.read_ctor fields
      simp only [total] at entry ht hx hy
      have entry : readExpr d traces (cell r.cur 6) =
          .fvar (cell r.cur 19).val (readExpr d traces (cell r.cur 20)) := by
        simpa [construct, ht, hx, hy, kind] using entry
      rw [snoc, entry]
      intro depth A mem
      rcases List.mem_append.mp mem with before | new
      · exact prior depth A before
      · simp only [List.mem_singleton, VLean.Expr.fvar.injEq] at new
        obtain ⟨rfl, rfl⟩ := new
        exact last

/-- A fold row asks for the test only when both arrays are nonempty. The
gate is the product of the two tags. -/
theorem clearLocals_of_gate (live : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (reads : ReadsClearLocals d traces events)
    {locals xs product gate : Nat} (first : arrayRecord m.selector locals ∈ m.reads)
    (second : arrayRecord m.selector xs ∈ m.reads)
    (mul : on m.selector (c (locals+1) *ₑ c (xs+1) -ₑ c product) ∈ m.zeros)
    (copy : LevelNorm.eq m.selector product (c gate) ∈ m.zeros)
    (request : ⟨164, [c locals, c xs], c m.selector *ₑ c gate, 1⟩ ∈ m.reads) :
    ClearLocals (Arrays.readArray d traces (cell r.cur locals))
      (Arrays.readArray d traces (cell r.cur xs)) := by
  have mul := live.poly mul
  have copy := live.column copy
  simp only [total] at mul copy
  have bit {start : Nat} (mem : arrayRecord m.selector start ∈ m.reads) :
      cell r.cur (start+1) = 0 ∨ cell r.cur (start+1) = 1 := by
    rcases (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
      (live.record mem)).2.2.2 with ⟨off, _⟩ | ⟨on, _⟩
    · exact .inl off
    · exact .inr on
  rcases bit first with off | one
  · rw [array_nil live store first off]
    exact fun _ _ mem => (List.not_mem_nil mem).elim
  · rcases bit second with off | two
    · rw [array_nil live store second off]
      exact fun _ _ _ _ mem => (List.not_mem_nil mem).elim
    · rw [one, two] at mul
      exact reads (gated_request live (message := [c locals, c xs]) (gate := c gate) request
        (by simp only [total]; grind))

theorem abstractLocal_clear {depth selected : Nat} {e : VLean.Expr}
    (clear : usesLocal depth e = false) (index : Nat) :
    usesLocal depth (abstractLocal selected index e) = false := by
  induction e generalizing index with
  | fvar at_ A =>
    simp only [abstractLocal]
    split
    · rfl
    · exact clear
  | _ => simp_all [abstractLocal, usesLocal]

/-- Closing a walked field over its argument domains adds no local. -/
theorem closeArguments_clear {depth : Nat} (args : List VLean.Expr) {domains : List VLean.Expr}
    {terminal : VLean.Expr} (domainsClear : ∀ D ∈ domains, usesLocal depth D = false)
    (clear : usesLocal depth terminal = false) :
    usesLocal depth (closeArguments args domains terminal) = false := by
  induction args generalizing domains with
  | nil => cases domains <;> simpa [closeArguments] using clear
  | cons x args ih =>
    cases domains with
    | nil => cases x <;> simpa [closeArguments] using clear
    | cons D domains =>
      have rest := ih (domains := domains) fun D' mem => domainsClear D'
        (List.mem_cons_of_mem _ mem)
      cases x
      case fvar at_ A =>
        simp only [closeArguments, usesLocal, Bool.or_eq_false_iff]
        exact ⟨domainsClear D List.mem_cons_self, abstractLocal_clear rest 0⟩
      all_goals simpa [closeArguments] using rest

end VLean.K.Family.Recursive
