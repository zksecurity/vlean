import Proof.K.Family.Recursive.Absence
import Proof.K.Family.Recursive.Target
import Proof.K.Point.Term

/-! The parts that both recursive rows of the fold share: rank bounds from
the matched providers, the optional reduction of the opened cursor, the
opened telescope and the view of the field. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl Core Core.Families Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request tagTests)
open LevelNorm (on eq natural)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : LevelNorm.Member} {Γ : Context} {b : Block}
  {annotations : Nat → Option Nat}

/-- Every matched telescope rank is small: its provider splits it. -/
theorem telescope_rank (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {t block ps raw start xs ds out rank : F}
    (sent : ((76, [t, block, ps, raw, start, xs, ds, out, rank]), (1 : F)) ∈ events) :
    rank.val < 2 ^ 28 := by
  obtain ⟨m, among, r, live, payload⟩ := provider_of_request batch
    (checkInventory_bus checked (bus := 76) (members := telescopeMembers) (by simp [rules]))
    (by decide) sent
  simp only [telescopeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    (simp only [telescopeNil, telescopeSnoc, telescope, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at payload
     obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := payload)
  · exact live.natBound (col := 45) (by decide)
  · exact live.natBound (col := 190) (by decide)

/-- Every matched fold rank is small: its provider splits it. -/
theorem fold_rank (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    {block recs ps levels pre motives least fields domains hyps calls recursive flag rank : F}
    (sent : ((69, [block, recs, ps, levels, pre, motives, least, fields, domains, hyps, calls,
      recursive, flag, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, among, r, live, payload⟩ := provider_of_request batch
    (checkInventory_bus checked (bus := 69) (members := hypsMembers) (by simp [rules]))
    (by decide) sent
  simp only [hypsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl <;>
    (simp only [hypsNil, hypsPlain, hypsRecursive, hypsErased, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at payload
     obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := payload)
  · exact live.natBound (col := 83) (by decide)
  · exact live.natBound (col := 132) (by decide)
  · exact live.natBound (col := 304) (by decide)
  · exact live.natBound (col := 164) (by decide)

/-- The rank of a request made under a gate is below the row's rank. -/
theorem gated_child_lt (live : Active params events m r) {parent child lo hi : Nat}
    {gate : Swirl.Expr} (own : natural m.selector parent ∈ m.splits)
    (diff : ⟨gate, Judgment.Normal.childDifference parent child, lo, hi⟩ ∈ m.splits)
    (on : total params r gate = 1) (small : (cell r.cur child).val < 2 ^ 28) :
    (cell r.cur child).val < (cell r.cur parent).val :=
  (Range.lt28 small (live.natBound own) (live.bound diff on)
    (Range.strictDifferenceMatches_sound (diff := Judgment.Normal.childDifference parent child)
      (left := c child) (right := c parent)
      (by simp [Range.strictDifferenceMatches, Judgment.Normal.childDifference,
        Judgment.Normal.previous]))).1

/-- The meaning of the fold's telescope requests, at ranks below a limit. The
request has no shared parameters, starts at index zero and uses the raw mode
0, so it is the non-raw opening of a closed-over term. -/
def ReadsTelescope (annotations : Nat → Option Nat) (Γ : Context) (d : Decoders)
    (traces : List (Option Trace)) (events : List Event) (limit : Nat) : Prop :=
  ∀ {t block none xs ds out rank : F},
    ((76, [t, block, none, 0, 0, xs, ds, out, rank]), (1 : F)) ∈ events →
    rank.val < limit → Arrays.readArray d traces none = [] →
    Opens annotations Γ false 0 (readExpr d traces t) (Arrays.readArray d traces xs)
      (Arrays.readArray d traces ds) (readExpr d traces out)

theorem ReadsTelescope.mono {limit limit' : Nat}
    (h : ReadsTelescope annotations Γ d traces events limit) (le : limit' ≤ limit) :
    ReadsTelescope annotations Γ d traces events limit' :=
  fun sent lt nil => h sent (lt.trans_le le) nil

/-- The cursor is the terminal, or a `Red` provider of smaller rank reduces
one to the other. The row skips the request only at equal indices. -/
theorem reduces_of_row (live : Active params events m r)
    (routing : Judgment.Routing key params pvs traces events) {parent : Nat}
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur parent).val)
    {cursor terminal same inverse gate child lo hi : Nat}
    (own : natural m.selector parent ∈ m.splits)
    (test : ∀ e ∈ tagTests m.selector (c cursor +ₑ c terminal *ₑ k (-1)) same inverse, e ∈ m.zeros)
    (copy : on m.selector (k 1 +ₑ c same *ₑ k (-1) -ₑ c gate) ∈ m.zeros)
    (diff : ⟨c m.selector *ₑ c gate, Judgment.Normal.childDifference parent child, lo, hi⟩ ∈
      m.splits)
    (request : ⟨20, [c cursor, c terminal, c child], c m.selector *ₑ c gate, 1⟩ ∈ m.reads) :
    Reduces Γ (readExpr d traces (cell r.cur cursor))
      (readExpr d traces (cell r.cur terminal)) := by
  have test := live.test test
  have copy := live.poly copy
  simp only [total] at copy
  by_cases eq : cell r.cur cursor = cell r.cur terminal
  · exact .inl (by rw [eq])
  · have ne : total params r (c cursor +ₑ c terminal *ₑ k (-1)) ≠ 0 := by
      simp only [total]
      grind
    rw [ite_eq_right ne] at test
    have on : cell r.cur gate = 1 := by rw [test] at copy; grind
    have sent := gated_request live request (by simpa only [total] using on)
    simp only [List.map_cons, List.map_nil, total] at sent
    obtain ⟨small, provider⟩ := routing.ranked (bus := 20)
      (pre := [cell r.cur cursor, cell r.cur terminal]) (by simp [JudgmentRouting.IsJudgmentBus])
      sent
    exact .inr (below.red (gated_child_lt live own diff (by simp [total, live.live, on]) small)
      provider)

/-- The helper relations of the fold, each on the unit requests of one bus. -/
structure Helpers (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop where
  occurs : ReadsOccurs d traces events
  application : ReadsApplication d traces events
  uniform : ReadsUniform d traces events
  order : ∀ {xs depth : F}, ((64, [xs, depth]), (1 : F)) ∈ events →
    LocalsAfter (Arrays.readArray d traces xs) depth.val
  independent : ∀ {xs block : F}, ((80, [xs, block, 0]), (1 : F)) ∈ events →
    ∀ a ∈ Arrays.readArray d traces xs, Occurs a (Arrays.readArray d traces block) false
  closePi : ∀ {e args out : F}, ((62, [e, args, out]), (1 : F)) ∈ events →
    ClosePi Abs (readExpr d traces e) (Arrays.readArray d traces args) (readExpr d traces out)
  closeLam : ∀ {e args out : F}, ((63, [e, args, out]), (1 : F)) ∈ events →
    CloseLam Abs (readExpr d traces e) (Arrays.readArray d traces args) (readExpr d traces out)
  clear : ReadsClearLocals d traces events
  concat : Judgment.Stuck.ReadsConcat d traces events
  apps : Judgment.Quotient.ReadsApps d traces events

/-- The view of a field whose domain contains the block. -/
theorem fieldView (helpers : Helpers d traces events)
    {block recs levels : F} (keyed : Keyed d traces b block recs levels)
    {domain ps args least none domains cursor terminal rank : F} {limit : Nat}
    (telescopes : ReadsTelescope annotations Γ d traces events limit)
    (occurs : ((47, [domain, block, 1]), (1 : F)) ∈ events)
    (uniform : ((77, [domain, block, ps, levels]), (1 : F)) ∈ events)
    (order : ((64, [args, least]), (1 : F)) ∈ events)
    (opened : ((76, [domain, block, none, 0, 0, args, domains, cursor, rank]), (1 : F)) ∈ events)
    (before : rank.val < limit) (nil : Arrays.readArray d traces none = [])
    (reduces : Reduces Γ (readExpr d traces cursor) (readExpr d traces terminal))
    (independent : ((80, [domains, block, 0]), (1 : F)) ∈ events) :
    MutualFieldView annotations Γ b (Arrays.readArray d traces ps) least.val
      (readExpr d traces domain) (readExpr d traces terminal) (Arrays.readArray d traces args)
      (Arrays.readArray d traces domains) (readExpr d traces cursor) where
  occurs := keyed.formers.occurs (ReadsOccurs.present helpers.occurs occurs)
  uniform := keyed.levels ▸ keyed.formers.uniform (helpers.uniform uniform)
  order := helpers.order order
  opens := telescopes opened before nil
  reduces := reduces
  independentDomains := fun a mem => keyed.formers.occurs (helpers.independent independent a mem)

/-- Each recursive field is a listed field, and no later walked field uses
its local. This is the invariant of the rows' separation tests. -/
def Separated (fields walked recursive : List VLean.Expr) : Prop :=
  walked.length = fields.length ∧ ∀ depth A, VLean.Expr.fvar depth A ∈ recursive →
    ∃ i : Nat, fields[i]? = some (VLean.Expr.fvar depth A) ∧
      ∀ (j : Nat) (D : VLean.Expr), i < j → walked[j]? = some D → usesLocal depth D = false

theorem Separated.nil : Separated [] [] [] := ⟨rfl, fun _ _ mem => (List.not_mem_nil mem).elim⟩

/-- The step of a field whose walked type avoids all recursive fields so far. -/
theorem Separated.snoc {fields walked recursive : List VLean.Expr} {x D : VLean.Expr}
    (h : Separated fields walked recursive)
    (clear : ∀ depth A, VLean.Expr.fvar depth A ∈ recursive → usesLocal depth D = false) :
    Separated (fields ++ [x]) (walked ++ [D]) recursive := by
  refine ⟨by simp [h.1], fun depth A mem => ?_⟩
  obtain ⟨i, at_, later⟩ := h.2 depth A mem
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at_
  refine ⟨i, by rw [List.getElem?_append_left inside]; exact at_, fun j E lt found => ?_⟩
  by_cases old : j < walked.length
  · rw [List.getElem?_append_left old] at found
    exact later j E lt found
  · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at found
    have hit : E = D := by
      cases gap : j - walked.length with
      | zero => rw [gap] at found; simpa using found.symm
      | succ n => rw [gap] at found; simp at found
    exact hit ▸ clear depth A mem

/-- The step of a recursive field, which joins the recursive list. -/
theorem Separated.snocRecursive {fields walked recursive : List VLean.Expr} {x D : VLean.Expr}
    (h : Separated fields walked recursive)
    (clear : ∀ depth A, VLean.Expr.fvar depth A ∈ recursive → usesLocal depth D = false) :
    Separated (fields ++ [x]) (walked ++ [D]) (recursive ++ [x]) := by
  have step := h.snoc (x := x) clear
  refine ⟨step.1, fun depth A mem => ?_⟩
  rcases List.mem_append.mp mem with old | new
  · exact step.2 depth A old
  · rw [List.mem_singleton] at new
    refine ⟨fields.length, by simp [new], fun j E lt found => ?_⟩
    have inside := (List.getElem?_eq_some_iff.mp found).1
    simp [h.1] at inside
    omega

theorem fvb_le_arrayFvb {x : VLean.Expr} {xs : List VLean.Expr} (mem : x ∈ xs) :
    x.fvb ≤ arrayFvb xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    change x.fvb ≤ max y.fvb (arrayFvb ys)
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left _ _
    · exact (ih tail).trans (Nat.le_max_right _ _)

/-- Ordered locals are pairwise distinct. -/
theorem nodup_of_order {xs : List VLean.Expr} {depth : Nat} (h : LocalsAfter xs depth) :
    xs.Nodup := by
  induction h with
  | locals_after_nil => exact List.nodup_nil
  | locals_after_snoc p a _ at_ ordered _ _ ih =>
    refine List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun x mem y last same => ?_⟩
    rw [List.mem_singleton] at last
    subst last same
    have le := (fvb_le_arrayFvb mem).trans ordered
    change at_ + 1 ≤ at_ at le
    omega

/-- The separation of docs/rules.md §9.3 and U4. The constructor row requests
the order of its fields and the test on its result indices. -/
theorem Separated.separation {fields walked recursive indices : List VLean.Expr} {depth : Nat}
    (h : Separated fields walked recursive) (order : LocalsAfter fields depth)
    (result : ClearLocals recursive indices) :
    RecursiveSeparation fields walked recursive indices := by
  refine ⟨fun i j at_ A D found mem lt later => ?_, fun at_ A mem => result at_ A mem⟩
  obtain ⟨i', found', clear⟩ := h.2 at_ A mem
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp found
  have same : i = i' :=
    (List.Nodup.getElem?_inj inside (nodup_of_order order)).mp (found.trans found'.symm)
  exact clear j D (same ▸ lt) later

end VLean.K.Family.Recursive
