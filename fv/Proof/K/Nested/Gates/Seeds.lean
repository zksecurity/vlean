import Proof.K.Nested.Gates.Requests
import Proof.K.Nested.Recursor.Reads

/-! NpSeedAll: the loop over the classes of the certificate.

Every class below the bound is either a member class, read from `NpCls` with
a nonzero member code, or has an `NpSeedOk` record. The loop gives these
requests. With the entries of the class table and the meaning of `NpSeedOk`
it gives the `seeds` clause of the relaxed certificate. -/

set_option autoImplicit false
namespace VLean.K.Nested.Gates
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (provider_of_request)
open Recursor (memberCode EntryReads)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b f : F}

/-- Class `i` has an `NpCls` record with a nonzero member code. -/
def MemberClass (events : List Event) (b f i : F) : Prop :=
  ∃ ind lvls ds npc ni code nc ty, Sent events 232 [b, f, i, ind, lvls, ds, npc, ni, code, nc, ty] ∧ code ≠ 0

/-- Class `i` is a member class or has an `NpSeedOk` record. -/
def Seeded (events : List Event) (b f i : F) : Prop := MemberClass events b f i ∨ Sent events 302 [b, f, i]

/-- `NpSeedAll(n)`: every class below `n` is covered. -/
theorem seedAll_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {n : F} (sent : Sent events 416 [b, f, n]) :
    ∀ i : F, i.val < n.val → Seeded events b f i := by
  induction size : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ :=
      provider_of_request batch (checkedBus checked (bus := 416) (rows := bus416) (by simp [buses])) (by decide) sent
    simp only [bus416, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _] = _ at msg
      simp only [total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl⟩ := msg
      subst size
      intro i lt
    · exact (Nat.not_lt_zero _ lt).elim
    · have next := valAddOne (live.natBound (col := 63) (by decide))
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
      · exact ih _ (by omega : (cell r.cur 63).val < _)
          (live.request (bus := 416) (message := [c 56, c 79, c 63]) (by decide)) rfl i below
      · rw [Fin.ext same]
        have test := live.test (value := c 121) (bit := 127) (inverse := 128) (by decide)
        have off : cell r.cur 127 = 0 := live.poly (e := c 127) (by decide)
        refine .inl ⟨_, _, _, _, _, cell r.cur 121, _, _, live.request (bus := 232)
          (message := [c 56, c 79, c 63, c 91, c 115, c 72, c 124, c 69, c 121, c 66, c 82]) (by decide), ?_⟩
        intro zero
        have zero : total params r (c 121) = 0 := zero
        rw [ite_eq_left zero, off] at test
        exact absurd test (by decide)
    · have next := valAddOne (live.natBound (col := 63) (by decide))
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
      · exact ih _ (by omega : (cell r.cur 63).val < _)
          (live.request (bus := 416) (message := [c 56, c 66, c 63]) (by decide)) rfl i below
      · rw [Fin.ext same]
        exact .inr (live.request (bus := 302) (message := [c 56, c 66, c 63]) (by decide))

/-! ## The certificate clause -/

/-- The class entries that the loop uses: the header counts the classes, and
the member code of `NpCls` is the member of the class. -/
structure ClassReads (events : List Event) (r : Frame) (w : RelaxedWitness) : Prop where
  count : w.classes.length = (cell r.cur 115).val
  codes : ∀ {i ind lvls ds npc ni code nc ty},
    Sent events 232 [cell r.cur 56, cell r.cur 80, i, ind, lvls, ds, npc, ni, code, nc, ty] →
    ∃ M, w.classes[i.val]? = some M ∧ memberCode M.member = code.val

/-- The seed of a class without a member. -/
def classSeed {before : Context} {groups : List SourceGroup} (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) (M : ConLeche.TargetMajor) : ConLeche.NestKey × Nat :=
  ConLeche.nestSeedOf (relaxedCtx src p w) w.holes M.ind M.lvls M.ds M.nPc

/-- The meaning of `NpSeedOk`, for the classes of the witness. The positivity
walk (`docs/nested-public/walk.md`, `np-walk-seed`) provides it. -/
def SeedReads (events : List Event) (b f : F) (roles : Roles) {before : Context} {groups : List SourceGroup}
    (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) : Prop :=
  ∀ {i M}, Sent events 302 [b, f, i] → w.classes[i.val]? = some M → M.member = none →
    SeedCertAt before.1 (formerBundle roles src p).stage (formerBundle roles src p).formals
      (formerBundle roles src p).view (RelaxedRows roles src p w) (relaxedCtx src p w) (classSeed src p w M)

/-- Every class of the witness without a member has an `NpSeedOk` record. -/
theorem seed_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {r : Frame} {w : RelaxedWitness} (gates : Released events r)
    (reads : ClassReads events r w) {i : Nat} {M : ConLeche.TargetMajor} (at_ : w.classes[i]? = some M)
    (outside : M.member = none) :
    ∃ x : F, x.val = i ∧ Sent events 302 [cell r.cur 56, cell r.cur 80, x] := by
  have lt : i < (cell r.cur 115).val := reads.count ▸ (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨⟨i, lt.trans (cell r.cur 115).isLt⟩, rfl, ?_⟩
  rcases seedAll_of_request batch checked gates.seeds ⟨i, lt.trans (cell r.cur 115).isLt⟩ lt with
    ⟨_, _, _, _, _, code, _, _, entry, nonzero⟩ | sent
  · obtain ⟨M', at', same⟩ := reads.codes entry
    rw [at_] at at'
    cases at'
    rw [outside] at same
    exact absurd (Fin.ext same.symm : code = 0) nonzero
  · exact sent

/-- The `seeds` clause of the relaxed certificate. -/
theorem seeds_of_released (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {r : Frame} {roles : Roles} {before : Context}
    {groups : List SourceGroup} {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}
    (gates : Released events r) (reads : ClassReads events r w)
    (meaning : SeedReads events (cell r.cur 56) (cell r.cur 80) roles src p w) :
    ∀ seed ∈ ConLeche.classSeeds (relaxedCtx src p w) w.holes w.classes,
      SeedCertAt before.1 (formerBundle roles src p).stage (formerBundle roles src p).formals
        (formerBundle roles src p).view (RelaxedRows roles src p w) (relaxedCtx src p w) seed := by
  intro seed mem
  obtain ⟨M, among, value⟩ := List.mem_filterMap.mp mem
  split at value
  · next outside =>
    cases value
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp among
    have none_ := Option.isNone_iff_eq_none.mp outside
    obtain ⟨x, rfl, sent⟩ := seed_request batch checked gates reads at_ none_
    exact meaning sent at_ none_
  · cases value

/-- The class entries follow from the entry readings of the recursor rules. -/
theorem ClassReads.of_entries (header : Header.checkInventory key = true) {j : Nat} {r : Frame}
    {p : PublicBlock} {w : RelaxedWitness} (row : Header.Row key params pvs traces events Header.hdr j r)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (sent : Sent events 408 [cell r.cur 56, cell r.cur 80])
    (entries : EntryReads events d traces (cell r.cur 56) (cell r.cur 80) p w) : ClassReads events r w where
  count := by
    have zero := requests_of_group batch checked (groups_of_certified batch checked sent 0 (by decide))
    simp (decide := true) only [false_and, true_and, or_false] at zero
    obtain ⟨r', block, first, read⟩ := zero
    have same := Header.header_read batch header row (b := cell r'.cur 56) read first
    simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at same
    simp only [Scalars, okColumns, List.map_cons, List.map_nil, block, first] at read
    rw [(entries.header read).2.2.2.2.1, same.2.2.2.2.2.2.2.2.2.2.1]
  codes entry := by
    obtain ⟨M, at_, _, _, _, code, _⟩ := entries.classes entry
    exact ⟨M, at_, code⟩

end VLean.K.Nested.Gates
