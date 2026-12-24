import Proof.K.Nested.SealMembers.Ctor

/-! NpRecFlag: the recursion flag of the block, a scan over all constructors
from a position to the end. A constructor that mentions the block ends the
scan with 1. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (provider_of_request)
open Typing (Request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}

/-- Some constructor of a list has a leading domain that mentions the block. -/
def mentions (p : PublicBlock) (xs : List Constructor) : Bool :=
  xs.any fun x => piDomainsMention (p.original.members.map (·.former.index)) x.type

/-- The same for the constructors of member `t` from the `j`-th on, and of all
later members. -/
def mentionsFrom (p : PublicBlock) (t j : Nat) : Bool :=
  ((p.original.members[t]?.map fun m => mentions p (m.ctors.drop j)).getD false) ||
    (p.original.members.drop (t + 1)).any fun m => mentions p m.ctors

theorem mentionsFrom_end : mentionsFrom p p.original.members.length 0 = false := by
  simp [mentionsFrom, List.drop_eq_nil_of_le]

theorem mentionsFrom_step {t j : Nat} {m : Member} {x : Constructor}
    (hit : p.original.members[t]? = some m) (hitCtor : m.ctors[j]? = some x) :
    mentionsFrom p t j = (piDomainsMention (p.original.members.map (·.former.index)) x.type ||
      mentionsFrom p t (j + 1)) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp hitCtor
  simp only [mentionsFrom, hit, Option.map_some, Option.getD_some, List.drop_eq_getElem_cons inside, mentions,
    List.any_cons, Bool.or_assoc]

theorem mentionsFrom_next {t : Nat} {m : Member} (hit : p.original.members[t]? = some m) :
    mentionsFrom p t m.ctors.length = mentionsFrom p (t + 1) 0 := by
  simp only [mentionsFrom, hit, Option.map_some, Option.getD_some, List.drop_length, mentions, List.any_nil,
    Bool.false_or, List.drop_zero]
  rcases Nat.lt_or_ge (t + 1) p.original.members.length with inside | outside
  · conv_lhs => rw [List.drop_eq_getElem_cons inside]
    rw [List.getElem?_eq_getElem inside]
    rfl
  · rw [List.drop_eq_nil_of_le outside, List.getElem?_eq_none outside]
    simp [List.drop_eq_nil_of_le (Nat.le_succ_of_le outside)]

theorem mentionsFrom_start : mentionsFrom p 0 0 = syntacticRecursive p.original := by
  simp only [mentionsFrom, mentions, syntacticRecursive]
  generalize p.original.members.map (·.former.index) = slots
  cases p.original.members <;> simp

theorem npRecFlag_of_request (set : Setting key params pvs heights traces events d b first p w)
    {t j acc : F} (sent : Request events 406 [b, first, t, j, acc]) :
    acc = Occur.bit (mentionsFrom p t.val j.val) := by
  induction outer : 2 ^ 28 - t.val using Nat.strong_induction_on generalizing t j with
  | ind _ later =>
    induction inner : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
    | ind _ ih =>
      obtain ⟨m, among, row, live, message⟩ :=
        provider_of_request set.store.batch (checkedBus set.checked (bus := 406) (rows := flagMembers)
          (by simp [buses])) (by decide) sent
      simp only [flagMembers, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl | rfl
      all_goals
        change [_, _, _, _, _] = _ at message
        simp only [total, List.cons.injEq, and_true] at message
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
        subst outer inner
      · obtain ⟨count, _⟩ := set.entries.header (live.request (bus := 222)
          (message := [c 56, c 63, c 102, c 99, c 84, c 72, c 69, c 87, c 75, c 93, c 78, c 81, c 90, c 96,
            c 105, c 111, c 66, c 108]) (by decide))
        simp only [total] at count
        rw [← count, show (0 : F).val = 0 from rfl, mentionsFrom_end]
        rfl
      · obtain ⟨m, x, hit, hitCtor, _, _, type⟩ := set.block.constructors (live.request (bus := 227)
          (message := [c 56, c 105, c 114, c 108, c 63, c 111, c 87, c 96]) (by decide))
        have ment := Occur.npPiDomMent_of_request set.store set.helpers.piMention set.helpers.mention set.members
          (live.request (bus := 184) (message := [c 87, c 56, k 1]) (by decide))
        simp only [total] at hit hitCtor type ment
        rw [set.entries.slots, ← type] at ment
        rw [mentionsFrom_step hit hitCtor]
        generalize piDomainsMention _ _ = found at ment ⊢
        cases found
        · exact absurd ment (by decide)
        · rfl
      · obtain ⟨m, x, hit, hitCtor, _, _, type⟩ := set.block.constructors (live.request (bus := 227)
          (message := [c 59, c 108, c 117, c 111, c 66, c 114, c 90, c 99]) (by decide))
        have ment := Occur.npPiDomMent_of_request set.store set.helpers.piMention set.helpers.mention set.members
          (live.request (bus := 184) (message := [c 90, c 59, k 0]) (by decide))
        have bound := live.natBound (col := 111) (by decide)
        have next := valAddOne bound
        have rest := ih _ (by simp only [total]; rw [next]; omega)
          (live.request (bus := 406) (message := [c 59, c 108, c 117, k 1 +ₑ c 111, c 56]) (by decide)) rfl
        simp only [total] at hit hitCtor type ment rest
        rw [set.entries.slots, ← type] at ment
        rw [mentionsFrom_step hit hitCtor, rest, next]
        generalize piDomainsMention _ _ = found at ment ⊢
        cases found
        · rfl
        · exact absurd ment (by decide)
      · obtain ⟨m, hit, _, _, count, _⟩ := set.block.members (live.request (bus := 226)
          (message := [c 59, c 66, c 99, c 75, c 72, c 69, c 102, c 111]) (by decide))
        have bound := live.natBound (col := 99) (by decide)
        have next := valAddOne bound
        have rest := later _ (by simp only [total]; rw [next]; omega)
          (live.request (bus := 406) (message := [c 59, c 66, k 1 +ₑ c 99, k 0, c 56]) (by decide)) rfl
        simp only [total] at hit count rest
        rw [rest, next, ← count, mentionsFrom_next hit]
        rfl

/-- The scan from the first constructor decides the flag of the header. -/
theorem recursiveFlag_of_requests (set : Setting key params pvs heights traces events d b first p w)
    {q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec : F}
    (header : Request events 222
      [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec])
    (sent : Request events 406 [b, first, 0, 0, rec]) :
    p.original.recursive = syntacticRecursive p.original := by
  obtain ⟨_, _, _, _, flag⟩ := set.entries.header header
  rw [flag, npRecFlag_of_request set sent, show (0 : F).val = 0 from rfl, mentionsFrom_start]
  cases syntacticRecursive p.original <;> rfl

end VLean.K.Nested.SealMembers
