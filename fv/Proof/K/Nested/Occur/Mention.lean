import Proof.K.Nested.Occur.Rows
import Spec.Rules.Families.NestedPublicLayout

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open Core.Families.Nested.PublicCheck (mentionsAny piDomainsMention)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- A unit NpMent request reads the public syntax's constant mention test,
including projection owners and free-variable type annotations. -/
theorem npMent_of_request (store : Store key params pvs heights traces events d)
    (checked : checkMent key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d traces)) {e xs b : F}
    (sent : ((183, [e, xs, b]), (1 : F)) ∈ events) :
    b = bit (mentionsAny (readSlots d traces xs) (readExpr d traces e)) := by
  induction rank : sizeOf (readExpr d traces e) using Nat.strong_induction_on generalizing e b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 183 ≠ 2) sent
    simp only [mentMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [mentConst, mentFvar, mentBinary, mentLet, mentProj, mentLeaf, member,
        List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · read_node 3 at 118 with store, live as src
      rw [src, mentionsAny]
      exact members (live.request (bus := 46) (message := [c 120, c 127, c 115]) (by decide))
    · read_node 1 at 118 with store, live as src
      rw [src, mentionsAny]
      exact ih _ (rank ▸ (by simp [src]))
        (live.request (bus := 183) (message := [c 121, c 127, c 115]) (by decide)) rfl
    · read_node 4 at 124 with store, live as src
      have x := ih _ (rank ▸ (by simp [total, src]; omega))
        (live.request (bus := 183) (message := [c 126, c 133, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [total, src]))
        (live.request (bus := 183) (message := [c 127, c 133, c 118]) (by decide)) rfl
      simpa only [total, src, mentionsAny] using
        or2_of_live live (product := 140) (fun z hz => by simp [mentBinary, member]; tauto) x y
    · read_node 5 at 124 with store, live as src
      have x := ih _ (rank ▸ (by simp [total, src]; omega))
        (live.request (bus := 183) (message := [c 126, c 133, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [total, src]))
        (live.request (bus := 183) (message := [c 127, c 133, c 118]) (by decide)) rfl
      simpa only [total, src, mentionsAny] using
        or2_of_live live (product := 140) (fun z hz => by simp [mentBinary, member]; tauto) x y
    · read_node 6 at 124 with store, live as src
      have x := ih _ (rank ▸ (by simp [total, src]; omega))
        (live.request (bus := 183) (message := [c 126, c 133, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [total, src]))
        (live.request (bus := 183) (message := [c 127, c 133, c 118]) (by decide)) rfl
      simpa only [total, src, mentionsAny] using
        or2_of_live live (product := 140) (fun z hz => by simp [mentBinary, member]; tauto) x y
    · read_node 7 at 127 with store, live as src
      have x := ih _ (rank ▸ (by simp [total, src]; omega))
        (live.request (bus := 183) (message := [c 129, c 136, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [total, src]; omega))
        (live.request (bus := 183) (message := [c 130, c 136, c 118]) (by decide)) rfl
      have z := ih _ (rank ▸ (by simp [total, src]))
        (live.request (bus := 183) (message := [c 131, c 136, c 121]) (by decide)) rfl
      simpa only [total, src, mentionsAny] using
        or3_of_live live (p := 143) (q := 144) (fun z hz => by simp [mentLet, member]; tauto) x y z
    · read_node 8 at 124 with store, live as src
      have owner := members (live.request (bus := 46) (message := [c 126, c 133, c 115]) (by decide))
      have target := ih _ (rank ▸ (by simp [total, src]))
        (live.request (bus := 183) (message := [c 128, c 133, c 118]) (by decide)) rfl
      simpa only [total, src, mentionsAny] using
        or2_of_live live (product := 140) (fun z hz => by simp [mentProj, member]; tauto) owner target
    · obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live (start := 115) (by decide)
      have no3 := excluded_of_live live (start := 115) (flag := 131) (tag := 3)
        (by intro z hz; simp only [mentLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no1 := excluded_of_live live (start := 115) (flag := 133) (tag := 1)
        (by intro z hz; simp only [mentLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no4 := excluded_of_live live (start := 115) (flag := 135) (tag := 4)
        (by intro z hz; simp only [mentLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no5 := excluded_of_live live (start := 115) (flag := 137) (tag := 5)
        (by intro z hz; simp only [mentLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no6 := excluded_of_live live (start := 115) (flag := 139) (tag := 6)
        (by intro z hz; simp only [mentLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no7 := excluded_of_live live (start := 115) (flag := 141) (tag := 7)
        (by intro z hz; simp only [mentLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no8 := excluded_of_live live (start := 115) (flag := 143) (tag := 8)
        (by intro z hz; simp only [mentLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      simp only [construct, ht] at src
      split at src
      all_goals
        first
        | (simp [src, mentionsAny, Core.Primitive.Literal.expr, bit]; done)
        | exact (no1 (Fin.ext (by assumption))).elim
        | exact (no3 (Fin.ext (by assumption))).elim
        | exact (no4 (Fin.ext (by assumption))).elim
        | exact (no5 (Fin.ext (by assumption))).elim
        | exact (no6 (Fin.ext (by assumption))).elim
        | exact (no7 (Fin.ext (by assumption))).elim
        | exact (no8 (Fin.ext (by assumption))).elim

/-- A unit NpPiDomMent request reads the mention test over the leading Pi domains. -/
theorem npPiDomMent_of_request (store : Store key params pvs heights traces events d)
    (checked : checkPiDomMent key = true) (ment : checkMent key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d traces)) {e xs b : F}
    (sent : ((184, [e, xs, b]), (1 : F)) ∈ events) :
    b = bit (piDomainsMention (readSlots d traces xs) (readExpr d traces e)) := by
  induction rank : sizeOf (readExpr d traces e) using Nat.strong_induction_on generalizing e b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 184 ≠ 2) sent
    simp only [piDomMentMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [piDomMentPi, piDomMentOther, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · read_node 6 at 124 with store, live as src
      have head := npMent_of_request store ment members
        (live.request (bus := 183) (message := [c 126, c 133, c 115]) (by decide))
      have tail := ih _ (rank ▸ (by simp [total, src]))
        (live.request (bus := 184) (message := [c 127, c 133, c 118]) (by decide)) rfl
      simpa only [total, src, piDomainsMention] using
        or2_of_live live (product := 140) (fun z hz => by simp [piDomMentPi, member]; tauto) head tail
    · have no := excluded_of_live live (start := 115) (flag := 131) (tag := 6) (fun _ h => h)
      obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live (start := 115) (by decide)
      simp only [construct, ht] at src
      split at src
      all_goals
        first
        | (simp [src, piDomainsMention, Core.Primitive.Literal.expr, bit]; done)
        | exact (no (Fin.ext (by assumption))).elim

end VLean.K.Nested.Occur
