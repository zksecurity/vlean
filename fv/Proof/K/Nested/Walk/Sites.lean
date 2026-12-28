import Proof.K.Nested.Walk.Groups

/-! NpSite (bus 279) and NpSites (bus 280): the literal container sites of a
root constructor's fields. -/

set_option autoImplicit false
namespace VLean.K.Nested.Walk
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Select (name readL)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {m : Member} {r : Frame} {block first : F} {ctx : ConLeche.NestCtx}
  {table : ConLeche.Name → ConLeche.ConstantVal × Nat} {P : ConLeche.NestCtorNf → Prop}

local notation "v" => cell r.cur

/-- A positive natural and its predecessor. -/
theorem pred_index {x : F} (gap : (-1 + x : F).val < 2 ^ 28) : x.val = (-1 + x : F).val + 1 := by
  rw [← (Select.next_index gap).1]
  congr 1
  grind

theorem site_none {fuel depth : Nat} {e : ConLeche.Expr}
    (free : e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false) :
    literalSite ctx (fuel + 1) depth e = true := by
  simp [literalSite, free]

/-- The wildcard arm of `literalSite`. Such a head excludes both a `∀` and a
`let`, so the arm is reached without the rule's tests on the kind of `e`. -/
theorem site_head {fuel depth : Nat} {e : ConLeche.Expr}
    (head : (∃ i ty, e.getAppFn = .fvar i ty) ∨
      ∃ n us cv caps, e.getAppFn = .const n us ∧ ctx.find? n = some (.indInfo cv caps)) :
    literalSite ctx (fuel + 1) depth e = true := by
  unfold literalSite
  split
  · rfl
  · rcases head with ⟨i, ty, head⟩ | ⟨n, us, cv, caps, head, found⟩
    · cases e <;> simp_all [ConLeche.Expr.getAppFn]
    · cases e <;> simp_all [ConLeche.Expr.getAppFn]

/-- Every NpSite request denotes con-leche's literal discovery at one field. -/
theorem npSite_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkSite key = true) (look : Lookups events d traces B)
    (out : Outside events d traces block first B ctx table P)
    {fuel depth e : F} (sent : Unit events 279 [block, first, fuel, depth, e]) :
    literalSite ctx fuel.val depth.val (readE B d traces e) = true := by
  induction rank : fuel.val using Nat.strong_induction_on generalizing fuel depth e with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 279 ≠ 2) sent
    simp only [siteMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · have fuel := pred_index (live.bound (s := ⟨c 27, k (-1) +ₑ c 108, 244, 245⟩) (by decide)
        live.live)
      have scope := out.scope (live.request (bus := 222) (message := [c 86, c 105, c 192, c 175, c
          234, c 144, c 141, c 163, c 154, c 169, c 157, c 160, c 166, c 172, c 201, c 220, c 138, c
          211]) (by decide)) (live.request (bus := 223) (message := [c 86, c 105, c 178, c 125, c
          227, c 185, c 111, c 132, c 214, c 195, c 118, c 237, c 204, c 147]) (by decide))
      have free := bit_false (scope.occ look (scope.zero store live).1 (live.request (bus := 181)
          (message := [c 96, c 237, c 234, c 234 +ₑ c 241, k 0]) (by decide)))
      simp only [total] at fuel free
      rw [fuel]
      exact site_none free
    · have fuel := pred_index (live.bound (s := ⟨c 28, k (-1) +ₑ c 135, 280, 281⟩) (by decide)
        live.live)
      have scope := out.scope (live.request (bus := 222) (message := [c 95, c 132, c 228, c 211, c
          270, c 180, c 177, c 199, c 190, c 205, c 193, c 196, c 202, c 208, c 237, c 256, c 174, c
          247]) (by decide)) (live.request (bus := 223) (message := [c 95, c 132, c 214, c 161, c
          263, c 221, c 147, c 168, c 250, c 231, c 154, c 273, c 240, c 183]) (by decide))
      have domain := bit_false (scope.occ look (scope.zero store live).1 (live.request (bus := 181)
          (message := [c 114, c 273, c 270, c 270 +ₑ c 277, k 0]) (by decide)))
      have shape := pi_at B store live 123 114 102
      have opener := fvar_at B store live 138 (c 111) 114
      have opened := look.inst (live.request (bus := 165) (message := [c 102, c 138, k 0, c 86]) (by
          decide))
      have deep := live.natBound (col := 111) (by decide)
      have rest := ih _ (lt_of_lt_of_eq (Nat.lt_succ_self _) fuel.symm) (live.request (bus := 279)
          (message := [c 95, c 132, k (-1) +ₑ c 135, k 1 +ₑ c 111, c 86]) (by decide)) rfl
      simp only [total, (Select.next_index deep).1] at fuel domain opener opened rest
      rw [fuel, shape]
      unfold literalSite
      split
      · rfl
      · simp only [domain, Bool.not_false, Bool.true_and]
        rw [opened, opener] at rest
        exact rest
    · have fuel := pred_index (live.bound (s := ⟨c 29, k (-1) +ₑ c 164, 349, 350⟩) (by decide)
        live.live)
      have shape := let_at B store live 152 299 333 103
      have variable' := bvar_zero_at B store live 103
      have head := (const_at B store live 174 118).1
      have spine := (look.spine (live.request (bus := 15) (message := [c 333, c 174, c 342]) (by
          decide))).1
      obtain ⟨cv, caps, found, _⟩ := out.family (live.request (bus := 241) (message := [c 96, c 161,
          k 0, c 118, c 93, c 324, c 321, c 308, c 86, c 142]) (by decide))
      simp only [total] at fuel spine found
      rw [fuel, shape, variable']
      unfold literalSite
      split
      · rfl
      · simp only [spine, head, found]
    · have fuel := pred_index (live.bound (s := ⟨c 30, k (-1) +ₑ c 117, 281, 282⟩) (by decide)
        live.live)
      have head := fvar_at B store live 127 (c 150) 255
      have spine := (look.spine (live.request (bus := 15) (message := [c 105, c 127, c 274]) (by
          decide))).1
      simp only [total] at fuel spine
      rw [fuel]
      exact site_head (.inl ⟨_, _, spine.trans head⟩)
    · have fuel := pred_index (live.bound (s := ⟨c 31, k (-1) +ₑ c 164, 331, 332⟩) (by decide)
        live.live)
      have head := (const_at B store live 174 118).1
      have spine := (look.spine (live.request (bus := 15) (message := [c 152, c 174, c 324]) (by
          decide))).1
      obtain ⟨cv, caps, found, _⟩ := out.family (live.request (bus := 241) (message := [c 96, c 161,
          k 0, c 118, c 93, c 315, c 312, c 299, c 86, c 142]) (by decide))
      simp only [total] at fuel spine found
      rw [fuel]
      exact site_head (.inr ⟨_, _, cv, caps, spine.trans head, found⟩)

/-- Every NpSites request denotes the literal discovery at the fields from its
index on. -/
theorem npSites_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkSites key = true) (site : checkSite key = true)
    (look : Lookups events d traces B) (out : Outside events d traces block first B ctx table P)
    {fvs fuel i : F} (sent : Unit events 280 [block, first, fvs, fuel, i]) :
    ∀ q, i.val ≤ q → ∀ field, (readA B d traces fvs)[q]? = some field →
      literalSite ctx fuel.val (ctx.hiAt 0 + q) field.fvarTypeD = true := by
  induction rank : 2 ^ 28 - i.val using Nat.strong_induction_on generalizing i with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 280 ≠ 2) sent
    simp only [sitesMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · intro q above field hit
      have length := (length_at B store live 99).1
      rw [(show cell r.cur 106 = cell r.cur 103 from live.column (rhs := c 103) (by
          decide))] at above
      rw [List.getElem?_eq_none (length.trans_le above)] at hit
      cases hit
    · have small := live.natBound (col := 247) (by decide)
      have scope := out.scope (live.request (bus := 222) (message := [c 86, c 93, c 205, c 188, c
          250, c 157, c 154, c 176, c 167, c 182, c 170, c 173, c 179, c 185, c 214, c 233, c 151, c
          224]) (by decide)) (live.request (bus := 223) (message := [c 86, c 93, c 191, c 138, c
          240, c 198, c 124, c 145, c 227, c 208, c 131, c 253, c 217, c 160]) (by decide))
      have entry := look.get (live.request (bus := 8) (message := [c 117, c 247, c 108]) (by
          decide))
      have shape := Apart.fvar_at (B := B) store live (start := 108) (by decide) (by decide)
      have here := npSite_of_request store site look out (live.request (bus := 279) (message := [c
          86, c 93, c 105, (c 247 +ₑ c 250) +ₑ c 257, c 96]) (by decide))
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 280) (message := [c 86, c
          93, c 117, c 105, k 1 +ₑ c 247]) (by decide)) rfl
      obtain ⟨base, low⟩ := scope.zero store live
      have depth : (cell r.cur 247 + cell r.cur 250 + cell r.cur 257).val = ctx.hiAt 0 + (cell r.cur
          247).val := by
        rw [show cell r.cur 247 + cell r.cur 250 + cell r.cur 257 = (cell r.cur 250 + cell r.cur
            257) + cell r.cur 247 by grind, Fin.val_add,
          base, Nat.mod_eq_of_lt (by omega)]
      simp only [total, depth] at entry here
      rw [shape] at entry
      refine from_index small (fun field hit => ?_) rest
      rw [entry] at hit
      cases hit
      rw [ConLeche.Expr.fvarTypeD, (show cell r.cur 111 = cell r.cur 96 from live.column (rhs := c
          96) (by decide))]
      exact here

end VLean.K.Nested.Walk
