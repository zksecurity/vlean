import Proof.K.Nested.RootWalk.Fields

/-! `NpUniform` and `NpRootTele` to `NpRootOk`, buses 292, 295 to 300 and 303:
the member holes, the root frame's constructor loops and the root certificate. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl Expressions CoreSoundness
open Core.Families.Nested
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
  {d : Decoders} {B : Bundle} {K : Block} {block first : F}

/-! ## Uniform occurrences -/

theorem nestOcc_levels (names : List ConLeche.Name) (lo hi : Nat) (ps : List ConLeche.Name)
    (us : List ConLeche.Level) (e : ConLeche.Expr) :
    (e.instantiateLevelParams ps us).nestOcc names lo hi = e.nestOcc names lo hi := by
  induction e <;> simp_all [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.nestOcc]

theorem piDomsOcc_levels (names : List ConLeche.Name) (lo hi : Nat) (ps : List ConLeche.Name)
    (us : List ConLeche.Level) : ∀ (n : Nat) (e : ConLeche.Expr),
    (e.instantiateLevelParams ps us).piDomsOcc names lo hi n = e.piDomsOcc names lo hi n
  | 0, _ => rfl
  | n + 1, e => by
    cases e <;> simp [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.piDomsOcc, nestOcc_levels,
      piDomsOcc_levels names lo hi ps us n]

theorem bit_zero {x : Bool} (h : 0 = Occur.bit x) : x = false := by
  cases x with
  | false => rfl
  | true => exact absurd h (by decide)

/-- Every NpUniform request names a constructor of the block with uniform
member occurrences. -/
theorem npUniform_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkUniform key = true)
    (slots : Function.Injective d.slot) (reads : Outside events d traces block first B K) {i : F}
    (sent : Unit events 292 [block, first, i]) :
    ∃ M ∈ K.shape.members, ∃ x ∈ M.ctors, x.1.name = name d i ∧
      ConLeche.nestUniformOk K.ctx x.1 = true := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 292 ≠ 2) sent
  simp only [uniformMembers, List.mem_singleton] at among
  subst among
  change [_, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl⟩ := payload
  obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
    (message := [c 86, c 144, c 228, c 211, c 282, c 180, c 177, c 199, c 190, c 205, c 193, c 196,
      c 202, c 208, c 237, c 256, c 174, c 247]) (by decide))
  obtain ⟨_, _, phs, occNames, names, levels⟩ := reads.header (live.request (bus := 223)
    (message := [c 86, c 144, c 214, c 161, c 263, c 221, c 147, c 168, c 250, c 231, c 154, c 285,
      c 240, c 183]) (by decide))
  obtain ⟨M, x, member, ctor, named, _, type⟩ := reads.ctor (live.request (bus := 227)
    (message := [c 86, c 144, c 295, c 279, c 120, c 292, c 102, c 111]) (by decide))
  have size : (readN B d traces (cell r.cur 285)).length = (cell r.cur 289).val ∧
      (cell r.cur 289).val < 2 ^ 28 := names_length store live (start := 285) (by decide)
  have members : Occur.IndMemberReads events (Arrays.withLevels d traces).slot
      (Arrays.readArray (Arrays.withLevels d traces) traces) :=
    Occur.indMemberReads_of_inventory store checks.apart.member slots
  have injective : Function.Injective fun n => B.names.constant n := Apart.bundle_constants B
  have domains := Occur.npPiDomsOcc_of_request store checks.piDomsOcc checks.occ members B.names
    injective (live.request (bus := 185)
      (message := [c 111, c 285, c 282, c 282 +ₑ c 289, c 282, k 0]) (by decide))
  have inst := Tele.npInstPis_of_request store checks.instPis checks.apart.infer.concat
    checks.apart.infer.one B.names (live.request (bus := 203) (message := [c 221, c 111, c 270])
      (by decide))
  have replaced := replaceApps_of_request (B := B) store checks slots
    (live.request (bus := 179) (message := [c 270, c 285, c 250, k 0, c 282, c 93]) (by decide))
  have clean := Occur.npOcc_of_request store checks.occ members B.names injective
    (live.request (bus := 181) (message := [c 93, c 285, k 0, k 0, k 0]) (by decide))
  simp only [total] at nP phs occNames names levels member ctor type domains inst replaced clean
  have base := Select.val_add_small (live.natBound (col := 282) (by decide)) size.2
  have top : (cell r.cur 282 + cell r.cur 289 : F).val = K.ctx.hiAt 0 := by
    rw [base, hiAt_eq, nP, ← names, size.1]
    omega
  refine ⟨M, List.mem_of_getElem? member, x, List.mem_of_getElem? ctor, named, ?_⟩
  have domains := bit_zero domains
  have clean := bit_zero clean
  change (readE B d traces (cell r.cur 93)).nestOcc _ _ _ = false at clean
  change (readE B d traces (cell r.cur 111)).piDomsOcc _ _ _ _ = false at domains
  change ConLeche.instPisWith (readA B d traces (cell r.cur 221)) (readE B d traces (cell r.cur 111)) =
    some (readE B d traces (cell r.cur 270)) at inst
  rw [occNames, top, ← nP, type, piDomsOcc_levels] at domains
  rw [phs, type] at inst
  rw [replaced, names, levels, occNames, ← nP] at clean
  have canon : ConLeche.nestRootCanon K.ctx x.1 = some ((readE B d traces (cell r.cur 270)).replaceApps
      (ConLeche.nestCanonSub K.shape.memberNames K.levels K.shape.nP) 0 K.shape.nP) := by
    change (ConLeche.instPisWith (ConLeche.nestPhs K.shape.nP) (K.typeOf x)).map _ = _
    rw [inst]
    rfl
  rw [ConLeche.nestUniformOk, canon]
  change (!x.1.type.piDomsOcc K.shape.memberNames K.shape.nP (K.ctx.hiAt 0) K.shape.nP && !_) = true
  rw [domains]
  change (true && !_) = true
  rw [Bool.true_and, Bool.not_eq_true']
  exact clean

/-! ## The member holes -/

/-- The hole of member `t`: its former at the canonical parameters. -/
def HoleAt (K : Block) (t : Nat) : Prop :=
  ∃ M ty, K.shape.members[t]? = some M ∧ ConLeche.instPisWith K.params M.cvT.type = some ty ∧
    K.holes[t]? = some (.fvar (K.shape.nP + t) ty)

/-- Every NpHoles request reads the holes of the members below its index. -/
theorem npHoles_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkHoles key = true)
    (reads : Outside events d traces block first B K) {t : F}
    (sent : Unit events 299 [block, first, t]) : ∀ l < t.val, HoleAt K l := by
  induction rank : t.val using Nat.strong_induction_on generalizing t with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 299 ≠ 2) sent
    simp only [holesMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      subst rank
    · exact fun l h => absurd h (Nat.not_lt_zero _)
    · have small := live.natBound (col := 277) (by decide)
      obtain ⟨next, _⟩ := Select.next_index small
      have before := ih _ (show (cell r.cur 277).val < (1 + cell r.cur 277 : F).val by omega)
        (live.request (bus := 299) (message := [c 86, c 93, c 277]) (by decide)) rfl
      intro l inside
      rw [next] at inside
      rcases Nat.lt_succ_iff_lt_or_eq.mp inside with earlier | rfl
      · exact before l earlier
      obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
        (message := [c 86, c 93, c 177, c 160, c 243, c 129, c 126, c 148, c 139, c 154, c 142, c 145,
          c 151, c 157, c 186, c 205, c 123, c 196]) (by decide))
      obtain ⟨ps, holes, _⟩ := reads.header (live.request (bus := 223)
        (message := [c 86, c 93, c 163, c 110, c 221, c 170, c 96, c 117, c 199, c 180, c 103, c 246,
          c 189, c 132]) (by decide))
      obtain ⟨M, member, _, _, type⟩ := reads.member (live.request (bus := 226)
        (message := [c 86, c 93, c 277, c 253, c 240, c 237, c 280, c 289]) (by decide))
      have inst := Tele.npInstPis_of_request store checks.instPis checks.apart.infer.concat
        checks.apart.infer.one B.names (live.request (bus := 203) (message := [c 163, c 289, c 212])
          (by decide))
      have entry := terms_get (B := B) store checks
        (live.request (bus := 8) (message := [c 110, c 277, c 228]) (by decide))
      have value : readE B d traces (cell r.cur 228) =
          .fvar (cell r.cur 243 + cell r.cur 277).val (readE B d traces (cell r.cur (228+3))) :=
        Replace.fvar_at (names := B.names) store live (start := 228) (index := c 243 +ₑ c 277)
          (by decide) (by decide) (by decide)
      have ty : cell r.cur (228+3) = cell r.cur 212 := live.column (col := 231) (rhs := c 212) (by decide)
      simp only [total] at nP ps holes member type entry
      refine ⟨M, readE B d traces (cell r.cur 212), member, ?_, ?_⟩
      · rw [← ps, ← type]
        exact inst
      · rw [← holes, entry, value, ty, Select.val_add_small (live.natBound (col := 243) (by decide))
          small, nP, Nat.add_comm]

private theorem mapM_range {α : Type} {f : Nat → Option α} {out : List α} :
    ∀ n ≤ out.length, (∀ l < n, f l = out[l]?) → (List.range n).mapM f = some (out.take n)
  | 0, _, _ => rfl
  | n + 1, small, each => by
    have before := mapM_range n (by omega) fun l h => each l (by omega)
    have last : f n = some out[n] := (each n (by omega)).trans (List.getElem?_eq_getElem (by omega))
    rw [List.range_succ, List.mapM_append, before]
    rw [List.take_succ_eq_append_getElem (show n < out.length by omega)]
    simp only [List.mapM_cons, List.mapM_nil, last]
    rfl

/-- The holes of all members are con-leche's `nestHoles`. -/
theorem nestHoles_of_each (size : K.holes.length = K.shape.members.length)
    (each : ∀ l < K.shape.members.length, HoleAt K l) : ConLeche.nestHoles K.ctx = some K.holes := by
  have count : K.ctx.names.length = K.holes.length := by
    rw [size]
    exact List.length_map _
  unfold ConLeche.nestHoles
  rw [count, mapM_range _ (Nat.le_refl _), List.take_length]
  intro l inside
  obtain ⟨M, ty, member, inst, hole⟩ := each l (size ▸ inside)
  have former : K.ctx.formers[l]? = some M.cvT := by
    change (K.shape.members.map (·.cvT))[l]? = _
    rw [List.getElem?_map, member]
    rfl
  rw [former, hole]
  change (ConLeche.instPisWith K.params M.cvT.type).map _ = _
  rw [inst]
  rfl

theorem openers_of_holes (size : K.holes.length = K.shape.members.length)
    (each : ∀ l < K.shape.members.length, HoleAt K l) : Openers K.holes := by
  intro x mem
  obtain ⟨l, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨_, ty, _, _, hole⟩ := each l (size ▸ inside)
  exact ⟨_, ty, Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hole)⟩

theorem openers_of_open : ∀ (n : Nat) (e : ConLeche.Expr) (i : Nat) {xs : List ConLeche.Expr}
    {body : ConLeche.Expr}, ConLeche.openPisAtFvars n e i = some (xs, body) → Openers xs
  | 0, e, i, xs, body, h => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact fun _ h => absurd h List.not_mem_nil
  | n + 1, e, i, xs, body, h => by
    cases e with
    | forallE a b =>
      simp only [ConLeche.openPisAtFvars] at h
      split at h
      · rename_i rest _ opened
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, _, rfl⟩
        · exact openers_of_open n _ _ opened x mem
      · cases h
    | _ => simp [ConLeche.openPisAtFvars] at h

end VLean.K.Nested.RootWalk
