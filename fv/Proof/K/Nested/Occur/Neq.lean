import Proof.K.Nested.Occur.NeqRows

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names level term)
open Shift (readTerm)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

private theorem neq_literal {sel : Nat} {tag : F} {r : Frame} {names : Names}
    (live : Active params events (neqDigest sel tag) r) {digest : ConLeche.Literal → List F}
    (hash : LiteralHashReads events (readTerm names d traces) digest)
    (literal : ∃ l : ConLeche.Literal, readTerm names d traces (cell r.cur 115) = .lit l) :
    readTerm names d traces (cell r.cur 115) ≠ readTerm names d traces (cell r.cur 124) := by
  intro same
  obtain ⟨l, left⟩ := literal
  have x := live.request (bus := 29) (message := c 115 :: (List.range' 133 8).map c)
    (by simp [neqDigest, neqTag, neqPair, member])
  have y := live.request (bus := 29) (message := c 124 :: (List.range' 141 8).map c)
    (by simp [neqDigest, neqTag, neqPair, member])
  simp only [List.map_cons, List.map_map, Function.comp_def, total] at x y
  exact different_digest_of_live live ((hash x left).trans (hash y (same.symm.trans left)).symm)

private theorem neq_kind {r : Frame} {m : LevelNorm.Member}
    (store : Store key params pvs heights traces events d) (names : Names)
    (live : Active params events m r)
    (left : Apps.exprRecord m.selector 115 ∈ m.reads) (right : Apps.exprRecord m.selector 124 ∈ m.reads)
    (ne : cell r.cur 116 ≠ cell r.cur 125) :
    readTerm names d traces (cell r.cur 115) ≠ readTerm names d traces (cell r.cur 124) := by
  intro same
  exact ne ((syntaxTag_of_live store names live left).symm.trans
    ((congrArg syntaxTag same).trans (syntaxTag_of_live store names live right)))

private theorem neq_of_request (store : Store key params pvs heights traces events d)
    (checked : checkNeq key = true)
    (levels : Levels.checkAir key = true)
    (clNeq : Nested.Levels.checkClNeq key = true) (lConcat : Nested.Levels.checkLConcat key = true)
    (lvNeq : Nested.Levels.checkNpLvNeqA key = true) (reads : LevelNeqReads d traces events)
    (names : Names) (slotsInjective : Function.Injective (fun s => names.constant (d.slot s)))
    (paramsInjective : Function.Injective names.levelParam) (digest : ConLeche.Literal → List F)
    (hash : LiteralHashReads events (readTerm names d traces) digest) {x y : F}
    (sent : ((193, [x, y]), (1 : F)) ∈ events) :
    readTerm names d traces x ≠ readTerm names d traces y := by
  induction rank : sizeOf (readTerm names d traces x) using Nat.strong_induction_on generalizing x y with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 193 ≠ 2) sent
    simp only [neqMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [neqFields, neqTag, neqPair, neqChild, neqDigest, neqLitKind, neqKind, member,
        List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
    · read_node 0 at 115 with store, live as src
      read_node 0 at 124 with store, live as dst
      have ne := different_of_live live (x := 117) (y := 126) (flag := 133)
        (by intro z hz; simp only [neqFields, neqTag, neqPair, member,
          List.mem_cons, List.mem_append] at hz ⊢; tauto)
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.bvar.injEq] at same
      exact ne (Fin.ext same)
    · read_node 1 at 115 with store, live as src
      read_node 1 at 124 with store, live as dst
      have ne := different_of_live live (x := 117) (y := 126) (flag := 133)
        (by intro z hz; simp only [neqFields, neqTag, neqPair, member,
          List.mem_cons, List.mem_append] at hz ⊢; tauto)
      intro same
      simp only [readTerm, src, dst, term, id_eq, ConLeche.Expr.fvar.injEq] at same
      exact ne (Fin.ext same.1)
    · read_node 1 at 115 with store, live as src
      read_node 1 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 193) (message := [c 118, c 127]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.fvar.injEq] at same
      exact ne same.2
    · read_node 2 at 115 with store, live as src
      read_node 2 at 124 with store, live as dst
      have request : ((217, [cell r.cur 117, cell r.cur 126]), (1 : F)) ∈ events :=
        live.request (bus := 217) (message := [c 117, c 126]) (by decide)
      obtain ⟨left, right⟩ := reads.level request
      have ne := Nested.Levels.clNeq_of_request store.batch levels clNeq request
      intro same
      simp only [readTerm, src, dst, term, left, right, ConLeche.Expr.sort.injEq] at same
      exact ne (level_injective names paramsInjective same)
    · read_node 3 at 115 with store, live as src
      read_node 3 at 124 with store, live as dst
      have ne := different_of_live live (x := 117) (y := 126) (flag := 133)
        (by intro z hz; simp only [neqFields, neqTag, neqPair, member,
          List.mem_cons, List.mem_append] at hz ⊢; tauto)
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.const.injEq] at same
      exact ne (slotsInjective same.1)
    · read_node 3 at 115 with store, live as src
      read_node 3 at 124 with store, live as dst
      have request : ((218, [cell r.cur 118, cell r.cur 127]), (1 : F)) ∈ events :=
        live.request (bus := 218) (message := [c 118, c 127]) (by decide)
      obtain ⟨left, right⟩ := reads.array request
      have ne := Nested.Levels.npLvNeqA_of_request store.batch levels store.arrays clNeq lConcat lvNeq request
      intro same
      simp only [readTerm, src, dst, term, left, right, ConLeche.Expr.const.injEq] at same
      exact ne (levels_injective names paramsInjective same.2)
    · read_node 4 at 115 with store, live as src
      read_node 4 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 193) (message := [c 117, c 126]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.app.injEq] at same
      exact ne same.1
    · read_node 4 at 115 with store, live as src
      read_node 4 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 193) (message := [c 118, c 127]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.app.injEq] at same
      exact ne same.2
    · read_node 5 at 115 with store, live as src
      read_node 5 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 193) (message := [c 117, c 126]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.lam.injEq] at same
      exact ne same.1
    · read_node 5 at 115 with store, live as src
      read_node 5 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 193) (message := [c 118, c 127]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.lam.injEq] at same
      exact ne same.2
    · read_node 6 at 115 with store, live as src
      read_node 6 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 193) (message := [c 117, c 126]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.forallE.injEq] at same
      exact ne same.1
    · read_node 6 at 115 with store, live as src
      read_node 6 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 193) (message := [c 118, c 127]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.forallE.injEq] at same
      exact ne same.2
    · read_node 7 at 115 with store, live as src
      read_node 7 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 193) (message := [c 117, c 126]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.letE.injEq] at same
      exact ne same.1
    · read_node 7 at 115 with store, live as src
      read_node 7 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 193) (message := [c 118, c 127]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.letE.injEq] at same
      exact ne same.2.1
    · read_node 7 at 115 with store, live as src
      read_node 7 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 193) (message := [c 119, c 128]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.letE.injEq] at same
      exact ne same.2.2
    · read_node 9 at 115 with store, live as src
      apply neq_literal live hash
      simp only [readTerm, src, term]
      exact ⟨_, rfl⟩
    · read_node 10 at 115 with store, live as src
      apply neq_literal live hash
      simp only [readTerm, src, term]
      exact ⟨_, rfl⟩
    · apply neq_kind store names live (by decide) (by decide)
      exact different_of_live live (x := 116) (y := 125) (flag := 141) (fun _ hz => hz)
    · read_node 8 at 115 with store, live as src
      read_node 8 at 124 with store, live as dst
      have ne := different_of_live live (x := 117) (y := 126) (flag := 133)
        (by intro z hz; simp only [neqFields, neqTag, neqPair, member,
          List.mem_cons, List.mem_append] at hz ⊢; tauto)
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.proj.injEq] at same
      exact ne (slotsInjective same.1)
    · read_node 8 at 115 with store, live as src
      read_node 8 at 124 with store, live as dst
      have ne := different_of_live live (x := 118) (y := 127) (flag := 133)
        (by intro z hz; simp only [neqFields, neqTag, neqPair, member,
          List.mem_cons, List.mem_append] at hz ⊢; tauto)
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.proj.injEq] at same
      exact ne (Fin.ext same.2.1)
    · read_node 8 at 115 with store, live as src
      read_node 8 at 124 with store, live as dst
      have ne := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 193) (message := [c 119, c 128]) (by decide)) rfl
      intro same
      simp only [readTerm, src, dst, term, ConLeche.Expr.proj.injEq] at same
      exact ne same.2.2
    · apply neq_kind store names live (by decide) (by decide)
      exact different_of_live live (x := 116) (y := 125) (flag := 142) (fun _ hz => hz)

/-- A unit NpNeq request determines structural inequality of the decoded
con-leche terms, including levels, literals and free-variable annotations. -/
theorem npNeq_of_request (store : Store key params pvs heights traces events d)
    (checked : checkNeq key = true)
    (levels : Levels.checkAir key = true)
    (clNeq : Nested.Levels.checkClNeq key = true) (lConcat : Nested.Levels.checkLConcat key = true)
    (lvNeq : Nested.Levels.checkNpLvNeqA key = true) (reads : LevelNeqReads d traces events)
    (names : Names) (slotsInjective : Function.Injective (fun s => names.constant (d.slot s)))
    (paramsInjective : Function.Injective names.levelParam) (digest : ConLeche.Literal → List F)
    (hash : LiteralHashReads events (readTerm names d traces) digest) {x y : F}
    (sent : ((193, [x, y]), (1 : F)) ∈ events) :
    (readTerm names d traces x == readTerm names d traces y) = false :=
  beq_eq_false_iff_ne.mpr
    (neq_of_request store checked levels clNeq lConcat lvNeq reads names slotsInjective paramsInjective digest hash sent)

end VLean.K.Nested.Occur
