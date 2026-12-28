import Proof.K.Nested.Occur.Occurrence
import Proof.K.Nested.Select.Pairs

/-! NpTeleRel (bus 320), NpRowRefLeaf (bus 319), NpRowMatch (bus 323) and
NpRowRef (bus 318). -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Apart (Header Identity)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {H : Header} {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead}
  {digest : ConLeche.Literal → List F} {block first : F} {m : Member} {r : Frame}

/-! ## The generator's classes and field kinds -/

theorem class_at (gen : Generator H g) {i : Nat} {M : ConLeche.TargetMajor}
    (found : H.classes[i]? = some M) : stripM (g.cls.getD i default) = stripM M := by
  have h := congrArg (·[i]?) gen.agree
  simp only [List.getElem?_map, found, Option.map_some] at h
  obtain ⟨N, at', same⟩ := Option.map_eq_some_iff.mp h.symm
  rw [List.getD_eq_getElem?_getD, at']
  exact same

theorem keyMatch_strip {env : ConLeche.Env} {p : ConLeche.BlockShape} {tys : List ConLeche.Expr}
    {M N : ConLeche.TargetMajor} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (same : stripM M = stripM N) : KeyMatch env p tys M us ds ↔ KeyMatch env p tys N us ds := by
  have lvls : M.lvls = N.lvls := congrArg (·.lvls) same
  have ds' : M.ds = N.ds := congrArg (·.ds) same
  have pfvs : M.pfvs = N.pfvs := congrArg (·.pfvs) same
  unfold KeyMatch
  rw [lvls, ds', pfvs]

/-- A property of the recursive fields from index `i` on. -/
def From (x : ConLeche.ClassCtor) (i : Nat) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ f t tele, i ≤ f → x.kinds.getD f .ordinary = .recursive t tele → P f t tele

theorem From.stop {x : ConLeche.ClassCtor} {i : Nat} {P : Nat → Nat → Nat → Prop}
    (le : x.kinds.length ≤ i) : From x i P := by
  intro f t tele low kind
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le.trans low)] at kind
  cases kind

theorem From.ordinary {x : ConLeche.ClassCtor} {i : Nat} {P : Nat → Nat → Nat → Prop}
    (here : x.kinds[i]? = some .ordinary) (rest : From x (i+1) P) : From x i P := by
  intro f t tele low kind
  rcases Nat.eq_or_lt_of_le low with rfl | later
  · rw [List.getD_eq_getElem?_getD, here] at kind
    cases kind
  · exact rest f t tele later kind

theorem From.recursive {x : ConLeche.ClassCtor} {i t tele : Nat} {P : Nat → Nat → Nat → Prop}
    (here : x.kinds[i]? = some (.recursive t tele)) (head : P i t tele) (rest : From x (i+1) P) :
    From x i P := by
  intro f t' tele' low kind
  rcases Nat.eq_or_lt_of_le low with rfl | later
  · rw [List.getD_eq_getElem?_getD, here, Option.getD_some, ConLeche.ClassField.recursive.injEq] at kind
    rw [← kind.1, ← kind.2]
    exact head
  · exact rest f t' tele' later kind

theorem specs_length (g : ConLeche.ClassGen) (x : ConLeche.ClassCtor) : (specsOf g x).length = x.nF := by
  simp [specsOf]

theorem specs_cons {x : ConLeche.ClassCtor} {i : Nat} {kind : ConLeche.ClassField}
    (length : x.kinds.length = x.nF) (here : x.kinds[i]? = some kind) :
    (specsOf g x).drop i = (match kind with
      | .ordinary => none
      | .recursive t tele => some ((g.cls.getD t default).nPc, tele)) :: (specsOf g x).drop (i+1) := by
  have inside : i < x.nF := length ▸ (List.getElem?_eq_some_iff.mp here).1
  rw [List.drop_eq_getElem_cons (by rw [specs_length]; exact inside)]
  congr 1
  simp only [specsOf, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, here,
    Option.getD_some]
  cases kind <;> rfl

/-- The constructor of a class table is fixed by its two indices. -/
theorem entry_unique {i j : Nat} {x y : ConLeche.ClassCtor} (hx : (g.ctors.getD i [])[j]? = some x)
    (hy : (g.ctors.getD i [])[j]? = some y) : x = y :=
  Option.some.inj (hx.symm.trans hy)

theorem Generator.kinds_at (gen : Generator H g) {i j : Nat} {x : ConLeche.ClassCtor}
    (h : (g.ctors.getD i [])[j]? = some x) : x.kinds.length = x.nF :=
  gen.kinds i x (List.mem_of_getElem? h)

theorem next_index {i : F} (small : i.val < 2 ^ 28) :
    (1 + i : F).val = i.val + 1 ∧ 2 ^ 28 - (1 + i : F).val < 2 ^ 28 - i.val := by
  have next : (1 + i : F).val = i.val + 1 := valAddOne small
  exact ⟨next, by omega⟩

theorem index_past {x y : F} (small : x.val < 2 ^ 28) (gap : (y + x * (-1) : F).val < 2 ^ 28) :
    x.val ≤ y.val := le28 small gap (by grind)

theorem val_add_small {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) :
    (x + y).val = y.val + x.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.add_comm]

/-! ## Telescopes -/

/-- Every NpTeleRel request denotes the comparison of two field telescopes. -/
theorem npTeleRel_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkTeleRel key = true) (reads : Outside events d traces block first B H)
    (gen : Generator H g) (rows : Rows events d traces block first B H g rd)
    (fieldRel : ∀ {n i a b : F}, Unit events 321 [n, i, a, b] →
      fieldRelB n.val i.val (readE B d traces a) (readE B d traces b) = true)
    {i j f a b : F} (sent : Unit events 320 [block, first, i, j, f, a, b]) :
    ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
      teleRelB ((specsOf g x).drop f.val) (readE B d traces a) (readE B d traces b) = true := by
  induction rank : 2 ^ 28 - f.val using Nat.strong_induction_on generalizing f a b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 320 ≠ 2) sent
    simp only [teleRelMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · obtain ⟨x, _, found, _, count, _, _⟩ := rows.genCtor (live.request (bus := 234)
        (message := [c 51, c 61, c 58, c 67, c 76, c 70, c 100, c 109, c 73]) (by decide))
      have past := index_past (live.natBound (col := 70) (by decide))
        (live.bound (s := ⟨c 25, .add (c 64) (.mul (c 70) (k (-1))), 118, 119⟩) (by decide) live.live)
      simp only [total] at found count
      refine ⟨x, found, ?_⟩
      rw [List.drop_eq_nil_of_le (by rw [specs_length, count]; exact past)]
      simp only [teleRelB]
    · obtain ⟨x, found, ordinary, _⟩ := rows.kind (live.request (bus := 235)
        (message := [c 87, c 97, c 94, c 103, c 100, k 0, c 106, c 109]) (by decide))
      obtain ⟨next, less⟩ := next_index (live.natBound (col := 100) (by decide))
      obtain ⟨y, found', rest⟩ := ih _ less (live.request (bus := 320)
        (message := [c 87, c 97, c 94, c 103, .add (k 1) (c 100), c 51, c 78]) (by decide)) rfl
      have left := Infer.forall_at B.names store live (start := 33) (dom := 42) (body := 51)
        (by decide) (by decide) (by decide) (by decide)
      have right := Infer.forall_at B.names store live (start := 60) (dom := 69) (body := 78)
        (by decide) (by decide) (by decide) (by decide)
      simp only [total] at found ordinary rest
      obtain rfl := entry_unique found' found
      refine ⟨y, found, ?_⟩
      rw [specs_cons (gen.kinds_at found) (ordinary trivial)]
      simp only [readE] at rest ⊢
      rw [left, right]
      simp only [teleRelB, Bool.true_and]
      change teleRelB (List.drop (1 + cell r.cur 100 : F).val _) _ _ = true at rest
      rwa [next] at rest
    · obtain ⟨x, found, _, recursive⟩ := rows.kind (live.request (bus := 235)
        (message := [c 87, c 97, c 94, c 103, c 100, k 1, c 106, c 167]) (by decide))
      obtain ⟨M, major, _, _, _, count, _, _⟩ := reads.cls (live.request (bus := 232)
        (message := [c 87, c 97, c 106, c 118, c 149, c 142, c 164, c 161, c 155, c 158, c 109])
        (by decide))
      obtain ⟨next, less⟩ := next_index (live.natBound (col := 100) (by decide))
      obtain ⟨y, found', rest⟩ := ih _ less (live.request (bus := 320)
        (message := [c 87, c 97, c 94, c 103, .add (k 1) (c 100), c 51, c 78]) (by decide)) rfl
      have field := fieldRel (live.request (bus := 321) (message := [c 164, c 167, c 42, c 69]) (by decide))
      have left := Infer.forall_at B.names store live (start := 33) (dom := 42) (body := 51)
        (by decide) (by decide) (by decide) (by decide)
      have right := Infer.forall_at B.names store live (start := 60) (dom := 69) (body := 78)
        (by decide) (by decide) (by decide) (by decide)
      simp only [total] at found recursive rest major count field
      obtain rfl := entry_unique found' found
      have nPc : (g.cls.getD (cell r.cur 106).val default).nPc = (cell r.cur 164).val :=
        (congrArg (·.nPc) (class_at gen major)).trans count
      refine ⟨y, found, ?_⟩
      rw [specs_cons (gen.kinds_at found) (recursive trivial)]
      simp only [readE] at rest field ⊢
      rw [left, right]
      simp only [teleRelB, nPc, field, Bool.true_and]
      change teleRelB (List.drop (1 + cell r.cur 100 : F).val _) _ _ = true at rest
      rwa [next] at rest

/-! ## Recursive leaves -/

theorem term_apps (names : Names) (f : VLean.Expr) (xs : List VLean.Expr) :
    term names id (xs.foldl VLean.Expr.app f) =
      ConLeche.Expr.mkAppN (term names id f) (xs.map (term names id)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

/-- The leaf clause of `RowRefAt` at one recursive field. -/
def LeafAt (H : Header) (g : ConLeche.ClassGen) (x : ConLeche.ClassCtor) (ty : ConLeche.Expr)
    (f t tele : Nat) : Prop :=
  ∃ bs l us, canonLeaf (H.shape.nP + H.shape.k) x.nF ty f tele = some (bs, l) ∧
    l.getAppFn = .const (g.cls.getD t default).ind us ∧
    (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
      (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc H.shape.memberNames 0 0 = true

/-- The clause of `RowMatch` at one recursive field. -/
def MatchAt (B : Bundle) (H : Header) (g : ConLeche.ClassGen) (x : ConLeche.ClassCtor)
    (ty : ConLeche.Expr) (f t tele : Nat) : Prop :=
  ∃ bs l us, canonLeaf (H.shape.nP + H.shape.k) x.nF ty f tele = some (bs, l) ∧
    l.getAppFn = .const (g.cls.getD t default).ind us ∧
    KeyMatch B.view H.shape H.formerTys (g.cls.getD t default) us
      (l.getAppArgs.take (g.cls.getD t default).nPc)

/-- A constant whose slot and level array are named by columns. -/
theorem head_const
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start slot us : Nat}
    (mem : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 3) ∈ m.zeros)
    (target : eq m.selector (start+2) (c slot) ∈ m.zeros)
    (levels : eq m.selector (start+3) (c us) ∈ m.zeros) :
    readE B d traces (cell r.cur start) = .const (name d (cell r.cur slot)) (readL B traces (cell r.cur us)) := by
  have read := (expr_const store live mem).2 (live.column tag)
  rw [live.column target, live.column levels] at read
  simp only [readE, Shift.readTerm, read, term]
  rfl

/-- The occurrence test only grows with the list of names. -/
theorem nestOcc_mono {small large : List ConLeche.Name} (sub : ∀ n ∈ small, n ∈ large) (lo hi : Nat) :
    ∀ e : ConLeche.Expr, e.nestOcc small lo hi = true → e.nestOcc large lo hi = true
  | .bvar _, h | .sort _, h | .lit _, h | .fvar _ _, h => h
  | .const n _, h => by
    simp only [ConLeche.Expr.nestOcc, List.contains_iff_mem] at h ⊢
    exact sub n h
  | .app a b, h | .lam a b, h | .forallE a b, h => by
    simp only [ConLeche.Expr.nestOcc, Bool.or_eq_true] at h ⊢
    exact h.imp (nestOcc_mono sub lo hi a) (nestOcc_mono sub lo hi b)
  | .letE a b e, h => by
    simp only [ConLeche.Expr.nestOcc, Bool.or_eq_true] at h ⊢
    exact h.imp (Or.imp (nestOcc_mono sub lo hi a) (nestOcc_mono sub lo hi b)) (nestOcc_mono sub lo hi e)
  | .proj _ _ e, h => nestOcc_mono sub lo hi e h

/-- The names read by the occurrence family are among those of the header's
name array; the header reading also has an entry for a non-constant. -/
theorem occurNames_sub (names : Names) (d : Decoders) (traces : List (Option Trace)) (xs : F) :
    ∀ n ∈ Occur.readNames names d traces xs, n ∈ Replace.readNames names d traces xs := by
  intro n mem
  obtain ⟨slot, among, rfl⟩ := List.mem_map.mp mem
  obtain ⟨e, inside, constant⟩ := List.mem_filterMap.mp among
  cases e with
  | const s us =>
    cases constant
    exact List.mem_map.mpr ⟨_, inside, rfl⟩
  | _ => cases constant

/-- Every NpRowRefLeaf request denotes the leaf clause for the later fields. -/
theorem npRowRefLeaf_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkRowRefLeaf key = true)
    (reads : Outside events d traces block first B H) (ident : Identity events d traces B digest)
    (gen : Generator H g) (rows : Rows events d traces block first B H g rd)
    (leafs : ∀ {base nF ty i tele bs l : F}, Unit events 322 [base, nF, ty, i, tele, bs, l] →
      canonLeaf base.val nF.val (readE B d traces ty) i.val tele.val =
        some (readA B d traces bs, readE B d traces l))
    {i j ty f : F} (sent : Unit events 319 [block, first, i, j, ty, f]) :
    ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
      From x f.val (LeafAt H g x (readE B d traces ty)) := by
  induction rank : 2 ^ 28 - f.val using Nat.strong_induction_on generalizing f with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 319 ≠ 2) sent
    simp only [rowRefLeafMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · obtain ⟨x, _, found, _, count, _, _⟩ := rows.genCtor (live.request (bus := 234)
        (message := [c 33, c 43, c 40, c 49, c 58, c 52, c 91, c 100, c 55]) (by decide))
      have past := index_past (live.natBound (col := 52) (by decide))
        (live.bound (s := ⟨c 23, .add (c 46) (.mul (c 52) (k (-1))), 109, 110⟩) (by decide) live.live)
      simp only [total] at found count
      exact ⟨x, found, .stop (by rw [gen.kinds_at found, count]; exact past)⟩
    · obtain ⟨x, found, _, recursive⟩ := rows.kind (live.request (bus := 235)
        (message := [c 42, c 73, c 56, c 104, c 92, k 1, c 256, c 324]) (by decide))
      obtain ⟨y, _, found', _, count, _, _⟩ := rows.genCtor (live.request (bus := 234)
        (message := [c 42, c 73, c 56, c 104, c 225, c 142, c 336, c 345, c 216]) (by decide))
      obtain ⟨nP, members, _⟩ := rows.counts (live.request (bus := 222)
        (message := [c 42, c 73, c 194, c 170, c 148, c 119, c 107, c 151, c 136, c 157, c 139, c 145,
          c 154, c 160, c 203, c 249, c 101, c 213]) (by decide))
      have leaf := leafs (live.request (bus := 322)
        (message := [.add (c 107) (c 148), c 142, c 327, c 92, c 324, c 49, c 110]) (by decide))
      have spine := Apart.spine_of_request (B := B) store checks.apart
        (live.request (bus := 15) (message := [c 110, c 76, c 122]) (by decide))
      obtain ⟨M, major, ind, _, _, nPc, _, _⟩ := reads.cls (live.request (bus := 232)
        (message := [c 42, c 73, c 256, c 275, c 306, c 299, c 321, c 318, c 312, c 315, c 259])
        (by decide))
      have pre := take_of_request (B := B) store checks
        (live.request (bus := 197) (message := [c 122, c 321, c 187]) (by decide))
      have app := Judgment.Quotient.readsApps store checks.apps
        (live.request (bus := 61) (message := [c 76, c 187, c 33]) (by decide))
      have names := (reads.header (live.request (bus := 223)
        (message := [c 42, c 73, c 173, c 85, c 268, c 180, c 59, c 95, c 219, c 197, c 66, c 163,
          c 206, c 129]) (by decide))).2.2.1
      have occurs := Occur.npOcc_of_request store checks.occ
        (Occur.indMemberReads_of_inventory store checks.apart.member ident.slots) B.names
        (Apart.bundle_constants B)
        (live.request (bus := 181) (message := [c 33, c 163, k 0, k 0, k 1]) (by decide))
      have head := head_const (B := B) store live (start := 76) (slot := 275) (us := 354) (by decide)
        (by decide) (by decide) (by decide)
      obtain ⟨next, less⟩ := next_index (live.natBound (col := 92) (by decide))
      obtain ⟨z, found'', rest⟩ := ih _ less (live.request (bus := 319)
        (message := [c 42, c 73, c 56, c 104, c 327, .add (k 1) (c 92)]) (by decide)) rfl
      simp only [total] at found recursive found' count nP members leaf spine major ind nPc pre app names occurs
      obtain rfl := entry_unique found' found
      obtain rfl := entry_unique found'' found
      change From _ (1 + cell r.cur 92 : F).val _ at rest
      rw [next] at rest
      rw [val_add_small (live.natBound (col := 107) (by decide)) (live.natBound (col := 148) (by decide)),
        ← nP, ← members, ← count] at leaf
      have same := class_at gen major
      have sameInd : (g.cls.getD (cell r.cur 256).val default).ind = name d (cell r.cur 275) :=
        (congrArg (·.ind) same).trans ind
      have sameCount : (g.cls.getD (cell r.cur 256).val default).nPc = (cell r.cur 321).val :=
        (congrArg (·.nPc) same).trans nPc
      refine ⟨z, found, .recursive (recursive trivial) ⟨_, _, readL B traces (cell r.cur 354), leaf, ?_, ?_⟩ rest⟩
      · rw [spine.1, head, sameInd]
      · have value : readE B d traces (cell r.cur 33) =
            ConLeche.Expr.mkAppN (readE B d traces (cell r.cur 76)) (readA B d traces (cell r.cur 187)) := by
          simp only [readE, readA, Shift.readTerm, Shift.readTerms, app, term_apps]
        have sub := occurNames_sub B.names (Arrays.withLevels d traces) traces (cell r.cur 163)
        rw [names] at sub
        change (1 : F) = Occur.bit ((readE B d traces (cell r.cur 33)).nestOcc _ 0 0) at occurs
        rw [value, head, pre, ← spine.2] at occurs
        rw [sameInd, sameCount]
        refine nestOcc_mono sub 0 0 _ ?_
        revert occurs
        cases ConLeche.Expr.nestOcc _ 0 0 (ConLeche.Expr.mkAppN _ _) with
        | false => exact fun h => absurd h (by decide)
        | true => exact fun _ => rfl
    · obtain ⟨x, found, ordinary, _⟩ := rows.kind (live.request (bus := 235)
        (message := [c 27, c 37, c 34, c 43, c 40, k 0, c 46, c 49]) (by decide))
      obtain ⟨next, less⟩ := next_index (live.natBound (col := 40) (by decide))
      obtain ⟨y, found', rest⟩ := ih _ less (live.request (bus := 319)
        (message := [c 27, c 37, c 34, c 43, c 52, .add (k 1) (c 40)]) (by decide)) rfl
      simp only [total] at found ordinary
      obtain rfl := entry_unique found' found
      change From _ (1 + cell r.cur 40 : F).val _ at rest
      rw [next] at rest
      exact ⟨y, found, .ordinary (ordinary trivial) rest⟩

/-- Every NpRowMatch request denotes the literal match of the later fields'
leaves with their callee classes. -/
theorem npRowMatch_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkRowMatch key = true)
    (reads : Outside events d traces block first B H)
    (gen : Generator H g) (rows : Rows events d traces block first B H g rd)
    (leafs : ∀ {base nF ty i tele bs l : F}, Unit events 322 [base, nF, ty, i, tele, bs, l] →
      canonLeaf base.val nF.val (readE B d traces ty) i.val tele.val =
        some (readA B d traces bs, readE B d traces l))
    (keyMatch : ∀ {i us ds : F}, Unit events 310 [block, first, i, us, ds] →
      ∃ M, H.classes[i.val]? = some M ∧
        KeyMatch B.view H.shape H.formerTys M (readL B traces us) (readA B d traces ds))
    {i j ty f : F} (sent : Unit events 323 [block, first, i, j, ty, f]) :
    ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
      From x f.val (MatchAt B H g x (readE B d traces ty)) := by
  induction rank : 2 ^ 28 - f.val using Nat.strong_induction_on generalizing f with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 323 ≠ 2) sent
    simp only [rowMatchMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · obtain ⟨x, _, found, _, count, _, _⟩ := rows.genCtor (live.request (bus := 234)
        (message := [c 33, c 43, c 40, c 49, c 58, c 52, c 91, c 100, c 55]) (by decide))
      have past := index_past (live.natBound (col := 52) (by decide))
        (live.bound (s := ⟨c 31, .add (c 46) (.mul (c 52) (k (-1))), 109, 110⟩) (by decide) live.live)
      simp only [total] at found count
      exact ⟨x, found, .stop (by rw [gen.kinds_at found, count]; exact past)⟩
    · obtain ⟨x, found, _, recursive⟩ := rows.kind (live.request (bus := 235)
        (message := [c 33, c 50, c 47, c 68, c 62, k 1, c 173, c 234]) (by decide))
      obtain ⟨y, _, found', _, count, _, _⟩ := rows.genCtor (live.request (bus := 234)
        (message := [c 33, c 50, c 47, c 68, c 142, c 99, c 246, c 255, c 139]) (by decide))
      obtain ⟨nP, members, _⟩ := rows.counts (live.request (bus := 222)
        (message := [c 33, c 50, c 130, c 120, c 105, c 83, c 71, c 108, c 93, c 114, c 96, c 102,
          c 111, c 117, c 133, c 166, c 65, c 136]) (by decide))
      have leaf := leafs (live.request (bus := 322)
        (message := [.add (c 71) (c 105), c 99, c 237, c 62, c 234, c 40, c 74]) (by decide))
      have spine := Apart.spine_of_request (B := B) store checks.apart
        (live.request (bus := 15) (message := [c 74, c 53, c 86]) (by decide))
      obtain ⟨M, major, ind, _, _, nPc, _, _⟩ := reads.cls (live.request (bus := 232)
        (message := [c 33, c 50, c 173, c 185, c 216, c 209, c 231, c 228, c 222, c 225, c 176])
        (by decide))
      have pre := take_of_request (B := B) store checks
        (live.request (bus := 197) (message := [c 86, c 231, c 123]) (by decide))
      obtain ⟨N, major', literal⟩ := keyMatch (live.request (bus := 310)
        (message := [c 33, c 50, c 173, c 264, c 123]) (by decide))
      have head := head_const (B := B) store live (start := 53) (slot := 185) (us := 264) (by decide)
        (by decide) (by decide) (by decide)
      obtain ⟨next, less⟩ := next_index (live.natBound (col := 62) (by decide))
      obtain ⟨z, found'', rest⟩ := ih _ less (live.request (bus := 323)
        (message := [c 33, c 50, c 47, c 68, c 237, .add (k 1) (c 62)]) (by decide)) rfl
      simp only [total] at found recursive found' count nP members leaf spine major ind nPc pre major' literal
      obtain rfl := entry_unique found' found
      obtain rfl := entry_unique found'' found
      change From _ (1 + cell r.cur 62 : F).val _ at rest
      rw [next] at rest
      rw [val_add_small (live.natBound (col := 71) (by decide)) (live.natBound (col := 105) (by decide)),
        ← nP, ← members, ← count] at leaf
      have same := class_at gen major
      have sameInd : (g.cls.getD (cell r.cur 173).val default).ind = name d (cell r.cur 185) :=
        (congrArg (·.ind) same).trans ind
      have sameCount : (g.cls.getD (cell r.cur 173).val default).nPc = (cell r.cur 231).val :=
        (congrArg (·.nPc) same).trans nPc
      refine ⟨z, found, .recursive (recursive trivial) ⟨_, _, readL B traces (cell r.cur 264), leaf, ?_, ?_⟩ rest⟩
      · rw [spine.1, head, sameInd]
      · rw [spine.2, sameCount, ← pre]
        exact (keyMatch_strip (class_at gen major')).mpr literal
    · obtain ⟨x, found, ordinary, _⟩ := rows.kind (live.request (bus := 235)
        (message := [c 27, c 37, c 34, c 43, c 40, k 0, c 46, c 49]) (by decide))
      obtain ⟨next, less⟩ := next_index (live.natBound (col := 40) (by decide))
      obtain ⟨y, found', rest⟩ := ih _ less (live.request (bus := 323)
        (message := [c 27, c 37, c 34, c 43, c 52, .add (k 1) (c 40)]) (by decide)) rfl
      simp only [total] at found ordinary
      obtain rfl := entry_unique found' found
      change From _ (1 + cell r.cur 40 : F).val _ at rest
      rw [next] at rest
      exact ⟨y, found, .ordinary (ordinary trivial) rest⟩

/-- Every NpRowRef request denotes agreement of a row's type with the walked
datum of the requested constructor. The name of the row is the premise which
`rowcls-match` discharges. -/
theorem npRowRef_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkRowRef key = true)
    (rows : Rows events d traces block first B H g rd)
    (teleRel : ∀ {i j f a b : F}, Unit events 320 [block, first, i, j, f, a, b] →
      ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
        teleRelB ((specsOf g x).drop f.val) (readE B d traces a) (readE B d traces b) = true)
    (leaf : ∀ {i j ty f : F}, Unit events 319 [block, first, i, j, ty, f] →
      ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
        From x f.val (LeafAt H g x (readE B d traces ty)))
    {i j ty : F} (sent : Unit events 318 [block, first, i, j, ty]) :
    ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
      ∀ e : ConLeche.NestCtorNf, e.ctor = x.cv.name → e.ty = readE B d traces ty →
        RowRefAt H.shape g rd i.val x x.tyN e := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 318 ≠ 2) sent
  simp only [rowRefMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
  obtain ⟨x, ihs, found, _, count, walked, minor⟩ := rows.genCtor (live.request (bus := 234)
    (message := [c 51, c 70, c 67, c 83, c 134, c 98, c 174, c 183, c 131]) (by decide))
  obtain ⟨nP, members, _⟩ := rows.counts (live.request (bus := 222)
    (message := [c 51, c 70, c 122, c 119, c 104, c 89, c 86, c 107, c 92, c 113, c 95, c 101, c 110,
      c 116, c 125, c 158, c 80, c 128]) (by decide))
  have eraseN := erase_of_request (B := B) store checks
    (live.request (bus := 177) (message := [c 183, c 33]) (by decide))
  have eraseT := erase_of_request (B := B) store checks
    (live.request (bus := 177) (message := [c 165, c 42]) (by decide))
  obtain ⟨y, found', tele⟩ := teleRel (live.request (bus := 320)
    (message := [c 51, c 70, c 67, c 83, k 0, c 33, c 42]) (by decide))
  have opened := Tele.npOpen_of_request store checks.open_ checks.apart.infer.concat
    checks.apart.infer.one B.names (live.request (bus := 202)
      (message := [c 165, c 98, .add (c 86) (c 104), c 73, c 58]) (by decide))
  have fields := rows.fields (live.request (bus := 355)
    (message := [c 51, c 70, c 67, c 83, c 131, c 73, k 0]) (by decide))
  obtain ⟨z, found'', leaves⟩ := leaf (live.request (bus := 319)
    (message := [c 51, c 70, c 67, c 83, c 165, k 0]) (by decide))
  simp only [total] at found count walked minor nP members eraseN eraseT found' found'' fields
  simp only [total] at tele opened leaves
  change teleRelB (specsOf g y) _ _ = true at tele
  obtain rfl := entry_unique found' found
  obtain rfl := entry_unique found'' found
  rw [val_add_small (live.natBound (col := 86) (by decide)) (live.natBound (col := 104) (by decide)),
    ← nP, ← members, ← count] at opened
  refine ⟨z, found, fun e ctor type => ⟨ctor, ?_, ?_, ?_⟩⟩
  · rw [walked, type, ← eraseN, ← eraseT]
    exact tele
  · intro s ihs' slot
    rw [minor] at slot
    have same : ((cell r.cur 131).val, ihs) = (s, ihs') := Except.ok.inj slot
    simp only [Prod.mk.injEq] at same
    rw [type, ← same.2]
    exact ⟨_, _, opened, fields z ihs found minor⟩
  · intro f t tele' kind
    rw [type]
    exact leaves f t tele' (Nat.zero_le _) kind

end VLean.K.Nested.Select
