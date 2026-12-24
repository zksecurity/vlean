import Proof.K.Nested.Select.Fields

/-! NpRowClsCtor (bus 309), NpRowCls (bus 308) and NpRow (bus 307): the
class selection of one recorded row. -/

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

/-- The constructor list of a class. -/
abbrev ctorsOf (H : Header) (i : Nat) := (H.classes.getD i default).ctors

/-- The meaning of one constructor search: from index `j` on, no constructor
has the name (`hit = 0`), or the one at index `at'` has it (`hit = 1`). -/
def Search (H : Header) (i : Nat) (n : ConLeche.Name) (j : Nat) (hit : F) (at' : Nat) : Prop :=
  (hit = 0 → ∀ q ∈ (ctorsOf H i).drop j, q.1.name ≠ n) ∧
    (hit = 1 → j ≤ at' ∧ ∃ q, (ctorsOf H i)[at']? = some q ∧ q.1.name = n)

/-- Every NpRowClsCtor request denotes one constructor search. -/
theorem npRowClsCtor_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkCtor key = true) (slots : Function.Injective d.slot)
    (reads : Outside events d traces block first B H) (rows : Rows events d traces block first B H g rd)
    {i slot j hit at' : F} (sent : Unit events 309 [block, first, i, slot, j, hit, at']) :
    Search H i.val (name d slot) j.val hit at'.val := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 309 ≠ 2) sent
    simp only [ctorMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · obtain ⟨q, found, named⟩ := rows.clsCtor (live.request (bus := 233)
        (message := [c 10, c 44, c 17, c 50, c 56, c 53]) (by decide))
      have ne := Replace.reject_of_live live (bit := 80)
        (value := .add (.mul (c 20) (k (-1))) (c 56)) (by decide)
      obtain ⟨next, less⟩ := next_index (live.natBound (col := 50) (by decide))
      obtain ⟨miss, found'⟩ := ih _ less (live.request (bus := 309)
        (message := [c 10, c 44, c 17, c 20, .add (k 1) (c 50), c 47, c 7]) (by decide)) rfl
      simp only [total] at found named ne
      change _ → ∀ q ∈ (ctorsOf H _).drop (1 + cell r.cur 50 : F).val, _ at miss
      change _ → (1 + cell r.cur 50 : F).val ≤ _ ∧ _ at found'
      rw [next] at miss found'
      refine ⟨fun zero p mem => ?_, fun one => ⟨Nat.le_of_succ_le (found' one).1, (found' one).2⟩⟩
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp found
      rw [List.drop_eq_getElem_cons inside, List.mem_cons] at mem
      rcases mem with rfl | later
      · rw [value, named]
        intro same
        apply ne
        rw [name_injective slots same]
        grind
      · exact miss zero p later
    · obtain ⟨M, major, _, _, _, _, count, _⟩ := reads.cls (live.request (bus := 232)
        (message := [c 22, c 56, c 29, c 68, c 102, c 95, c 117, c 114, c 108, c 111, c 59]) (by decide))
      have past := index_past (live.natBound (col := 111) (by decide))
        (live.bound (s := ⟨c 18, .add (c 92) (.mul (c 111) (k (-1))), 120, 121⟩) (by decide) live.live)
      simp only [total] at major count
      refine ⟨fun _ p mem => ?_, fun one => absurd one (by decide)⟩
      rw [ctorsOf, List.getD_eq_getElem?_getD, major, Option.getD_some,
        List.drop_eq_nil_of_le (by rw [count]; exact past)] at mem
      cases mem
    · obtain ⟨q, found, named⟩ := rows.clsCtor (live.request (bus := 233)
        (message := [c 27, c 61, c 34, c 64, c 37, c 67]) (by decide))
      exact ⟨fun zero => absurd zero (by decide), fun _ => ⟨Nat.le_refl _, q, found, named⟩⟩

/-- Both clauses of `RowSelectAt` at class `i`. -/
def ClassAt (B : Bundle) (H : Header) (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead)
    (e : ConLeche.NestCtorNf) (i : Nat) : Prop :=
  (∀ M, H.classes[i]? = some M → M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatch B.view H.shape H.formerTys M e.lvls e.ds ∨
      KeyApartAt B.source B.stage B.params B.view H.shape H.formerTys M e.lvls e.ds) ∧
  ∀ x ∈ g.ctors.getD i [], e.ctor = x.cv.name →
    KeyMatch B.view H.shape H.formerTys (H.classes.getD i default) e.lvls e.ds →
      RowRefAt H.shape g rd i x x.tyN e ∧ RowMatch B.view H.shape H.formerTys g x e

/-- The two constructor tables have the same names at each index. -/
theorem Generator.name_at (gen : Generator H g) {i j : Nat} {x : ConLeche.ClassCtor}
    {q : ConLeche.ConstantVal × Nat} (hx : (g.ctors.getD i [])[j]? = some x)
    (hq : (ctorsOf H i)[j]? = some q) : x.cv.name = q.1.name := by
  have h := congrArg (·[j]?) (gen.ctors i)
  simp only [List.getElem?_map, hx, Option.map_some] at h
  rw [hq, Option.map_some] at h
  exact Option.some.inj h

/-- A constructor of a class is fixed by its name. -/
theorem Generator.unique (gen : Generator H g) {i : Nat} {x y : ConLeche.ClassCtor}
    (hx : x ∈ g.ctors.getD i []) (hy : y ∈ g.ctors.getD i []) (same : x.cv.name = y.cv.name) : x = y :=
  List.inj_on_of_nodup_map (gen.distinct i) hx hy same

/-- Every NpRowCls request denotes the selection clauses at the classes
below its index. -/
theorem npRowCls_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkCls key = true) (gen : Generator H g)
    (search : ∀ {i slot j hit at' : F}, Unit events 309 [block, first, i, slot, j, hit, at'] →
      Search H i.val (name d slot) j.val hit at'.val)
    (keyMatch : ∀ {i us ds : F}, Unit events 310 [block, first, i, us, ds] →
      ∃ M, H.classes[i.val]? = some M ∧
        KeyMatch B.view H.shape H.formerTys M (readL B traces us) (readA B d traces ds))
    (keyMatchNo : ∀ {i us ds : F}, Unit events 311 [block, first, i, us, ds] →
      ∃ M, H.classes[i.val]? = some M ∧
        ¬ KeyMatch B.view H.shape H.formerTys M (readL B traces us) (readA B d traces ds))
    (keyApart : ∀ {i us ds : F}, Unit events 324 [block, first, i, us, ds] →
      ∃ M, H.classes[i.val]? = some M ∧
        KeyApartAt B.source B.stage B.params B.view H.shape H.formerTys M (readL B traces us)
          (readA B d traces ds))
    (rowRef : ∀ {i j ty : F}, Unit events 318 [block, first, i, j, ty] →
      ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
        ∀ e : ConLeche.NestCtorNf, e.ctor = x.cv.name → e.ty = readE B d traces ty →
          RowRefAt H.shape g rd i.val x x.tyN e)
    (rowMatch : ∀ {i j ty f : F}, Unit events 323 [block, first, i, j, ty, f] →
      ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
        From x f.val (MatchAt B H g x (readE B d traces ty)))
    {ctor us ds ty n : F} (sent : Unit events 308 [block, first, ctor, us, ds, ty, n])
    {e : ConLeche.NestCtorNf} (hctor : e.ctor = name d ctor) (hus : e.lvls = readL B traces us)
    (hds : e.ds = readA B d traces ds) (hty : e.ty = readE B d traces ty) :
    ∀ i < n.val, ClassAt B H g rd e i := by
  induction rank : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 308 ≠ 2) sent
    simp only [clsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · obtain ⟨next, _⟩ := next_index (live.natBound (col := 43) (by decide))
      have before := ih _ (by rw [next]; exact Nat.lt_succ_self _) (live.request (bus := 308)
        (message := [c 36, c 77, c 46, c 80, c 70, c 86, c 43]) (by decide)) rfl
      obtain ⟨M, major, no⟩ := keyMatchNo (live.request (bus := 311)
        (message := [c 36, c 77, c 43, c 80, c 70]) (by decide))
      obtain ⟨N, major', apart⟩ := keyApart (live.request (bus := 324)
        (message := [c 36, c 77, c 43, c 80, c 70]) (by decide))
      simp only [total] at before major major' no apart
      intro i low
      rw [next] at low
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with earlier | rfl
      · exact before i earlier
      · refine ⟨fun P at' _ => Or.inr ?_, fun x _ _ literal => absurd literal ?_⟩
        · rw [← Option.some.inj (major'.symm.trans at'), hus, hds]
          exact apart
        · rw [List.getD_eq_getElem?_getD, major, Option.getD_some, hus, hds]
          exact no
    · obtain ⟨next, _⟩ := next_index (live.natBound (col := 24) (by decide))
      have before := ih _ (by rw [next]; exact Nat.lt_succ_self _) (live.request (bus := 308)
        (message := [c 17, c 58, c 27, c 61, c 51, c 67, c 24]) (by decide)) rfl
      have none' := (search (live.request (bus := 309)
        (message := [c 17, c 58, c 24, c 27, k 0, k 0, k 0]) (by decide))).1 rfl
      simp only [total] at before none'
      change ∀ q ∈ ctorsOf H _, _ at none'
      intro i low
      rw [next] at low
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with earlier | rfl
      · exact before i earlier
      · refine ⟨fun M major any => ?_, fun x mem named _ => ?_⟩
        · obtain ⟨q, inside, same⟩ := List.any_eq_true.mp any
          refine absurd ((beq_iff_eq.mp same).trans hctor) (none' q ?_)
          rw [ctorsOf, List.getD_eq_getElem?_getD, major]
          exact inside
        · have among : x.cv.name ∈ (ctorsOf H (cell r.cur 24).val).map (·.1.name) := by
            rw [← gen.ctors]
            exact List.mem_map.mpr ⟨x, mem, rfl⟩
          obtain ⟨q, inside, same⟩ := List.mem_map.mp among
          exact absurd (same.trans (named.symm.trans hctor)) (none' q inside)
    · intro i low
      exact absurd low (Nat.not_lt_zero _)
    · obtain ⟨next, _⟩ := next_index (live.natBound (col := 37) (by decide))
      have before := ih _ (by rw [next]; exact Nat.lt_succ_self _) (live.request (bus := 308)
        (message := [c 30, c 71, c 40, c 74, c 64, c 80, c 37]) (by decide)) rfl
      obtain ⟨_, q, hit, named⟩ := (search (live.request (bus := 309)
        (message := [c 30, c 71, c 37, c 40, k 0, k 1, c 27]) (by decide))).2 rfl
      obtain ⟨M, major, literal⟩ := keyMatch (live.request (bus := 310)
        (message := [c 30, c 71, c 37, c 74, c 64]) (by decide))
      obtain ⟨x, found, ref⟩ := rowRef (live.request (bus := 318)
        (message := [c 30, c 71, c 37, c 27, c 80]) (by decide))
      obtain ⟨y, found', fields⟩ := rowMatch (live.request (bus := 323)
        (message := [c 30, c 71, c 37, c 27, c 80, k 0]) (by decide))
      simp only [total] at before hit named major literal found ref found' fields
      obtain rfl := entry_unique found' found
      have ctorName : y.cv.name = name d (cell r.cur 40) := (gen.name_at found hit).trans named
      intro i low
      rw [next] at low
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with earlier | rfl
      · exact before i earlier
      · refine ⟨fun P at' _ => Or.inl ?_, fun x mem named' _ => ?_⟩
        · rw [← Option.some.inj (major.symm.trans at'), hus, hds]
          exact literal
        · obtain rfl := gen.unique mem (List.mem_of_getElem? found)
            (named'.symm.trans (hctor.trans ctorName.symm))
          refine ⟨ref e named' hty, fun f t tele kind => ?_⟩
          rw [hty]
          exact fields f t tele (Nat.zero_le _) kind

/-- Every NpRow request denotes the class selection of the recorded row
which its columns encode. -/
theorem npRow_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkRow key = true) (gen : Generator H g)
    (formers : H.formerTys = H.shape.formers.map (·.type))
    (rows : Rows events d traces block first B H g rd)
    (classes : ∀ {ctor us ds ty n : F}, Unit events 308 [block, first, ctor, us, ds, ty, n] →
      ∀ {e : ConLeche.NestCtorNf}, e.ctor = name d ctor → e.lvls = readL B traces us →
        e.ds = readA B d traces ds → e.ty = readE B d traces ty →
        ∀ i < n.val, ClassAt B H g rd e i)
    {ctor us ds ty : F} (sent : Unit events 307 [block, first, ctor, us, ds, ty])
    {e : ConLeche.NestCtorNf} (hctor : e.ctor = name d ctor) (hus : e.lvls = readL B traces us)
    (hds : e.ds = readA B d traces ds) (hty : e.ty = readE B d traces ty) :
    RowSelectAt B.source B.stage B.params B.view H.shape g rd H.classes e := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 307 ≠ 2) sent
  simp only [rowMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  obtain ⟨_, _, count⟩ := rows.counts (live.request (bus := 222)
    (message := [c 33, c 71, c 116, c 113, c 98, c 80, c 77, c 101, c 89, c 107, c 92, c 95, c 104,
      c 110, c 119, c 125, c 74, c 122]) (by decide))
  have each := classes (live.request (bus := 308)
    (message := [c 33, c 71, c 40, c 83, c 64, c 132, c 92]) (by decide)) hctor hus hds hty
  simp only [total] at count each
  rw [← count] at each
  unfold RowSelectAt
  rw [← formers]
  constructor
  · intro M mem any
    obtain ⟨i, inside, value⟩ := List.getElem_of_mem mem
    exact (each i inside).1 M (List.getElem?_eq_some_iff.mpr ⟨inside, value⟩) any
  · intro i x mem named literal
    rcases Nat.lt_or_ge i H.classes.length with inside | beyond
    · exact (each i inside).2 x mem named literal
    · have empty := gen.ctors i
      rw [List.getD_eq_getElem?_getD (l := H.classes), List.getElem?_eq_none beyond] at empty
      have none' : g.ctors.getD i [] = [] := List.map_eq_nil_iff.mp empty
      rw [none'] at mem
      cases mem

end VLean.K.Nested.Select
