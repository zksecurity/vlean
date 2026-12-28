import Proof.K.Nested.Walk.Records

/-! The literal readings of the walk family: NpInstBind (bus 282), NpInstLit
(bus 281), NpKeyAt (bus 283), NpCrest (bus 289) and NpU4 (bus 278). -/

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

/-- The two header lookups of a rule give its context values. -/
theorem Outside.scope (out : Outside events d traces block first B ctx table P)
    {q nu np large members nr na ns nc nmin nrt nt rp sort isProp rec : F}
    {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F}
    (counts : Unit events 222 [block, first, q, nu, np, large, members, nr, na, ns, nc, nmin, nrt,
      nt, rp, sort, isProp, rec])
    (arrays : Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim,
      names, recs, apps]) : Scope B d traces ctx np names :=
  ⟨(out.counts counts).1, out.arrays arrays, out.named⟩

/-- The fields from an index on, by one step. -/
theorem from_index {Q : Nat → Prop} {i : F} (small : i.val < 2 ^ 28) (here : Q i.val)
    (rest : ∀ q, (1 + i : F).val ≤ q → Q q) : ∀ q, i.val ≤ q → Q q := by
  intro q above
  rw [(Select.next_index small).1] at rest
  rcases Nat.eq_or_lt_of_le above with rfl | later
  · exact here
  · exact rest q later

theorem strip_short {e : ConLeche.Expr} {count : Nat} (h : e.piBinders.1.length < count) :
    e.stripPis count = none := by
  induction e generalizing count with
  | forallE a b _ ih =>
    obtain ⟨n, rfl⟩ : ∃ n, count = n + 1 := ⟨count - 1, by omega⟩
    simp only [ConLeche.Expr.piBinders, List.length_cons] at h
    simp only [ConLeche.Expr.stripPis, ih (count := n) (by omega), Option.map_none]
  | _ =>
    obtain ⟨n, rfl⟩ : ∃ n, count = n + 1 := ⟨count - 1, by omega⟩
    rfl

/-- The entries of an array whose stored loose bound is zero are closed. -/
theorem closed_at (B : Bundle)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) (start : Nat)
    (mem : Apps.arrayRecord m.selector start ∈ m.reads := by decide)
    (tag : on m.selector (c (start+5)) ∈ m.zeros := by decide) :
    ∀ x ∈ readA B d traces (v start), x.bvarB = 0 := by
  have request := live.request mem
  have attributes := (Arrays.expression_array store.batch store.expressions store.arrays
      store.agrees
    (id := v start) (snoc := v (start+1)) (prior := v (start+2)) (entry := v (start+3))
    (len := v (start+4)) (lbr := v (start+5)) (fvb := v (start+6)) request).2.2.1
  rw [show v (start+5) = 0 from live.poly tag] at attributes
  intro x inside
  obtain ⟨e, among, rfl⟩ := List.mem_map.mp inside
  have bound := attributes.lbr_eq
  simp only [ConLeche.Expr.bvarB_eq, boundedTerm]
  generalize Arrays.readArray (Arrays.withLevels d traces) traces (v start) = es at bound among
  induction es with
  | nil => cases among
  | cons y ys ih =>
    simp only [Core.arrayLbr, List.foldr_cons, Fin.val_zero, Nat.max_eq_zero_iff] at bound
    rcases List.mem_cons.mp among with rfl | later
    · exact bound.1
    · exact ih bound.2 later

/-- Every NpInstBind request denotes the absence of nested occurrences in the
binder domains from its index on. -/
theorem npInstBind_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkInstBind key = true) (look : Lookups events d traces B)
    (out : Outside events d traces block first B ctx table P)
    {hi bs i : F} (sent : Unit events 282 [block, first, hi, bs, i]) :
    ∀ b ∈ (readA B d traces bs).drop i.val, b.nestOcc ctx.names ctx.nP hi.val = false := by
  induction rank : 2 ^ 28 - i.val using Nat.strong_induction_on generalizing i with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 282 ≠ 2) sent
    simp only [instBindMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · rw [drop_end (length_at B store live 93).1 (show cell r.cur 106 = cell r.cur 97 from
        live.column (rhs := c 97) (by decide))]
      simp
    · have small := live.natBound (col := 229) (by decide)
      have scope := out.scope (live.request (bus := 222) (message := [c 86, c 100, c 187, c 170, c
          232, c 139, c 136, c 158, c 149, c 164, c 152, c 155, c 161, c 167, c 196, c 215, c 133, c
          206]) (by decide)) (live.request (bus := 223) (message := [c 86, c 100, c 173, c 117, c
          222, c 180, c 103, c 127, c 209, c 190, c 110, c 235, c 199, c 142]) (by decide))
      have free := bit_false (scope.occ look (top := (cell r.cur 124).val) rfl (live.request (bus :=
          181) (message := [c 242, c 235, c 232, c 124, k 0]) (by decide)))
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 282) (message := [c 86, c
          100, c 124, c 93, k 1 +ₑ c 229]) (by decide)) rfl
      have entry := look.get (live.request (bus := 8) (message := [c 93, c 229, c 242]) (by decide))
      simp only [total] at free rest entry
      rw [drop_step entry small]
      intro b mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact free
      · exact rest b later

/-- Every NpInstLit request denotes con-leche's instantiated former. -/
theorem npInstLit_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkInstLit key = true) (binders : checkInstBind key = true)
    (look : Lookups events d traces B) (out : Outside events d traces block first B ctx table P)
    {hi i us ds nI cty : F} (sent : Unit events 281 [block, first, hi, i, us, ds, nI, cty]) :
    InstLit ctx hi.val ⟨name d i, readL B traces us, readA B d traces ds⟩ nI.val
      (readE B d traces cty) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 281 ≠ 2) sent
  simp only [instLitMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  have former := sort_at B store live 179
  have result := sort_at B store live 134
  have count := levels_length B store live 381
  obtain ⟨cv, caps, found, arity, literal, strips, stored⟩ := family_of_requests look out
    (live.request (bus := 241) (message := [c 96, c 166, k 0, c 110, c 93, c 372, c 337, c 324, c
        86, c 143]) (by decide)) (count.1.trans (congrArg Fin.val (show cell r.cur 385 = cell r.cur
        93 from live.column (rhs := c 93) (by decide))))
    (live.request (bus := 201) (message := [c 372, c 176, c 169, c 179]) (by decide)) former
  have strip := look.strip (live.request (bus := 199) (message := [c 372, c 163, c 356, c 347]) (by
      decide))
  have inst := look.instPis (live.request (bus := 203) (message := [c 159, c 363, c 150]) (by
      decide))
  obtain ⟨shape, number⟩ := look.piAll (live.request (bus := 201) (message := [c 150, c 321, c 103,
      c 134]) (by decide))
  have free := npInstBind_of_request store binders look out (live.request (bus := 282) (message :=
      [c 96, c 166, c 216, c 103, k 0]) (by decide))
  have same := look.equiv (live.request (bus := 214) (message := [c 340, c 307, k 2]) (by decide))
  have sort := (out.counts (live.request (bus := 222) (message := [c 96, c 166, c 279, c 262, c 327,
      c 231, c 228, c 250, c 241, c 256, c 244, c 247, c 253, c 259, c 288, c 307, c 225, c 298])
      (by decide))).2
  simp only [total] at strip inst shape number free same sort
  rw [← (length_at B store live 159).1] at strip
  have formed := stored (live.request (bus := 174) (message := [c 372, c 381, c 363]) (by decide))
  simp only [total] at formed
  rw [formed] at inst
  refine ⟨cv, caps, level B.names (Levels.read traces (cell r.cur 136)), found, arity, literal,
      strips _ (Option.isSome_iff_exists.mpr ⟨_, strip⟩), inst, ?_, ?_, ?_, ?_⟩
  · rw [shape]
    exact result
  · rw [shape]
    exact List.any_eq_false.mpr fun b mem => by simp [free b (by simpa using mem)]
  · rw [(show cell r.cur 136 = cell r.cur 340 from live.column (rhs := c 340) (by decide)), ← sort]
    exact same
  · rw [shape]
    exact number

/-- Every NpKeyAt request denotes the typing of a family at a key. -/
theorem npKeyAt_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkKeyAt key = true) (look : Lookups events d traces
        B)
    (out : Outside events d traces block first B ctx table P)
    {depth i us ds : F} (sent : Unit events 283 [block, first, depth, i, us, ds]) :
    KeyAt B.source B.stage B.params B.view ctx depth.val (name d i) (readL B traces us)
      (readA B d traces ds) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 283 ≠ 2) sent
  simp only [keyAtMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  have former := sort_at B store live 157
  have count := levels_length B store live 200
  obtain ⟨cv, caps, found, arity, literal, _, stored⟩ := family_of_requests look out
    (live.request (bus := 241) (message := [c 96, c 144, k 0, c 103, c 93, c 191, c 179, c 176, c
        86, c 127]) (by decide)) (count.1.trans (congrArg Fin.val (show cell r.cur 204 = cell r.cur
        93 from live.column (rhs := c 93) (by decide))))
    (live.request (bus := 201) (message := [c 191, c 154, c 147, c 157]) (by decide)) former
  have typed := Infer.npSpine_of_request store checks.apart.infer checks.apart.inferRows out.infer
    (live.request (bus := 254) (message := [c 96, c 144, k 1, c 173, c 134, c 182, c 137, k 0]) (by
        decide))
  have formed := stored (live.request (bus := 174) (message := [c 191, c 200, c 182]) (by decide))
  simp only [Infer.SpineMeaning, total] at typed formed
  rw [formed] at typed
  exact ⟨cv, caps, found, arity, literal, typed⟩

/-- Every NpCrest request denotes con-leche's constructor type at a key, when
the holes are variables. The hole table may not contain `bvar 0`, which the
replacement reads as an absent entry. The rule itself excludes it for the
parameters `ds` only. -/
theorem npCrest_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkCrest key = true) (look : Lookups events d traces B)
    {names us ds holes cty out' : F}
    (sent : Unit events 289 [block, first, names, us, ds, holes, cty, out'])
    (present : .bvar 0 ∉ readA B d traces holes) :
    ConLeche.nestCrest (readNames B d traces names) (readL B traces us) (readA B d traces ds)
      (readA B d traces holes) (readE B d traces cty) = some (readE B d traces out') := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 289 ≠ 2) sent
  simp only [crestMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  have closed := closed_at B store live 102
  have length := (length_at B store live 102).1
  have places := look.fvars (live.request (bus := 206) (message := [c 160, k 0]) (by decide))
  have opened := look.instPis (live.request (bus := 203) (message := [c 160, c 93, c 126]) (by
      decide))
  have abstracted := look.repApps (live.request (bus := 179) (message := [c 126, c 144, c 167, k 0,
      c 106, c 135]) (by decide))
  have joined := look.concat (live.request (bus := 60) (message := [c 102, c 119, c 109]) (by
      decide))
  simp only [total] at places opened abstracted joined
  have table' : .bvar 0 ∉ readA B d traces (cell r.cur 109) := by
    rw [joined, List.mem_append]
    rintro (inside | inside)
    · have bound := closed _ inside
      simp [ConLeche.Expr.bvarB_eq, ConLeche.Expr.bvarBound] at bound
    · exact present inside
  have replaced := look.repF (live.request (bus := 176) (message := [c 135, c 109, c 151]) (by
      decide)) table'
  simp only [total] at replaced
  rw [(length_at B store live 160).1, (show cell r.cur 164 = cell r.cur 106 from live.column (rhs :=
      c 106) (by decide)),
    ← length] at places
  rw [places] at opened
  rw [← length] at abstracted
  simp only [ConLeche.nestCrest, ConLeche.nestCanonCrest, opened, Option.map_some]
  rw [replaced, abstracted, joined]
  congr 2
  funext j
  simp only [ConLeche.nestKeyMap, List.getElem?_append]

/-- The U4 clause of a constructor's telescope at one field. -/
def Unused (kinds : List ConLeche.NestFieldKind) (ct : ConLeche.Expr) (q : Nat) : Prop :=
  (kinds.getD q .ordinary != .ordinary && ConLeche.structUsedLater ct 0 q) = false

/-- Every NpU4 request denotes the U4 clause for the fields from its index on. -/
theorem npU4_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkU4 key = true) (look : Lookups events d traces B)
    {hi ks nds cur i : F} (sent : Unit events 278 [block, first, hi, ks, nds, cur, i]) :
    ∀ q, i.val ≤ q → Unused (readKinds B d traces ks)
      (ConLeche.closeTelescope (readA B d traces nds) hi.val (readE B d traces cur)) q := by
  induction rank : 2 ^ 28 - i.val using Nat.strong_induction_on generalizing i with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 278 ≠ 2) sent
    simp only [u4Members, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · intro q above
      have length := (length_at B store live 111).1
      rw [(show cell r.cur 108 = cell r.cur 115 from live.column (rhs := c 115) (by
          decide))] at above
      have past : (readKinds B d traces (cell r.cur 111))[q]? = none :=
        List.getElem?_eq_none (by rw [readKinds, List.length_map, length]; exact above)
      simp [Unused, List.getD_eq_getElem?_getD, past]
    · have small := live.natBound (col := 49) (by decide)
      have entry := look.get (live.request (bus := 8) (message := [c 61, c 49, c 52]) (by decide))
      have kind := bvar_zero_at B store live 52
      refine from_index small ?_ (ih _ (Select.next_index small).2 (live.request (bus := 278)
          (message := [c 27, c 43, c 46, c 61, c 68, c 34, k 1 +ₑ c 49]) (by decide)) rfl)
      simp only [total] at entry
      rw [kind] at entry
      have code : (readKinds B d traces (cell r.cur 61))[(cell r.cur 49).val]? = some .ordinary :=
          by
        simp only [readKinds, List.getElem?_map, entry, Option.map_some]
        rfl
      simp [Unused, List.getD_eq_getElem?_getD, code]
    · have small := live.natBound (col := 120) (by decide)
      have closed := look.close (live.request (bus := 172) (message := [c 139, k 0, c 117, c 105, c
          96]) (by decide))
      have strip := look.strip (live.request (bus := 199) (message := [c 96, k 1 +ₑ c 120, c 155, c
          146]) (by decide))
      have unused := bit_false (look.bocc (live.request (bus := 186) (message := [c 146, k 0, k 0])
          (by decide)))
      refine from_index small ?_ (ih _ (Select.next_index small).2 (live.request (bus := 278)
          (message := [c 86, c 114, c 117, c 132, c 139, c 105, k 1 +ₑ c 120]) (by decide)) rfl)
      simp only [total, (Select.next_index small).1] at closed strip unused
      rw [closed] at strip
      have here : ConLeche.structUsedLater (ConLeche.closeTelescope (readA B d traces (cell r.cur
          139))
          (cell r.cur 117).val (readE B d traces (cell r.cur 105))) 0 (cell r.cur 120).val = false
              := by
        simp only [ConLeche.structUsedLater, Nat.zero_add, strip]
        exact unused
      rw [Unused, here, Bool.and_false]
    · have small := live.natBound (col := 120) (by decide)
      have closed := look.close (live.request (bus := 172) (message := [c 139, k 0, c 117, c 105, c
          96]) (by decide))
      obtain ⟨shape, count⟩ := look.piAll (live.request (bus := 201) (message := [c 96, c 153, c
          146, c 156]) (by decide))
      have short := Select.index_past (live.natBound (col := 153) (by decide))
        (live.bound (s := ⟨c 26, c 120 +ₑ c 153 *ₑ k (-1), 167, 168⟩) (by decide) live.live)
      refine from_index small ?_ (ih _ (Select.next_index small).2 (live.request (bus := 278)
          (message := [c 86, c 114, c 117, c 132, c 139, c 105, k 1 +ₑ c 120]) (by decide)) rfl)
      simp only [total] at closed shape count
      rw [closed] at shape
      have here : ConLeche.structUsedLater (ConLeche.closeTelescope (readA B d traces (cell r.cur
          139))
          (cell r.cur 117).val (readE B d traces (cell r.cur 105))) 0 (cell r.cur 120).val = false
              := by
        have few : (ConLeche.closeTelescope (readA B d traces (cell r.cur 139)) (cell r.cur 117).val
            (readE B d traces (cell r.cur 105))).piBinders.1.length < (cell r.cur 120).val + 1 := by
          rw [shape]
          exact Nat.lt_succ_of_le (count ▸ short)
        have none' := strip_short few
        simp only [ConLeche.structUsedLater, Nat.zero_add, none']
      rw [Unused, here, Bool.and_false]

end VLean.K.Nested.Walk
