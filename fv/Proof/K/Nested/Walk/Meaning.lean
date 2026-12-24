import Proof.K.Nested.Walk.Sites

/-! The recursive meanings of the walk family, and the pure facts about its
frame stacks, keys and field kinds. -/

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

/-! ## Meanings -/

/-- A NpWalkField message (bus 270). -/
abbrev FieldMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (ctx :
    ConLeche.NestCtx)
    (P : ConLeche.NestCtorNf → Prop) (n act pK pH pB dep kb e code nf : F) : Prop :=
  Stack B d traces pK pH pB →
    WalkAt B.source B.stage B.params B.view P ctx n.val
      (.field (readAct B d traces act) (readProg B d traces pK pH pB) dep.val kb.val
        (readE B d traces e) (kindOf code.val) (readE B d traces nf))

/-- A NpWalkTele message (bus 271). -/
abbrev TeleMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (ctx :
    ConLeche.NestCtx)
    (P : ConLeche.NestCtorNf → Prop) (n act pK pH pB base nF j cur ks nds res : F) : Prop :=
  Stack B d traces pK pH pB →
    WalkAt B.source B.stage B.params B.view P ctx n.val
      (.tele (readAct B d traces act) (readProg B d traces pK pH pB) base.val nF.val j.val
        (readE B d traces cur) (readKinds B d traces ks) (readA B d traces nds) (readE B d traces
            res))

/-- A NpWalkCtors message (bus 272). The holes contain no `bvar 0`, which the
replacement family reads as an absent entry. -/
abbrev CtorsMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (ctx :
    ConLeche.NestCtx)
    (table : ConLeche.Name → ConLeche.ConstantVal × Nat) (P : ConLeche.NestCtorNf → Prop)
    (n act pK pH pB hi us ds names holes cs i : F) : Prop :=
  Stack B d traces pK pH pB → .bvar 0 ∉ readA B d traces holes →
    WalkAt B.source B.stage B.params B.view P ctx n.val
      (.ctors (readAct B d traces act) (readProg B d traces pK pH pB) hi.val (readL B traces us)
        (readA B d traces ds) (readNames B d traces names) (readA B d traces holes)
        ((readCtors table B d traces cs).drop i.val))

/-- A NpWalkFrame message (bus 273). -/
abbrev FrameMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (ctx :
    ConLeche.NestCtx)
    (P : ConLeche.NestCtorNf → Prop) (n act pK pH pB us ds gN gT : F) : Prop :=
  Stack B d traces pK pH pB →
    WalkAt B.source B.stage B.params B.view P ctx n.val
      (.frame (readAct B d traces act) (readProg B d traces pK pH pB) (readL B traces us)
        (readA B d traces ds) (readGroup B d traces gN gT))

/-- The four meanings at every smaller height, for one certificate key. -/
structure Below (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (ctx : ConLeche.NestCtx)
    (table : ConLeche.Name → ConLeche.ConstantVal × Nat) (P : ConLeche.NestCtorNf → Prop)
    (height : F) : Prop where
  field : ∀ {h n act pK pH pB dep kb e code nf : F}, h.val < height.val →
    Unit events 270 [block, first, h, n, act, pK, pH, pB, dep, kb, e, code, nf] →
    FieldMeaning B d traces ctx P n act pK pH pB dep kb e code nf
  tele : ∀ {h n act pK pH pB base nF j cur ks nds res : F}, h.val < height.val →
    Unit events 271 [block, first, h, n, act, pK, pH, pB, base, nF, j, cur, ks, nds, res] →
    TeleMeaning B d traces ctx P n act pK pH pB base nF j cur ks nds res
  ctors : ∀ {h n act pK pH pB hi us ds names holes cs i : F}, h.val < height.val →
    Unit events 272 [block, first, h, n, act, pK, pH, pB, hi, us, ds, names, holes, cs, i] →
    CtorsMeaning B d traces ctx table P n act pK pH pB hi us ds names holes cs i
  frame : ∀ {h n act pK pH pB us ds gN gT : F}, h.val < height.val →
    Unit events 273 [block, first, h, n, act, pK, pH, pB, us, ds, gN, gT] →
    FrameMeaning B d traces ctx P n act pK pH pB us ds gN gT

/-- The inventories of the helper walks which the recursive rules request. -/
structure WalkChecks (key : OracleCircuit) : Prop where
  notIn : checkNotIn key = true
  progScoped : checkProgScoped key = true
  grpCheck : checkGrpCheck key = true
  grpNews : checkGrpNews key = true
  u4 : checkU4 key = true
  instLit : checkInstLit key = true
  instBind : checkInstBind key = true
  keyAt : checkKeyAt key = true
  groupCtors : checkGroupCtors key = true
  mates : checkMates key = true
  crest : checkCrest key = true
  fvbAll : checkFvbAll key = true
  filterNe : checkFilterNe key = true

/-! ## Keys -/

theorem keyOf_app (n : ConLeche.Name) (us : List ConLeche.Level) (ds : List ConLeche.Expr) :
    keyOf (ConLeche.Expr.mkAppN (.const n us) ds) = ⟨n, us, ds⟩ := by
  simp [keyOf, ConLeche.Expr.getAppFn_mkAppN, ConLeche.Expr.getAppArgs_mkAppN,
      ConLeche.Expr.getAppFn,
    ConLeche.Expr.getAppArgs]

/-- A key names its term. -/
theorem term_of_key {e : ConLeche.Expr} {n : ConLeche.Name} {us : List ConLeche.Level}
    {ds : List ConLeche.Expr} (real : n ≠ .anonymous) (h : keyOf e = ⟨n, us, ds⟩) :
    e = ConLeche.Expr.mkAppN (.const n us) ds := by
  unfold keyOf at h
  split at h
  next head =>
    simp only [ConLeche.NestKey.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [← head]
    exact (ConLeche.Expr.mkAppN_getApp e).symm
  next => exact absurd (congrArg ConLeche.NestKey.cname h).symm real

theorem key_args {e a : ConLeche.Expr} (h : a ∈ (keyOf e).ds) : a ∈ e.getAppArgs := by
  unfold keyOf at h
  split at h
  · exact h
  · cases h

/-! ## Stacks -/

theorem mem_holesOf : ∀ {ks hs bs : List ConLeche.Expr} {q : ConLeche.NestHole}, q ∈ holesOf ks hs
    bs →
    ∃ kt ∈ ks, ∃ hole base, q = holeOf kt hole base
  | [], _, _, _, h => by simp [holesOf] at h
  | _ :: _, [], _, _, h => by simp [holesOf] at h
  | _ :: _, _ :: _, [], _, h => by simp [holesOf] at h
  | kt :: ks, hole :: hs, base :: bs, q, h => by
    rcases List.mem_cons.mp h with rfl | later
    · exact ⟨kt, List.mem_cons_self, hole, base, rfl⟩
    · obtain ⟨kt', mem, rest⟩ := mem_holesOf later
      exact ⟨kt', List.mem_cons_of_mem _ mem, rest⟩

theorem holesOf_hit : ∀ {ks hs bs : List ConLeche.Expr} {i : Nat} {hole : ConLeche.Expr},
    hs.length = ks.length → bs.length = ks.length → hs[i]? = some hole →
    ∃ kt base, (holesOf ks hs bs)[i]? = some (holeOf kt hole base)
  | [], hs, _, _, _, lh, _, hit => by
    rw [List.length_eq_zero_iff.mp lh] at hit
    cases hit
  | kt :: ks, h :: hs, b :: bs, 0, hole, _, _, hit => by
    cases hit
    exact ⟨kt, b, rfl⟩
  | kt :: ks, h :: hs, b :: bs, i + 1, hole, lh, lb, hit =>
    holesOf_hit (ks := ks) (hs := hs) (bs := bs) (i := i) (Nat.succ.inj lh) (Nat.succ.inj lb) hit

theorem holesOf_append : ∀ {ks hs bs ks' hs' bs' : List ConLeche.Expr}, hs.length = ks.length →
    bs.length = ks.length → holesOf (ks ++ ks') (hs ++ hs') (bs ++ bs') = holesOf ks hs bs ++
        holesOf ks' hs' bs'
  | [], hs, bs, _, _, _, lh, lb => by
    rw [List.length_eq_zero_iff.mp lh, List.length_eq_zero_iff.mp lb]
    simp [holesOf]
  | _ :: ks, _ :: hs, _ :: bs, _, _, _, lh, lb =>
    congrArg (_ :: ·) (holesOf_append (ks := ks) (hs := hs) (bs := bs) (Nat.succ.inj lh)
        (Nat.succ.inj lb))

/-- The entries which a frame pushes are con-leche's new holes. -/
theorem holesOf_news (us : List ConLeche.Level) (ds : List ConLeche.Expr) (hi : Nat) :
    ∀ (names : List ConLeche.Name) (types : List ConLeche.Expr) (start : Nat),
      names.length = types.length →
      holesOf (names.map fun n => ConLeche.Expr.mkAppN (.const n us) ds)
          (types.mapIdx fun i ty => .fvar (start + i) ty) (names.map fun _ => .bvar hi) =
        ConLeche.grpNews us ds hi (names.zip types)
  | [], _, _, _ => by simp [holesOf, ConLeche.grpNews]
  | n :: names, ty :: types, start, h => by
    have rest := holesOf_news us ds hi names types (start + 1) (Nat.succ.inj h)
    simp only [List.map_cons, List.mapIdx_cons, holesOf, List.zip_cons_cons,
        ConLeche.grpNews] at rest ⊢
    simp only [Nat.add_comm _ 1, ← Nat.add_assoc] at rest ⊢
    rw [rest, holeOf, keyOf_app]
    rfl

theorem grpHoles_zip (hi : Nat) (names : List ConLeche.Name) (types : List ConLeche.Expr)
    (h : names.length = types.length) :
    ConLeche.grpHoles hi (names.zip types) = types.mapIdx fun i ty => .fvar (hi + i) ty := by
  apply List.ext_getElem?
  intro i
  simp only [ConLeche.grpHoles, List.getElem?_mapIdx, List.zip,
    List.getElem?_zipWith]
  by_cases inside : i < types.length
  · rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem (h ▸ inside)]
    rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt inside),
      List.getElem?_eq_none (h ▸ Nat.le_of_not_lt inside)]
    rfl

theorem grpKeys_zip (us : List ConLeche.Level) (ds : List ConLeche.Expr) (names : List
    ConLeche.Name)
    (types : List ConLeche.Expr) (h : names.length = types.length) :
    ConLeche.grpKeys us ds (names.zip types) = names.map fun n => ⟨n, us, ds⟩ := by
  conv_rhs => rw [← List.map_fst_zip (l₁ := names) (l₂ := types) h.le]
  rw [List.map_map]
  rfl

theorem nil_stack {nil : F} (empty : readA B d traces nil = []) :
    Stack B d traces nil nil nil ∧ readProg B d traces nil nil nil = [] :=
  ⟨⟨rfl, rfl, by rw [empty]; simp⟩, by rw [readProg, empty]; rfl⟩

/-- `ProgScoped`, from the scope of the key arguments. -/
theorem scoped_of_keys {pK pH pB : F}
    (args : ∀ x ∈ readA B d traces pK, ∀ a ∈ x.getAppArgs,
      ConLeche.Expr.WScoped (ctx.hiAt (readProg B d traces pK pH pB).length) a) :
    ConLeche.ProgScoped ctx (readProg B d traces pK pH pB) := by
  intro i q hit x mem
  rw [readProg, List.reverse_reverse] at hit
  obtain ⟨kt, among, _, _, rfl⟩ := mem_holesOf (List.mem_of_getElem? hit)
  exact args kt among x (key_args mem)

/-- A derived frame has a nonempty group. -/
theorem frame_ne {source : Core.Environment} {stage : Core.Families.Context} {ps : List
    ConLeche.Name}
    {view : ConLeche.Env} {n : Nat} {act : List ConLeche.NestKey} {prog : List ConLeche.NestHole}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr} {grp : List (ConLeche.Name ×
        ConLeche.Expr)}
    (h : WalkAt source stage ps view P ctx n (.frame act prog us ds grp)) : grp ≠ [] := by
  cases h
  assumption

/-! ## Field kinds -/

/-- The code `a + 8 t` of a hole. -/
theorem kind_code {a t : F} (small : a.val < 8) (index : t.val < 2 ^ 25) :
    (a + t * 8).val = a.val + 8 * t.val := by
  have scaled : (t * 8 : F).val = 8 * t.val := by
    rw [Fin.val_mul, show ((8 : F)).val = 8 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [Fin.val_add, scaled, Nat.mod_eq_of_lt (by omega)]

theorem kind_recursive (t : Nat) : kindOf (1 + 8 * t) = .recursive t := by
  have low : (1 + 8 * t) % 8 = 1 := by omega
  have high : (1 + 8 * t) / 8 = t := by omega
  simp only [kindOf, low, high]

theorem kind_reflexive (t : Nat) : kindOf (2 + 8 * t) = .reflexive t := by
  have low : (2 + 8 * t) % 8 = 2 := by omega
  have high : (2 + 8 * t) / 8 = t := by omega
  simp only [kindOf, low, high]

end VLean.K.Nested.Walk
