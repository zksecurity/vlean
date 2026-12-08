import Proof.Families.NestedRejectionWNatBlocks
import Proof.Families.NestedRejectionHidden
import Proof.Families.NestedPublicFEnvCongr
import Proof.Families.NestedRejectionWalk

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRejection
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission
open VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicFEnvCongr (targetCtorsOf_congr pubMajors_congr classNPcOf_congr)

attribute [local cbv_eval] ConLeche.Expr.bvarB_eq ConLeche.Expr.fvarB_eq ConLeche.Expr.hasLP_bvar
  ConLeche.Expr.hasLP_fvar ConLeche.Expr.hasLP_sort ConLeche.Expr.hasLP_const ConLeche.Expr.hasLP_lit
  ConLeche.Expr.hasLP_app ConLeche.Expr.hasLP_lam ConLeche.Expr.hasLP_forallE ConLeche.Expr.hasLP_letE
  ConLeche.Expr.hasLP_proj

theorem familyStep_after {roles : Roles} {ann : Nat → Option Nat} {before after : Context}
    {b : Block} (h : FamilyStep roles ann before b after) : after = published roles before b := by
  cases h <;> rfl

/-- The facts of the preceding context the control reads: `N`'s slot is no inductive, and `W.mk`
has one field. -/
theorem wnat_context {before : Context} (h : Admits wnatPrior before) :
    before.2.isInd 7 = false ∧ ∀ nf q, before.2.ctorData 5 2 nf q → nf = 1 := by
  cases h with
  | point h₁ _ step₁ =>
    cases step₁ with
    | admit =>
      cases h₁ with
      | family h₂ _ _ _ step₂ =>
        cases h₂ with
        | family h₃ _ _ _ step₃ =>
          cases h₃
          obtain rfl := familyStep_after step₂
          obtain rfl := familyStep_after step₃
          refine ⟨rfl, ?_⟩
          intro nf q hq
          rcases hq with (hq | ⟨m, hm, d, hd, hi, _, rfl⟩) | ⟨m, hm, d, hd, hi, _, rfl⟩
          · exact hq.elim
          · obtain rfl := List.mem_singleton.mp hm
            simp only [Example.Natural.memberAt, List.mem_cons, List.mem_nil_iff, or_false] at hd
            rcases hd with rfl | rfl <;> cases hi
          · obtain rfl := List.mem_singleton.mp hm
            obtain rfl := List.mem_singleton.mp hd
            rfl

/-! ## The source view lists `W` and `W.mk` as stored -/

abbrev wGroup : SourceGroup := SourceGroup.ofBlock wBlock
def wSrc : SourceMember := ⟨wMember.former, 0, [wmkCtor.toConstant]⟩
def recW : ConLeche.ConstantInfo := (SourceEntry.former wGroup wSrc).record
def recWmk : ConLeche.ConstantInfo := (SourceEntry.ctor wGroup wSrc wmkCtor.toConstant 0 1).record

theorem find_index {l : List SourceEntry} (nd : (l.map SourceEntry.index).Nodup) {e : SourceEntry}
    (he : e ∈ l) : l.find? (fun x => x.record.name == indexNames.constant e.index) = some e := by
  induction l with
  | nil => cases he
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.find?_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · simp [record_name]
    · have hne : a.index ≠ e.index := fun h => nd.1 (h ▸ List.mem_map_of_mem he')
      have : (a.record.name == indexNames.constant e.index) = false := by
        rw [record_name]
        exact beq_false_of_ne fun h => hne (ConLeche.Name.num.inj h).2
      rw [this]
      exact ih nd.2 he'

theorem entry_find {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    {e : SourceEntry} (he : e ∈ src.entries) :
    src.environment.find? (indexNames.constant e.index) = some e.record := by
  unfold ConLeche.Env.find? Sources.environment
  rw [List.find?_map]
  have := find_index src.distinct he
  simp only [Function.comp_def] at this ⊢
  rw [this]; rfl

theorem find_ind_entry {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    {i : Nat} {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (h : src.environment.find? (indexNames.constant i) = some (.indInfo cv caps)) :
    ∃ g m, SourceEntry.former g m ∈ src.entries ∧ g ∈ groups ∧ m ∈ g.members ∧ m.former.index = i := by
  have hmem := List.mem_of_find?_eq_some h
  have hname := List.find?_some h
  obtain ⟨e, he, hrec⟩ := List.mem_map.mp hmem
  obtain ⟨g, m, rfl⟩ := former_of_ind hrec
  have hn : (SourceEntry.former g m).record.name = indexNames.constant i := by
    rw [hrec]; exact beq_iff_eq.mp hname
  rw [record_name] at hn
  obtain ⟨_, _, hg, hm, _⟩ := src.valid _ he
  exact ⟨g, m, he, hg, hm, (ConLeche.Name.num.inj hn).2⟩

theorem w_found {before : Context} (src : Sources before (sourceGroups wnatPrior))
    {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (h : src.environment.find? (indexNames.constant 4) = some (.indInfo cv caps)) :
    SourceEntry.former wGroup wSrc ∈ src.entries := by
  obtain ⟨g, m, he, hg, hm, hi⟩ := find_ind_entry src h
  have hg' : g = wGroup ∨ g = SourceGroup.ofBlock natBlock := by
    simpa [sourceGroups] using hg
  rcases hg' with rfl | rfl
  · have hm' : m ∈ [wSrc] := hm
    rw [List.mem_singleton] at hm'
    subst hm'; exact he
  · have hm' : m ∈ [_] := hm
    rw [List.mem_singleton] at hm'
    subst hm'; cases hi

theorem wmk_found {before : Context} (src : Sources before (sourceGroups wnatPrior))
    (ctxFacts : ∀ nf q, before.2.ctorData 5 2 nf q → nf = 1)
    (hw : SourceEntry.former wGroup wSrc ∈ src.entries) :
    src.environment.find? (indexNames.constant 5) = some recWmk := by
  obtain ⟨nf, hc⟩ := src.complete _ hw wGroup wSrc rfl 0 wmkCtor.toConstant rfl
  obtain ⟨_, _, _, _, _, _, q, hq⟩ := src.valid _ hc
  obtain rfl := ctxFacts nf q hq
  exact entry_find src hc

theorem w_find {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (hw : SourceEntry.former wGroup wSrc ∈ src.entries) :
    src.environment.find? (indexNames.constant 4) = some recW :=
  entry_find src hw


/-! ## A view with the two lookups in front -/

def envW (E : ConLeche.Env) : ConLeche.Env := ⟨recW :: recWmk :: E.consts, E.tables⟩

theorem envW_find {E : ConLeche.Env} (h4 : E.find? (indexNames.constant 4) = some recW)
    (h5 : E.find? (indexNames.constant 5) = some recWmk) : E.find? = (envW E).find? := by
  funext n
  show E.find? n = (recW :: recWmk :: E.consts).find? (·.name == n)
  rw [List.find?_cons, List.find?_cons]
  by_cases e4 : indexNames.constant 4 = n
  · subst e4; rw [h4]; rfl
  · by_cases e5 : indexNames.constant 5 = n
    · subst e5; rw [h5]; rfl
    · have b4 : (recW.name == n) = false := beq_false_of_ne e4
      have b5 : (recWmk.name == n) = false := beq_false_of_ne e5
      rw [b4, b5]; rfl

theorem fenv_find {E : ConLeche.Env} (h4 : E.find? (indexNames.constant 4) = some recW)
    (h5 : E.find? (indexNames.constant 5) = some recWmk) :
    (ConLeche.mkFEnv E).find? = (NestedPublicFEnvCongr.listView (envW E)).find? := by
  rw [NestedPublicFEnvCongr.listView_find?, ← envW_find h4 h5]
  exact funext (ConLeche.mkFEnv_find? E)



/-! ## The seed frames record the copied `W.mk` rows -/

def ctxW (s : ConLeche.Level) (F : ConLeche.Name → Option ConLeche.ConstantInfo) : ConLeche.NestCtx :=
  ⟨[indexNames.constant 8], [], 0, [0], [], s, F, [encodeConstant [] ⟨8, tName, typeE⟩]⟩

theorem relaxed_ctx {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (w : RelaxedWitness) (hp : w.params = []) :
    relaxedCtx src tBlock w = ctxW w.sort src.environment.find? := by
  unfold relaxedCtx; rw [hp]; rfl

def wmkCv : ConLeche.ConstantVal := (SourceEntry.ctor wGroup wSrc wmkCtor.toConstant 0 1).value
def wCv : ConLeche.ConstantVal := (SourceEntry.former wGroup wSrc).value
def frameHoleE : ConLeche.Expr := .fvar 1 typeC

set_option maxRecDepth 100000 in
theorem mates_eq (E : ConLeche.Env) (s : ConLeche.Level) :
    ConLeche.nestFrameMates (ctxW s (envW E).find?) (indexNames.constant 4) = [] := by cbv

set_option maxRecDepth 100000 in
theorem groupCtors_eq (E : ConLeche.Env) (s : ConLeche.Level) :
    ConLeche.groupCtors (ctxW s (envW E).find?) 2 [indexNames.constant 4] = some [(wmkCv, 1)] := by cbv

set_option maxRecDepth 100000 in
theorem find4_eq (E : ConLeche.Env) : (envW E).find? (indexNames.constant 4) = some recW := by cbv

set_option maxRecDepth 100000 in
theorem frameHole_inst (a : ConLeche.Expr) : frameHoleE.instantiate1 a = frameHoleE := by cbv

/-- The seed frame of a class `W T X` records the row of `W.mk` with the field `X → W T X`. -/
theorem seed_row (E : ConLeche.Env) (s : ConLeche.Level) {source : Environment} {stage : Context}
    {ps : List ConLeche.Name} {view : ConLeche.Env} {P : ConLeche.NestCtorNf → Prop} (X : ConLeche.Expr)
    {n : Nat} {grp : List (ConLeche.Name × ConLeche.Expr)}
    (h : WalkAt source stage ps view P (ctxW s (envW E).find?) n (.frame [] [] [] [hole, X] grp))
    (head : (grp.headD default).1 = indexNames.constant 4)
    (inst : ConLeche.instPisWith [hole, X] (wCv.type.instantiateLevelParams wCv.levelParams []) = some typeC)
    (crest : ConLeche.nestCrest [indexNames.constant 4] [] [hole, X] [frameHoleE]
      (wmkCv.type.instantiateLevelParams wmkCv.levelParams []) = some (.forallE (.forallE X frameHoleE) frameHoleE)) :
    P (ConLeche.nestCtorNf (ctxW s (envW E).find?)
      ((ConLeche.grpNews [] [hole, X] 1 [(indexNames.constant 4, typeC)]).reverse ++ []) 2 [] [hole, X] wmkCv
      [.forallE X (frameHoleE.abstract1 (2 + 0))] frameHoleE) := by
  cases h with
  | frame _ _ _ _ hinst _ hgrp hctors _ _ hwalk =>
    rw [head, mates_eq] at hgrp
    obtain ⟨⟨c, ty⟩, rest, rfl⟩ : ∃ p rest, grp = p :: rest := by
      cases grp with
      | nil => cases hgrp
      | cons p rest => exact ⟨p, rest, rfl⟩
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hgrp
    obtain ⟨rfl, rfl⟩ := hgrp
    obtain ⟨_, cvC, capsC, _, hfind, _, _, _, hpis, _⟩ := hinst _ (List.mem_singleton_self _)
    have hfind' : (envW E).find? (indexNames.constant 4) = some (.indInfo cvC capsC) := hfind
    rw [find4_eq] at hfind'
    cases hfind'
    have hty : ty = typeC := by
      have := hpis.symm.trans inst
      exact Option.some.inj this
    subst hty
    have hctors' : ConLeche.groupCtors (ctxW s (envW E).find?) 2 [indexNames.constant 4] = some _ := hctors
    rw [groupCtors_eq] at hctors'
    cases hctors'
    obtain ⟨crest', m, ks, nds, cur, hcrest, htele, hrow⟩ := ctors_one hwalk
    have hcrest' : ConLeche.nestCrest [indexNames.constant 4] [] [hole, X] [frameHoleE]
        (wmkCv.type.instantiateLevelParams wmkCv.levelParams []) = some crest' := hcrest
    rw [crest] at hcrest'
    cases hcrest'
    obtain ⟨m', k, nd, hfield, rfl, rfl⟩ := tele_one htele
    have hocc : (ConLeche.Expr.forallE X frameHoleE).nestOcc (ctxW s (envW E).find?).names
        (ctxW s (envW E).find?).nP
        ((ctxW s (envW E).find?).hiAt
          ((ConLeche.grpNews [] [hole, X] 1 [(indexNames.constant 4, typeC)]).reverse ++ []).length) = true := by
      show (X.nestOcc _ _ _ || (ConLeche.Expr.fvar 1 typeC).nestOcc _ _ _) = true
      rw [Bool.or_eq_true]; exact Or.inr rfl
    obtain ⟨_, _, nb, hbody, rfl⟩ := field_pi hfield hocc
    rw [frameHole_inst] at hbody
    have hnb := field_frameHole hbody (Nat.le_refl 1) rfl
    subst hnb
    rw [frameHole_inst] at hrow
    exact hrow

/-! ## The class reading -/

def cC (i : Nat) : ConLeche.Expr := .const (indexNames.constant i) []

def rdOf (c : Nat) : ConLeche.ClassRead :=
  { slots := [.motive ⟨indexNames.constant 8, [], []⟩,
      .motive ⟨indexNames.constant 4, [], [cC 8, cC 0].take c⟩,
      .motive ⟨indexNames.constant 4, [], [cC 8, cC 7].take c⟩,
      .minor 0 (indexNames.constant 9) [(0, 1), (1, 2)],
      .minor 1 (indexNames.constant 5) [(0, 1)],
      .minor 2 (indexNames.constant 5) [(0, 2)]],
    recCls := [0, 1, 2] }

theorem nPc_form (f : ConLeche.Name → Nat) (c : Nat) (h4 : f (indexNames.constant 4) = c)
    (h8 : f (indexNames.constant 8) = 0) :
    f = fun I => if I = indexNames.constant 4 then c else if I = indexNames.constant 8 then 0 else f I := by
  funext I
  by_cases e4 : I = indexNames.constant 4
  · subst e4; simp [h4]
  · by_cases e8 : I = indexNames.constant 8
    · subst e8; simp [h8, e4]
    · simp [e4, e8]

set_option maxRecDepth 100000 in
theorem read_two (s : ConLeche.Level) (f : ConLeche.Name → Nat) (h4 : f (indexNames.constant 4) = 2)
    (h8 : f (indexNames.constant 8) = 0) :
    ConLeche.classRead (shape tBlock s).nP f (shape tBlock s).recs = some (rdOf 2) := by
  rw [nPc_form f 2 h4 h8]
  cbv

set_option maxRecDepth 100000 in
theorem read_zero (s : ConLeche.Level) (f : ConLeche.Name → Nat) (h4 : f (indexNames.constant 4) = 0)
    (h8 : f (indexNames.constant 8) = 0) :
    ConLeche.classRead (shape tBlock s).nP f (shape tBlock s).recs = some (rdOf 0) := by
  rw [nPc_form f 0 h4 h8]
  cbv

/-! ## The two copied rows -/

def wC (i : Nat) : ConLeche.Expr := .app (.app (cC 4) (cC 8)) (cC i)

/-- The row of `W.mk` recorded at the key `W T X`, `X` the constant at slot `i`. -/
def rowOf (i : Nat) : ConLeche.NestCtorNf :=
  ⟨indexNames.constant 5, [], [cC 8, cC i], .forallE (.forallE (cC i) (wC i)) (wC i)⟩

set_option maxRecDepth 100000 in
theorem seed_eq (s : ConLeche.Level) (F : ConLeche.Name → Option ConLeche.ConstantInfo) (i : Nat) (hi : i = 0 ∨ i = 7) :
    ConLeche.nestSeedOf (ctxW s F) [hole] (indexNames.constant 4) [] [cC 8, cC i] 2 =
      (⟨indexNames.constant 4, [], [hole, cC i]⟩, 2) := by rcases hi with rfl | rfl <;> cbv

set_option maxRecDepth 100000 in
theorem inst_eq (i : Nat) (hi : i = 0 ∨ i = 7) :
    ConLeche.instPisWith [hole, cC i] (wCv.type.instantiateLevelParams wCv.levelParams []) = some typeC := by
  rcases hi with rfl | rfl <;> cbv

set_option maxRecDepth 100000 in
theorem crest_eq (i : Nat) (hi : i = 0 ∨ i = 7) :
    ConLeche.nestCrest [indexNames.constant 4] [] [hole, cC i] [frameHoleE]
      (wmkCv.type.instantiateLevelParams wmkCv.levelParams []) =
        some (.forallE (.forallE (cC i) frameHoleE) frameHoleE) := by
  rcases hi with rfl | rfl <;> cbv

set_option maxRecDepth 100000 in
theorem row_eq (E : ConLeche.Env) (s : ConLeche.Level) (i : Nat) (hi : i = 0 ∨ i = 7) :
    ConLeche.nestCtorNf (ctxW s (envW E).find?)
      ((ConLeche.grpNews [] [hole, cC i] 1 [(indexNames.constant 4, typeC)]).reverse ++ []) 2 [] [hole, cC i]
      wmkCv [.forallE (cC i) (frameHoleE.abstract1 (2 + 0))] frameHoleE = rowOf i := by
  rcases hi with rfl | rfl <;> cbv

/-! ## No copied row is apart from a `W` class -/

section Apart
variable {source : Environment} {stage : Context} {ps : List ConLeche.Name} {view : ConLeche.Env}
  {d : Nat}

theorem apart_self {x : ConLeche.Expr} (h : ApartAt source stage ps view d x x) : False := by
  cases h with
  | direct pair _ => have := pair.different; rw [beq_self_eq_true] at this; cases this
  | spine pair => have := pair.different; rw [beq_self_eq_true] at this; cases this
  | heads pair => have := pair.different; rw [beq_self_eq_true] at this; cases this

theorem inert_seven (h7 : stage.2.isInd 7 = false) (h : ApartInert stage (cC 7)) : False := by
  cases h with
  | family _ _ _ _ _ _ slot => rw [h7] at slot; cases slot

theorem apart_seven_left (h7 : stage.2.isInd 7 = false) {y : ConLeche.Expr}
    (h : ApartAt source stage ps view d (cC 7) y) : False := by
  cases h with
  | direct pair _ => exact inert_seven h7 pair.left
  | spine pair => exact inert_seven h7 pair.left

theorem apart_seven_right (h7 : stage.2.isInd 7 = false) {x : ConLeche.Expr}
    (h : ApartAt source stage ps view d x (cC 7)) : False := by
  cases h with
  | direct pair _ => exact inert_seven h7 pair.right
  | spine pair => exact inert_seven h7 pair.right

theorem scope_closed (a b : Nat) :
    ((cC a).bvarB == 0 && (cC b).bvarB == 0 && decide ((cC a).fvarB ≤ ([] : List ConLeche.Expr).length) &&
      decide ((cC b).fvarB ≤ ([] : List ConLeche.Expr).length)) = true := by
  rw [ConLeche.Expr.bvarB_eq, ConLeche.Expr.bvarB_eq, ConLeche.Expr.fvarB_eq, ConLeche.Expr.fvarB_eq]
  rfl

abbrev absT (s : ConLeche.Level) : ConLeche.Expr → ConLeche.Expr :=
  ConLeche.targetAbs (shape tBlock s).memberNames ((shape tBlock s).lps.map .param)
    (ConLeche.targetHoles ((shape tBlock s).formers.map (·.type)) ([] : List ConLeche.Expr).length)

set_option maxRecDepth 100000 in
theorem abs_const (s : ConLeche.Level) (j : Nat) (hj : j = 0 ∨ j = 7) :
    absT s (ConLeche.targetCanonParams [] (cC j)) = cC j := by
  rcases hj with rfl | rfl <;> cbv

theorem param_not_apart (s : ConLeche.Level) (h7 : stage.2.isInd 7 = false) (a b : Nat)
    (ha : a = 0 ∨ a = 7) (hb : b = 0 ∨ b = 7)
    (h : ParamApartAt source stage ps view (absT s) [] d (cC a) (cC b)) : False := by
  cases h with
  | open_ scope => rw [scope_closed] at scope; cases scope
  | rigid _ _ _ _ apart =>
    rw [abs_const s a ha, abs_const s b hb] at apart
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact apart_self apart
      · exact apart_seven_right h7 apart
    · exact apart_seven_left h7 apart

theorem self_not_apart (s : ConLeche.Level) (h : ParamApartAt source stage ps view (absT s) [] d (cC 8) (cC 8)) : False := by
  cases h with
  | open_ scope => rw [scope_closed] at scope; cases scope
  | rigid _ _ _ _ apart => exact apart_self apart

/-- The key of a copied `W.mk` row is not apart from a `W` class of the block. -/
theorem no_apart (s : ConLeche.Level) (h7 : stage.2.isInd 7 = false) {M : ConLeche.TargetMajor}
    (hlv : M.lvls = []) (hpf : M.pfvs = []) (a b : Nat) (hds : M.ds = [cC 8, cC a])
    (ha : a = 0 ∨ a = 7) (hb : b = 0 ∨ b = 7) :
    ¬ KeyApartAt source stage ps view (shape tBlock s) ((shape tBlock s).formers.map (·.type)) M []
      [cC 8, cC b] := by
  rintro (h | ⟨_, h⟩)
  · rw [hlv] at h; cases h
  · rw [hds, hpf] at h
    cases h with
    | here hp => exact self_not_apart s hp
    | skip _ rest =>
      cases rest with
      | here hp => exact param_not_apart s h7 a b ha hb hp
      | skip _ rest' => cases rest'

end Apart

/-! ## The generated `W.mk` constructor of a class -/

set_option maxRecDepth 100000 in
theorem majors_eq (E : ConLeche.Env) (s : ConLeche.Level) :
    (pubMajors (NestedPublicFEnvCongr.listView (envW E)) (shape tBlock s) [] (rdOf 2)).map
      (fun Ms => (Ms.length, (Ms.getD 1 default).ctors)) = some (3, [(wmkCv, 1)]) := by
  cbv

set_option maxRecDepth 100000 in
theorem minorSlot_eq :
    ConLeche.classMinorSlot (m := ConLeche.CheckM) (rdOf 2) 1 (indexNames.constant 5) = .ok (4, [(0, 1)]) := by
  cbv

set_option maxRecDepth 100000 in
theorem open_eq (i : Nat) (hi : i = 0 ∨ i = 7) :
    ConLeche.openPisAtFvars 1 (rowOf i).ty 1 = some ([.fvar 1 (.forallE (cC i) (wC i))], wC i) := by
  rcases hi with rfl | rfl <;> cbv

set_option maxRecDepth 100000 in
theorem fields_eq (s : ConLeche.Level) (i : Nat) (hi : i = 0 ∨ i = 7) :
    ConLeche.classFieldsOf (m := ConLeche.CheckM) (shape tBlock s) (indexNames.constant 5) [(0, 1)] 0
      [.fvar 1 (.forallE (cC i) (wC i))] = .ok [.recursive 1 1] := by
  rcases hi with rfl | rfl <;> cbv

set_option maxRecDepth 100000 in
theorem erase_eq (i : Nat) (hi : i = 0 ∨ i = 7) : (rowOf i).ty.eraseFVarTys = (rowOf i).ty := by
  rcases hi with rfl | rfl <;> cbv

theorem tele_dom {n : Nat} {T d B R : ConLeche.Expr}
    (h : teleRelB [some (n, 1)] T (.forallE (.forallE d B) R) = true) :
    ∃ Y Z, T = .forallE (.forallE d Y) Z := by
  cases T with
  | forallE A Z =>
    cases A with
    | forallE D Y =>
      simp only [teleRelB, fieldRelB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, _⟩, _⟩ := h
      exact ⟨Y, Z, rfl⟩
    | _ => simp [teleRelB, fieldRelB] at h
  | _ => simp [teleRelB] at h

theorem gen_ctors {fe : ConLeche.FEnv} {p : ConLeche.BlockShape} {params : List ConLeche.Expr}
    {rd : ConLeche.ClassRead} {data : List (List ConLeche.Expr)} {g : ConLeche.ClassGen}
    (h : pubGenWithData fe p params rd data = some g) :
    ∃ Ms, pubMajors fe p params rd = some Ms ∧ pubCtorsWith p rd Ms data = some g.ctors := by
  cases hM : pubMajors fe p params rd with
  | none => simp [pubGenWithData, hM] at h
  | some Ms =>
    cases hC : pubCtorsWith p rd Ms data with
    | none => simp [pubGenWithData, hM, hC] at h
    | some cs =>
      refine ⟨Ms, rfl, ?_⟩
      simp [pubGenWithData, hM, hC] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      rw [← Option.some.inj h]; exact hC

theorem pubCtorWith_spec {p : ConLeche.BlockShape} {rd : ConLeche.ClassRead} {M : ConLeche.TargetMajor}
    {c : Nat} {ctor : ConLeche.ConstantVal × Nat} {tyN : ConLeche.Expr} {x : ConLeche.ClassCtor}
    (h : pubCtorWith p rd M c ctor tyN = some x) : x.cv = ctor.1 ∧ x.nF = ctor.2 ∧ x.tyN = tyN := by
  simp only [pubCtorWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem class_one_ctor {p : ConLeche.BlockShape} {rd : ConLeche.ClassRead} {Ms : List ConLeche.TargetMajor}
    {data : List (List ConLeche.Expr)} {cs : List (List ConLeche.ClassCtor)}
    (hlen : Ms.length = 3) (hct : (Ms.getD 1 default).ctors = [(wmkCv, 1)])
    (h : pubCtorsWith p rd Ms data = some cs) :
    ∃ x, x ∈ cs.getD 1 [] ∧ x.cv = wmkCv ∧ x.nF = 1 := by
  unfold pubCtorsWith at h
  rw [hlen] at h
  rw [show List.range 3 = [0, 1, 2] from rfl] at h
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, ⟨b1, h1, _, ⟨_, _, _, _, hb2⟩, hb1⟩, hcs⟩ := h
  cases hcs; cases hb1
  show ∃ x, x ∈ b1 ∧ x.cv = wmkCv ∧ x.nF = 1
  rw [hct] at h1
  split at h1
  · rename_i hl
    obtain ⟨d, hd⟩ : ∃ d, data.getD 1 [] = [d] := by
      revert hl
      cases data.getD 1 [] with
      | nil => intro hl; cases hl
      | cons d ds =>
        cases ds with
        | nil => intro _; exact ⟨d, rfl⟩
        | cons _ _ => intro hl; cases hl
    rw [hd] at h1
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨x, hx, _, _, hb⟩ := h1
    cases hb
    obtain ⟨hcv, hnf, _⟩ := pubCtorWith_spec hx
    exact ⟨x, List.mem_cons_self .., hcv, hnf⟩
  · cases h1

/-! ## The `W` classes -/

set_option maxRecDepth 100000 in
theorem targetCtors_eq (E : ConLeche.Env) :
    ConLeche.targetCtorsOf (NestedPublicFEnvCongr.listView (envW E)) (indexNames.constant 4) =
      some (2, [(wmkCv, 1)]) := by
  cbv

set_option maxRecDepth 100000 in
theorem canon_eq (i : Nat) (hi : i = 0 ∨ i = 7) :
    ConLeche.classKeyCanon [] ⟨indexNames.constant 4, [], [cC 8, cC i]⟩ =
      ⟨indexNames.constant 4, [], [cC 8, cC i]⟩ := by
  rcases hi with rfl | rfl <;> cbv

theorem class_major {before after : Context} {roles : Roles} {ann : Nat → Option Nat}
    {src : Sources before (sourceGroups wnatPrior)} {w : RelaxedWitness}
    (step : RelaxedCertificate roles ann (sourceGroups wnatPrior) before tBlock src w after)
    (hp : w.params = [])
    (hfe : (ConLeche.mkFEnv src.environment).find? = (NestedPublicFEnvCongr.listView (envW src.environment)).find?)
    (hread : w.read = rdOf 2) (k i : Nat) (hk : (k = 1 ∧ i = 0) ∨ (k = 2 ∧ i = 7)) :
    ∃ M, w.classes[k]? = some M ∧ M.lvls = [] ∧ M.ds = [cC 8, cC i] ∧ M.ctors = [(wmkCv, 1)] ∧
      M.member = none ∧ M.pfvs = [] ∧ M.ind = indexNames.constant 4 ∧ M.nPc = 2 := by
  have hi : i = 0 ∨ i = 7 := by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hkey : w.read.classes[k]? = some ⟨indexNames.constant 4, [], [cC 8, cC i]⟩ := by
    rw [hread]; rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hlen : w.classes.length = 3 := by rw [← step.classCount, hread]; rfl
  have hkl : k < w.classes.length := by rw [hlen]; rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨M, hM⟩ : ∃ M, w.classes[k]? = some M := ⟨_, List.getElem?_eq_getElem hkl⟩
  have hlit := (step.classes k _ M hkey hM).1
  rw [hp, canon_eq i hi] at hlit
  cases hlit with
  | member _ _ _ _ _ member => cases member
  | outside _ _ _ np ctors _ _ _ _ _ _ constructors =>
    rw [targetCtorsOf_congr hfe, targetCtors_eq] at constructors
    cases constructors
    exact ⟨_, hM, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The control -/

theorem nPc_eq {E : ConLeche.Env} (s : ConLeche.Level) :
    ConLeche.classNPcOf (shape tBlock s) (ConLeche.mkFEnv E) (indexNames.constant 4) =
      (match E.find? (indexNames.constant 4) with
        | some (.indInfo _ caps) => caps.nparams
        | _ => 0) := by
  unfold ConLeche.classNPcOf
  rw [ConLeche.mkFEnv_find?]
  rfl

theorem nPc_member {E : ConLeche.Env} (s : ConLeche.Level) :
    ConLeche.classNPcOf (shape tBlock s) (ConLeche.mkFEnv E) (indexNames.constant 8) = 0 := rfl

/-- The certificate needs the source view to list `W` as the inductive it is. -/
theorem w_listed {before after : Context} {roles : Roles} {ann : Nat → Option Nat}
    {src : Sources before (sourceGroups wnatPrior)} {w : RelaxedWitness}
    (step : RelaxedCertificate roles ann (sourceGroups wnatPrior) before tBlock src w after)
    (hp : w.params = []) :
    ∃ cv caps, src.environment.find? (indexNames.constant 4) = some (.indInfo cv caps) := by
  refine Classical.byContradiction fun hW => ?_
  have hc4 : ConLeche.classNPcOf (shape tBlock w.sort) (ConLeche.mkFEnv src.environment)
      (indexNames.constant 4) = 0 := by
    rw [nPc_eq]
    cases hf : src.environment.find? (indexNames.constant 4) with
    | none => rfl
    | some ci =>
      cases ci with
      | indInfo cv caps => exact (hW ⟨cv, caps, hf⟩).elim
      | _ => rfl
  have hread : w.read = rdOf 0 := by
    have := step.classRead
    rw [read_zero w.sort _ hc4 (nPc_member w.sort)] at this
    exact (Option.some.inj this).symm
  have hkey : w.read.classes[1]? = some ⟨indexNames.constant 4, [], []⟩ := by rw [hread]; rfl
  have hlen : w.classes.length = 3 := by rw [← step.classCount, hread]; rfl
  obtain ⟨M, hM⟩ : ∃ M, w.classes[1]? = some M :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen]; decide)⟩
  have hlit := (step.classes 1 _ M hkey hM).1
  rw [hp] at hlit
  have hcanon : ConLeche.classKeyCanon [] ⟨indexNames.constant 4, [], []⟩ = ⟨indexNames.constant 4, [], []⟩ := rfl
  rw [hcanon] at hlit
  cases hlit with
  | member _ _ _ _ _ member => cases member
  | outside _ _ _ _ _ cv caps _ _ _ _ _ _ _ _ stored =>
    rw [ConLeche.mkFEnv_find?] at stored
    exact hW ⟨cv, caps, stored⟩

/-- **The class-agreement control**: after `Nat`, `W` and `def N := Nat`, the block
`inductive T | node : W T Nat → W T N → T` is not admitted. The copied constructor `W.mk` is recorded
at both keys `W T Nat` and `W T N`; neither key is apart from the class `W T Nat` (`N`'s slot is no
inductive), so both rows must agree with that class's one walked datum, whose field domain would be
both `Nat` and `N`. -/
theorem wNatRejected : ∀ Γ, ¬ Admits (.nested tBlock :: wnatPrior) Γ := by
  intro Γ h
  cases h with
  | @nested _ before _ _ src w previous _ _ step =>
  obtain ⟨h7, hctor⟩ := wnat_context previous
  have hp : w.params = [] := List.eq_nil_of_length_eq_zero step.parameters
  obtain ⟨cv, caps, hcv⟩ := w_listed step hp
  have hwe := w_found src hcv
  have h4 := w_find src hwe
  have h5 := wmk_found src hctor hwe
  have hF := envW_find h4 h5
  have hfe := fenv_find h4 h5
  have hread : w.read = rdOf 2 := by
    have hc4 : ConLeche.classNPcOf (shape tBlock w.sort) (ConLeche.mkFEnv src.environment)
        (indexNames.constant 4) = 2 := by rw [nPc_eq, h4]; rfl
    have := step.classRead
    rw [read_two w.sort _ hc4 (nPc_member w.sort)] at this
    exact (Option.some.inj this).symm
  have hholes : w.holes = [hole] := by
    have := step.root.holesRead
    rw [relaxed_ctx src w hp] at this
    have e : ConLeche.nestHoles (ctxW w.sort src.environment.find?) = some [hole] := rfl
    rw [e] at this
    exact (Option.some.inj this).symm
  -- the two rows recorded by the seed frames
  have row : ∀ k i, (k = 1 ∧ i = 0) ∨ (k = 2 ∧ i = 7) → RelaxedRows (Reserved.roles (canonical wnatPrior)) src tBlock w (rowOf i) := by
    intro k i hk
    have hi : i = 0 ∨ i = 7 := by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    obtain ⟨M, hM, hlv, hds, _, hmem, _, hind, hnpc⟩ := class_major step hp hfe hread k i hk
    have hseed : ConLeche.nestSeedOf (relaxedCtx src tBlock w) w.holes M.ind M.lvls M.ds M.nPc ∈
        ConLeche.classSeeds (relaxedCtx src tBlock w) w.holes w.classes := by
      refine List.mem_filterMap.mpr ⟨M, List.mem_of_getElem? hM, ?_⟩
      rw [hmem]; rfl
    obtain ⟨_, _, _, grp, _, _, hwalk, hhead, _⟩ := step.seeds _ hseed
    rw [hind, hlv, hds, hnpc, hholes, relaxed_ctx src w hp, seed_eq _ _ i hi] at hwalk hhead
    rw [hF] at hwalk
    have := seed_row src.environment w.sort (cC i) hwalk hhead (inst_eq i hi) (crest_eq i hi)
    rwa [row_eq src.environment w.sort i hi] at this
  have rowNat := row 1 0 (.inl ⟨rfl, rfl⟩)
  have rowN := row 2 7 (.inr ⟨rfl, rfl⟩)
  -- the class `W T Nat` and its generated `W.mk`
  obtain ⟨M, hM, hlv, hds, hct, _, hpf, _, _⟩ := class_major step hp hfe hread 1 0 (.inl ⟨rfl, rfl⟩)
  obtain ⟨Ms, hMs, hcs⟩ := gen_ctors step.generated
  rw [pubMajors_congr hfe, hp, hread] at hMs
  have hmaj := majors_eq src.environment w.sort
  rw [hMs] at hmaj
  have hmaj' := Option.some.inj hmaj
  obtain ⟨x, hx, hxcv, hxnf⟩ := class_one_ctor (Prod.mk.inj hmaj').1 (Prod.mk.inj hmaj').2 hcs
  have hgetD : w.classes.getD 1 default = M := by simp [List.getD_eq_getElem?_getD, hM]
  have h7' : (ctorStage before tBlock (Reserved.roles (canonical wnatPrior))).2.isInd 7 = false := h7
  -- each row matches the class and agrees with its datum
  have agreeRow : ∀ i, (i = 0 ∨ i = 7) → RelaxedRows (Reserved.roles (canonical wnatPrior)) src tBlock w (rowOf i) →
      ∃ Y Z, x.tyN.eraseFVarTys = .forallE (.forallE (cC i) Y) Z := by
    intro i hi hrow
    obtain ⟨sel₁, sel₂⟩ := hrow
    have hmatch := sel₁ M (List.mem_of_getElem? hM) (by rw [hct]; rfl)
    have hmatch' : KeyMatch (ctorRowBundle (Reserved.roles (canonical wnatPrior)) src tBlock).view (shape tBlock w.sort)
        ((shape tBlock w.sort).formers.map (·.type)) M [] [cC 8, cC i] := by
      rcases hmatch with hm | ha
      · exact hm
      · exact (no_apart w.sort h7' hlv hpf 0 i hds (.inl rfl) hi ha).elim
    have hname : (rowOf i).ctor = x.cv.name := by rw [hxcv]; rfl
    obtain ⟨ref, _⟩ := sel₂ 1 x hx hname (by rw [hgetD]; exact hmatch')
    have hslot : ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read 1 x.cv.name = .ok (4, [(0, 1)]) := by
      rw [hread, hxcv]; exact minorSlot_eq
    obtain ⟨fvs, _, hopen, hfields⟩ := ref.kinds _ _ hslot
    rw [hxnf] at hopen
    have hopen' : ConLeche.openPisAtFvars 1 (rowOf i).ty 1 = some (fvs, _) := hopen
    rw [open_eq i hi] at hopen'
    cases hopen'
    rw [hxcv] at hfields
    have hk : x.kinds = [.recursive 1 1] := by
      have := hfields.symm.trans (fields_eq w.sort i hi)
      exact Except.ok.inj this
    have hspec : specsOf w.gen x = [some ((w.gen.cls.getD 1 default).nPc, 1)] := by
      simp [specsOf, hxnf, hk]
    have tele := ref.tele
    rw [hspec, erase_eq i hi] at tele
    exact tele_dom tele
  obtain ⟨Y, Z, e0⟩ := agreeRow 0 (.inl rfl) rowNat
  obtain ⟨Y', Z', e7⟩ := agreeRow 7 (.inr rfl) rowN
  rw [e0] at e7
  cases e7

end VLean.FamilySoundness.NestedRejection
