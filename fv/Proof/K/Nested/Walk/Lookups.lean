import Proof.K.Nested.Replace
import Proof.K.Nested.Walk.Premises

/-! The helper requests of the walk rules, interpreted from the checked
layouts of their providers, and the reading of the common store records. -/

set_option autoImplicit false
namespace VLean.K.Nested.Walk
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open FamilySoundness.NestedSourceView (lvInst termI instantiate_term foldr_lpb_le)
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Select (name readL)
open Apart (Identity)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {digest : ConLeche.Literal → List F} {m : Member} {r : Frame}

local notation "v" => cell r.cur

/-! ## Names -/

theorem name_ne_anonymous (d : Decoders) (slot : F) : name d slot ≠ .anonymous := by
  intro h
  cases h

theorem name_ne_quot (d : Decoders) (slot : F) : name d slot ≠ ConLeche.quotName := by
  intro h
  simp [name, indexNames, ConLeche.quotName] at h

/-- The occurrence family drops the entries which are no constants. It reads
the same names when there are none. -/
theorem occurNames_eq {xs : F} (named : .anonymous ∉ readNames B d traces xs) :
    Occur.readNames B.names (Arrays.withLevels d traces) traces xs = readNames B d traces xs := by
  simp only [readNames, Replace.readNames, Occur.readNames, Occur.readSlots] at named ⊢
  generalize Arrays.readArray (Arrays.withLevels d traces) traces xs = es at named ⊢
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at named
    have rest := ih named.2
    cases e with
    | const s us => exact congrArg (B.names.constant s :: ·) rest
    | _ => exact absurd rfl named.1

theorem member_iff {s xs : F} :
    name d s ∈ Occur.readNames B.names (Arrays.withLevels d traces) traces xs ↔
      name d s ∈ readNames B d traces xs := by
  refine ⟨Select.occurNames_sub _ _ _ _ _, fun mem => ?_⟩
  obtain ⟨e, inside, named⟩ := List.mem_map.mp mem
  cases e with
  | const slot us =>
    refine List.mem_map.mpr ⟨slot, List.mem_filterMap.mpr ⟨_, inside, rfl⟩, named⟩
  | _ => exact absurd named.symm (name_ne_anonymous d s)

/-! ## Injective translation -/

theorem term_injective (N : Names) (constant : Function.Injective N.constant)
    (param : Function.Injective N.levelParam) : Function.Injective (term N id) := by
  intro x
  induction x with
  | sort u =>
    intro y h
    cases y <;> simp only [term, reduceCtorEq, ConLeche.Expr.sort.injEq] at h
    exact congrArg _ (Occur.level_injective N param h)
  | const i us =>
    intro y h
    cases y <;> simp only [term, reduceCtorEq, ConLeche.Expr.const.injEq] at h
    rw [constant h.1, Occur.levels_injective N param h.2]
  | natLit n => intro y h; cases y <;> simp_all [term]
  | strLit s => intro y h; cases y <;> simp_all [term]
  | bvar i => intro y h; cases y <;> simp_all [term]
  | proj i j e ih =>
    intro y h
    cases y <;> simp only [term, reduceCtorEq, ConLeche.Expr.proj.injEq] at h
    rw [constant h.1, h.2.1, ih h.2.2]
  | fvar i t ih =>
    intro y h
    cases y <;> simp only [term, reduceCtorEq, ConLeche.Expr.fvar.injEq] at h
    obtain ⟨rfl, same⟩ := h
    exact congrArg _ (ih same)
  | app a b ia ib | lam a b ia ib | pi a b ia ib =>
    intro y h
    cases y <;> simp only [term, reduceCtorEq, ConLeche.Expr.app.injEq, ConLeche.Expr.lam.injEq,
      ConLeche.Expr.forallE.injEq] at h
    rw [ia h.1, ib h.2]
  | letE a b e ia ib ie =>
    intro y h
    cases y <;> simp only [term, reduceCtorEq, ConLeche.Expr.letE.injEq] at h
    rw [ia h.1, ib h.2.1, ie h.2.2]

/-! ## Stored types at a list of levels -/

private theorem level_specialize (N : Names) (us : List Level) (u : Level)
    (bound : Core.lpb u ≤ us.length) :
    level N (Substitution.substLevel (Substitution.positionalLookup us) u) =
      lvInst (us.map (level N)) u := by
  induction u with
  | param i =>
    have inside : i < us.length := by simpa [Core.lpb] using bound
    simp [Substitution.substLevel, Substitution.positionalLookup, lvInst,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside]
  | _ => simp_all [Substitution.substLevel, Core.lpb, level, lvInst, Nat.max_le]

private theorem term_specialize (N : Names) (us : List Level) (e : VLean.Expr)
    (bound : Core.exprLpb e ≤ us.length) :
    term N id (Substitution.substExpr (Substitution.positionalLookup us) e) =
      termI N (us.map (level N)) e := by
  induction e with
  | const slot levels =>
    have every := foldr_lpb_le (by simpa [Core.exprLpb] using bound)
    simp only [Substitution.substExpr, term, termI, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    exact level_specialize N us u (every u hu)
  | _ => simp_all [Substitution.substExpr, Core.exprLpb, term, termI, level_specialize, Nat.max_le]

private theorem lvInst_take (us : List ConLeche.Level) (n : Nat) (u : Level) (bound : Core.lpb u ≤ n) :
    lvInst (us.take n) u = lvInst us u := by
  induction u with
  | param i =>
    have inside : i < n := by simpa [Core.lpb] using bound
    simp [lvInst, List.getD_eq_getElem?_getD, inside]
  | _ => simp_all [Core.lpb, lvInst, Nat.max_le]

private theorem termI_take (N : Names) (us : List ConLeche.Level) (n : Nat) (e : VLean.Expr)
    (bound : Core.exprLpb e ≤ n) : termI N (us.take n) e = termI N us e := by
  induction e with
  | const slot levels =>
    have every := foldr_lpb_le (by simpa [Core.exprLpb] using bound)
    simp only [termI]
    congr 1
    exact List.map_congr_left fun u hu => lvInst_take us n u (every u hu)
  | _ => simp_all [Core.exprLpb, termI, lvInst_take, Nat.max_le]

private theorem subst_go_take (ps : List ConLeche.Name) (us : List ConLeche.Level) (n : ConLeche.Name) :
    ConLeche.Level.subst.go ps (us.take ps.length) n = ConLeche.Level.subst.go ps us n := by
  induction ps generalizing us with
  | nil => cases us <;> rfl
  | cons p ps ih =>
    cases us with
    | nil => rfl
    | cons u us => simp only [List.length_cons, List.take_succ_cons, ConLeche.Level.subst.go, ih]

private theorem subst_take (ps : List ConLeche.Name) (us : List ConLeche.Level) (u : ConLeche.Level) :
    u.subst ps (us.take ps.length) = u.subst ps us := by
  induction u <;> simp_all [ConLeche.Level.subst, subst_go_take]

private theorem instantiate_take (ps : List ConLeche.Name) (us : List ConLeche.Level) (e : ConLeche.Expr) :
    e.instantiateLevelParams ps (us.take ps.length) = e.instantiateLevelParams ps us := by
  induction e <;> simp_all [ConLeche.Expr.instantiateLevelParams, subst_take]

/-- A positional universe substitution of a stored raw type is the
instantiation of the stored type, when the levels cover its parameters. -/
theorem instantiate_at {ps : List ConLeche.Name} (nodup : ps.Nodup) {ty : VLean.Expr}
    (within : Core.exprLpb ty ≤ ps.length) {us : F}
    (cover : ps.length ≤ (Arrays.readLevels traces us).length) :
    term B.names id (Substitution.substExpr
        (Substitution.positionalLookup (Arrays.readLevels traces us)) ty) =
      (encode ps ty).instantiateLevelParams ps (readL B traces us) := by
  rw [term_specialize _ _ _ (within.trans cover), ← instantiate_take]
  rw [← termI_take B.names _ ps.length ty within]
  exact (instantiate_term B.names ps _ nodup (by simp [cover]) ty within).symm

/-! ## Helper requests -/

theorem mkAppN_eq (f : ConLeche.Expr) (xs : List ConLeche.Expr) :
    ConLeche.Expr.mkAppN f xs = xs.foldl ConLeche.Expr.app f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem holes_term (N : Names) (hi : Nat) (xs : List VLean.Expr) :
    (xs.mapIdx fun i x => VLean.Expr.fvar (hi + i) x).map (term N id) =
      (xs.map (term N id)).mapIdx fun i x => ConLeche.Expr.fvar (hi + i) x := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  rfl

/-- Every helper request has the meaning listed in `Lookups`. -/
theorem lookups_of_checks
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (ident : Identity events d traces B digest) :
    Lookups events d traces B := by
  have infer := checks.apart.infer
  have members : Occur.IndMemberReads events d.slot
      (Arrays.readArray (Arrays.withLevels d traces) traces) := Occur.indMemberReads_of_inventory store checks.apart.member ident.slots
  have constants := Apart.bundle_constants B
  have raw {xs j x : F} (sent : Unit events 8 [xs, j, x]) :
      (Arrays.readArray (Arrays.withLevels d traces) traces xs)[j.val]? =
        some (readExpr (Arrays.withLevels d traces) traces x) :=
    lookupExpr (Arrays.get store.batch store.arrays infer.get sent
      (readExpr (Arrays.withLevels d traces) traces))
  have join : Judgment.Stuck.ReadsConcat (Arrays.withLevels d traces) traces events :=
    Judgment.Stuck.readsConcat store infer.concat
  have dropped {xs n ys : F} (sent : Unit events 198 [xs, n, ys]) :
      Arrays.readArray (Arrays.withLevels d traces) traces ys =
        (Arrays.readArray (Arrays.withLevels d traces) traces xs).drop n.val :=
    Tele.npDropL_of_request store checks.drop infer.concat sent
  constructor
  · exact ident.slots
  · intro xs j x sent
    simp [readA, readE, Shift.readTerms, Shift.readTerm, List.getElem?_map, raw sent]
  · intro xs j x sent
    simp [readNames, Replace.readNames, List.getElem?_map, raw sent]
  · exact Apart.spine_of_request store checks.apart
  · intro s xs b sent
    rw [members sent, ← Occur.contains_names B.names constants]
    congr 1
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact member_iff
  · intro xs ys out sent
    simp only [readA, Shift.readTerms, join sent, List.map_append]
  · intro xs ys out sent
    simp only [readNames, Replace.readNames, join sent, List.map_append]
  · intro f xs out sent
    have read := Judgment.Quotient.readsApps store checks.apps sent
    simp only [readE, Shift.readTerm, read, Select.term_apps]
  · intro xs out sent
    simp only [readNames, Replace.readNames,
      ArrayOps.reverseReads store infer.reverse infer.concat sent, List.map_reverse]
  · exact Infer.instOne store infer
  · exact Close.npAbs1_of_request store checks.map.abs B.names
  · intro ds i body out sent
    have read := Close.npClose_of_request store false checks.close infer.get checks.map.range B.names sent
    simpa only [show (0 : F).val = 0 from rfl, List.drop_zero, closeAt_tele] using read
  · exact Substitution.npLInst_of_request store infer.levels infer.get infer.levelConcat
      infer.levelSubst infer.levelArray infer.levelExpr
  · intro hi ea la xs out sent empty
    let P := Substitution.positionalNames indexNames.constant
    have read := Close.npMap_of_request store checks.map indexNames.constant sent
    have none' : Arrays.readArray (Arrays.withLevels d traces) traces ea = [] := by
      simpa [readA, Shift.readTerms] using empty
    have same : (Arrays.readArray (Arrays.withLevels d traces) traces out).map (term P id) =
        ((Arrays.readArray (Arrays.withLevels d traces) traces xs).mapIdx
          fun i x => VLean.Expr.fvar (hi.val + i) x).map (term P id) := by
      rw [holes_term]
      have element : Close.indexedElement 12 hi.val = fun i x => .fvar (hi.val + i) x := by
        funext i x
        simp only [Close.indexedElement, show (12 : F) ≠ 3 by decide, ite_false]
      simpa [Close.MapMeaning, Shift.readTerms, element, none', List.mapIdx] using read
    have param : Function.Injective P.levelParam := fun i j h => (ConLeche.Name.num.inj h).2
    have found := List.map_injective_iff.mpr (term_injective P
      (fun i j h => (ConLeche.Name.num.inj h).2) param) same
    simp only [readA, Shift.readTerms, found, holes_term]
  · intro e table out sent present
    have read := Apps.npRepF_conLeche_of_request store infer.get checks.apart.rep B.names sent
    refine read.trans (congrArg (ConLeche.Expr.replaceFVars · _) ?_)
    funext i
    simp only [readA, Shift.readTerms, List.getElem?_map, Apps.tableLookup]
    cases entry : (Arrays.readArray (Arrays.withLevels d traces) traces table)[i]? with
    | none => rfl
    | some x =>
      have real : x ≠ .bvar 0 := by
        rintro rfl
        exact present (List.mem_map.mpr ⟨_, List.mem_of_getElem? entry, rfl⟩)
      simp only [Option.bind_some, Apps.withoutSentinel_of_ne real]
  · intro e xs us b n out sent
    exact Replace.npRepApps_of_request store checks.repApps checks.repPh infer.get infer.take infer.concat
      (Replace.memberReads_of_inventory store checks.apart.member ident.slots) infer.levels
      checks.apart.levelNeq infer.levelConcat checks.apart.levelArrayNeq rfl rfl B.names constants
      (Apart.bundle_levels_injective B) sent
  · intro e xs lo hi b sent named
    rw [← occurNames_eq named]
    exact Occur.npOcc_of_request store checks.occ members B.names constants sent
  · intro es xs lo hi b sent named
    rw [← occurNames_eq named]
    exact Occur.npOccAny_of_request store checks.occAny checks.occ infer.get members B.names constants sent
  · exact Occur.npBOcc_of_request store checks.bocc B.names
  · exact Occur.npWscA_of_request store checks.wscA checks.wsc infer.get B.names
  · exact Apart.neq_of_request store checks.apart ident
  · exact Occur.npScopeA_of_request store checks.scopeA infer.get B.names
  · intro xs n ys sent
    have read := ArrayOps.takeReads store infer.take infer.concat sent
    simp only [readA, Shift.readTerms, read, List.map_take]
  · intro xs n ys sent
    simp only [readA, Shift.readTerms, dropped sent, List.map_drop]
  · intro xs n ys sent
    simp only [readNames, Replace.readNames, dropped sent, List.map_drop]
  · exact Tele.npStrip_of_request store checks.strip infer.concat B.names
  · exact Tele.npPiAll_of_request store checks.piAll infer.concat B.names
  · exact Tele.npInstPis_of_request store checks.instPis infer.concat infer.one B.names
  · intro xs sent
    have read := Tele.npFvarSeq_of_request store checks.fvars infer.levels rfl B.names sent
    simp only [show (0 : F).val = 0 from rfl, Nat.zero_add] at read
    exact read
  · intro l r' sent
    exact Substitution.code_eq_two (Apart.equiv_of_request store checks.apart sent)

end VLean.K.Nested.Walk
