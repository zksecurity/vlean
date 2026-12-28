import Proof.K.Nested.Generator.Inventory
import Proof.K.Judgment.Quotient.Apps
import Proof.K.Nested.Close
import Proof.K.Nested.Compare.LevelNames
import Proof.Families.NestedSourceView

/-! The helper families read by the generator rules, at the certificate's
names. Each field of `Helpers` is the con-leche equation of one helper bus;
`helpers_of_store` proves all of them from the families' checked providers. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness
open FamilySoundness.NestedSourceView (lvInst termI foldr_lpb_le instantiate_term)
open Judgment.Application (Store)
open Shift (readTerm readTerms)

abbrev Unit (events : List Event) (bus : Nat) (args : List F) : Prop :=
  ((bus, args), (1 : F)) ∈ events

/-- Checked layouts of the helper providers. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  tele : Tele.checkInventory key = true
  maps : Close.MapChecks key
  closeT : Close.checkClose key false = true
  closeL : Close.checkClose key true = true
  apps : Judgment.Quotient.checkApps key = true
  spine : Spine.checkInventory key = true
  occ : Occur.checkOcc key = true
  member : Occur.checkIndMember key = true

/-! ## Terms at two choices of names -/

private theorem level_inj {n : Names} (inj : Function.Injective n.levelParam) :
    Function.Injective (level n) := Compare.level_inj inj

theorem term_inj {n : Names} (constants : Function.Injective n.constant)
    (levels : Function.Injective n.levelParam) : Function.Injective (term n id) := by
  intro a
  induction a with
  | const slot us =>
    intro b same
    cases b <;> simp only [term, ConLeche.Expr.const.injEq, reduceCtorEq] at same
    rw [constants same.1, List.map_injective_iff.mpr (level_inj levels) same.2]
  | sort u =>
    intro b same
    cases b <;> simp only [term, ConLeche.Expr.sort.injEq, reduceCtorEq] at same
    rw [level_inj levels same]
  | proj slot i e ih =>
    intro b same
    cases b <;> simp only [term, ConLeche.Expr.proj.injEq, reduceCtorEq] at same
    rw [constants same.1, same.2.1, ih same.2.2]
  | bvar | natLit | strLit =>
    intro b same
    cases b <;> simp_all [term]
  | _ =>
    intro b same
    cases b <;> simp_all [term]
    grind

/-- The annotation of a free variable, on stored expressions. -/
def annotation : VLean.Expr → VLean.Expr
  | .fvar _ t => t
  | e => e

theorem term_annotation (n : Names) (e : VLean.Expr) :
    term n id (annotation e) = (term n id e).fvarTypeD := by
  cases e <;> rfl

/-! ## Instantiation with spare levels -/

private theorem go_take (ps : List ConLeche.Name) (us : List ConLeche.Level) (n : ConLeche.Name) :
    ConLeche.Level.subst.go ps us n = ConLeche.Level.subst.go ps (us.take ps.length) n := by
  induction ps generalizing us with
  | nil => cases us <;> rfl
  | cons p ps ih =>
    cases us with
    | nil => rfl
    | cons u us => simp only [ConLeche.Level.subst.go, List.length_cons, List.take_succ_cons, ← ih]

private theorem subst_take (ps : List ConLeche.Name) (us : List ConLeche.Level) (u : ConLeche.Level) :
    u.subst ps us = u.subst ps (us.take ps.length) := by
  induction u <;> simp_all [ConLeche.Level.subst]
  exact go_take ps us _

theorem instantiate_take (ps : List ConLeche.Name) (us : List ConLeche.Level) (e : ConLeche.Expr) :
    e.instantiateLevelParams ps us = e.instantiateLevelParams ps (us.take ps.length) := by
  have levels : ConLeche.Level.subst ps us = ConLeche.Level.subst ps (us.take ps.length) :=
    funext (subst_take ps us)
  induction e <;> simp_all [ConLeche.Expr.instantiateLevelParams]

private theorem level_specialize (N : Names) (us : List Level) (u : Level) (bound : lpb u ≤ us.length) :
    level N (Substitution.substLevel (Substitution.positionalLookup us) u) =
      lvInst (us.map (level N)) u := by
  induction u with
  | param i =>
    have inside : i < us.length := by simpa [lpb] using bound
    simp [Substitution.substLevel, Substitution.positionalLookup, lvInst,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside]
  | _ => simp_all [Substitution.substLevel, lpb, level, lvInst, Nat.max_le]

private theorem term_specialize (N : Names) (us : List Level) (e : VLean.Expr)
    (bound : exprLpb e ≤ us.length) :
    term N id (Substitution.substExpr (Substitution.positionalLookup us) e) =
      termI N (us.map (level N)) e := by
  induction e with
  | const slot levels =>
    have every := foldr_lpb_le (by simpa [exprLpb] using bound)
    simp only [Substitution.substExpr, term, termI, List.map_map]
    congr 1
    exact List.map_congr_left fun u hu => level_specialize N us u (every u hu)
  | _ => simp_all [Substitution.substExpr, exprLpb, term, termI, level_specialize, Nat.max_le]

private theorem lvInst_take (us : List ConLeche.Level) {n : Nat} (u : Level) (bound : lpb u ≤ n) :
    lvInst us u = lvInst (us.take n) u := by
  induction u with
  | param i =>
    have inside : i < n := by simpa [lpb] using bound
    simp [lvInst, List.getD_eq_getElem?_getD, inside]
  | _ => simp_all [lpb, lvInst, Nat.max_le]

private theorem termI_take (N : Names) (us : List ConLeche.Level) {n : Nat} (e : VLean.Expr)
    (bound : exprLpb e ≤ n) : termI N us e = termI N (us.take n) e := by
  induction e with
  | const slot levels =>
    have every := foldr_lpb_le (by simpa [exprLpb] using bound)
    simp only [termI]
    congr 1
    exact List.map_congr_left fun u hu => lvInst_take us u (every u hu)
  | sort u => simp only [termI, lvInst_take us u (by simpa [exprLpb] using bound)]
  | _ => simp_all [exprLpb, termI, Nat.max_le]

private theorem formals_nodup (n : Nat) : (formals n).Nodup :=
  List.Nodup.map (fun _ _ h => by simpa using h) List.nodup_range

/-- The substituted expression reads as con-leche's instantiation of the
declared type, also when more levels are supplied than the declaration has. -/
theorem instantiate_declared {N : Names} (constants : N.constant = indexNames.constant)
    {us : List Level} {arity : Nat} {e : VLean.Expr} (bound : exprLpb e ≤ arity) (enough : arity ≤ us.length) :
    term N id (Substitution.substExpr (Substitution.positionalLookup us) e) =
      (encode (formals arity) e).instantiateLevelParams (formals arity) (us.map (level N)) := by
  have len : (formals arity).length = arity := by simp [formals]
  have names : declarationNames indexNames (formals arity) = declarationNames N (formals arity) := by
    simp only [declarationNames, constants]
  rw [term_specialize N us e (bound.trans enough), instantiate_take, len, encode, names,
    instantiate_term N (formals arity) _ (formals_nodup arity) (by simp [len, enough]) e (by rw [len]; exact bound)]
  exact termI_take N _ e bound

/-! ## The equations of the helper buses -/

/-- The equations of the helper buses, for the reading `E` of an expression
identifier and `A` of an expression array identifier at the names `N`. -/
structure Helpers (events : List Event) (d : Decoders) (traces : List (Option Trace)) (N : Names)
    (E : F → ConLeche.Expr) (A : F → List ConLeche.Expr) (members : F → List ConLeche.Name) : Prop where
  opens : ∀ {e n i fvs body : F}, Unit events 202 [e, n, i, fvs, body] →
    ConLeche.openPisAtFvars n.val (E e) i.val = some (A fvs, E body)
  instPis : ∀ {xs e out : F}, Unit events 203 [xs, e, out] →
    ConLeche.instPisWith (A xs) (E e) = some (E out)
  piDoms : ∀ {xs e ds rest : F}, Unit events 204 [xs, e, ds, rest] →
    ConLeche.targetPiDomsWith (A xs) (E e) = some (A ds)
  piAll : ∀ {e n ds res : F}, Unit events 201 [e, n, ds, res] →
    (E e).piBinders = (A ds, E res) ∧ n.val = (A ds).length
  /-- The telescope of a declared type, at the declaration's own names. -/
  declaredSort : ∀ {e n ds res : F} (N' : Names), Unit events 201 [e, n, ds, res] →
    (term N' id (Substitution.readTerm d traces e)).piBinders.2 =
      term N' id (Substitution.readTerm d traces res)
  drop : ∀ {xs n ys : F}, Unit events 198 [xs, n, ys] → A ys = (A xs).drop n.val
  closeT : ∀ {ds i body out : F}, Unit events 172 [ds, 0, i, body, out] →
    E out = ConLeche.closeTelescope (A ds) i.val (E body)
  closeL : ∀ {ds i body out : F}, Unit events 173 [ds, 0, i, body, out] →
    E out = ConLeche.closeLams (A ds) i.val (E body)
  annotations : ∀ {n1 n2 n3 ea la xs ys : F}, Unit events 175 [9, n1, n2, n3, ea, la, xs, ys] →
    A ys = (A xs).map ConLeche.Expr.fvarTypeD
  instantiate : ∀ {e us out : F} {arity : Nat}, Unit events 174 [e, us, out] →
    exprLpb (Substitution.readTerm d traces e) ≤ arity →
    arity ≤ (Arrays.readLevels traces us).length →
    E out = (encode (formals arity) (Substitution.readTerm d traces e)).instantiateLevelParams
      (formals arity) ((Arrays.readLevels traces us).map (level N))
  get : ∀ {xs i x : F}, Unit events 8 [xs, i, x] → (A xs)[i.val]? = some (E x)
  concat : ∀ {xs ys out : F}, Unit events 60 [xs, ys, out] → A out = A xs ++ A ys
  apps : ∀ {f xs out : F}, Unit events 61 [f, xs, out] → E out = (E f).mkAppN (A xs)
  spine : ∀ {e head args : F}, Unit events 15 [e, head, args] →
    (E e).getAppFn = E head ∧ (E e).getAppArgs = A args
  occurs : ∀ {e xs b : F}, Unit events 181 [e, xs, 0, 0, b] →
    b = Occur.bit ((E e).nestOcc (members xs) 0 0)

private theorem mkAppN_term (N : Names) (xs : List VLean.Expr) (f : VLean.Expr) :
    term N id (xs.foldl VLean.Expr.app f) = ConLeche.Expr.mkAppN (term N id f) (xs.map (term N id)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}

private theorem annotations_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : Close.MapChecks key) (N : Names) {n1 n2 n3 ea la xs ys : F}
    (sent : Unit events 175 [9, n1, n2, n3, ea, la, xs, ys]) :
    readTerms N (Arrays.withLevels d traces) traces ys =
      (readTerms N (Arrays.withLevels d traces) traces xs).map ConLeche.Expr.fvarTypeD := by
  let P := Substitution.positionalNames (ConLeche.Name.num .anonymous)
  have meaning := Close.npMap_of_request store checks (ConLeche.Name.num .anonymous) sent
  simp only [Close.MapMeaning, show ¬ ((9 : F) = 3 ∨ (9 : F) = 12) by decide, ite_false] at meaning
  have injective : Function.Injective (term P id) :=
    term_inj (fun _ _ h => by simpa [P, Substitution.positionalNames] using h)
      (fun _ _ h => by simpa [P, Substitution.positionalNames] using h)
  have raw : Arrays.readArray (Arrays.withLevels d traces) traces ys =
      (Arrays.readArray (Arrays.withLevels d traces) traces xs).map annotation := by
    apply List.map_injective_iff.mpr injective
    change readTerms P _ _ ys = _
    rw [meaning, List.map_map, List.map_map]
    exact List.map_congr_left fun e _ => (term_annotation P e).symm
  rw [readTerms, raw, readTerms, List.map_map, List.map_map]
  exact List.map_congr_left fun e _ => term_annotation N e

theorem helpers_of_tests
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (slots : Occur.SlotTests params events d) {N : Names}
    (constants : N.constant = indexNames.constant) :
    Helpers events d traces N (readTerm N (Arrays.withLevels d traces) traces)
      (readTerms N (Arrays.withLevels d traces) traces)
      (Occur.readNames N (Arrays.withLevels d traces) traces) := by
  have inventory := checks.tele
  simp only [Tele.checkInventory, Bool.and_eq_true, and_assoc] at inventory
  obtain ⟨_, drop, _, _, piAll, openPis, instPis, piDoms, _, _⟩ := inventory
  have concat := checks.maps.concat
  have inst := checks.maps.inst1
  have injective : Function.Injective N.constant := by
    rw [constants]
    intro i j same
    simpa [indexNames] using same
  exact {
    opens := Tele.npOpen_of_request store openPis concat inst N
    instPis := Tele.npInstPis_of_request store instPis concat inst N
    piDoms := fun sent => (Tele.npPiDomsWith_of_request store piDoms concat inst N sent).1
    piAll := Tele.npPiAll_of_request store piAll concat N
    declaredSort := fun N' sent => congrArg Prod.snd (Tele.npPiAll_of_request store piAll concat N' sent).1
    drop := fun sent => by
      rw [readTerms, Tele.npDropL_of_request store drop concat sent, List.map_drop]
    closeT := fun sent => by
      simpa only [show (0 : F).val = 0 from rfl, List.drop_zero, closeAt_tele] using
        Close.npClose_of_request store false checks.closeT checks.maps.get checks.maps.range N sent
    closeL := fun sent => by
      simpa only [show (0 : F).val = 0 from rfl, List.drop_zero, closeAt_lams] using
        Close.npClose_of_request store true checks.closeL checks.maps.get checks.maps.range N sent
    annotations := annotations_of_request store checks.maps N
    instantiate := fun sent bound enough => by
      have subst := Substitution.npLInst_of_request store checks.maps.levels checks.maps.get
        checks.maps.levelConcat checks.maps.lsubst checks.maps.lsubstArray checks.maps.linst sent
      change term N id (Substitution.readTerm d traces _) = _
      rw [subst]
      exact instantiate_declared constants bound enough
    get := Occur.getTermAt store checks.maps.get N
    concat := fun sent => by
      simp only [readTerms, Judgment.Stuck.readsConcat store concat sent, List.map_append]
    apps := fun sent => by
      simp only [readTerm, Judgment.Quotient.readsApps store checks.apps sent, mkAppN_term]
    spine := fun sent => spineAgreement _ _ _ _ _ (Spine.readsSpine store checks.spine sent)
    occurs := fun sent => Occur.npOcc_of_request store checks.occ
      (Occur.indMemberReads_of_tests store checks.member slots) N injective sent }

theorem helpers_of_store
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (slots : Function.Injective d.slot) {N : Names}
    (constants : N.constant = indexNames.constant) :
    Helpers events d traces N (readTerm N (Arrays.withLevels d traces) traces)
      (readTerms N (Arrays.withLevels d traces) traces)
      (Occur.readNames N (Arrays.withLevels d traces) traces) :=
  helpers_of_tests store checks (fun {_} _ eq => slots eq) constants

end VLean.K.Nested.Generator
