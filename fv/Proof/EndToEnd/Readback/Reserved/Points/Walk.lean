import Proof.EndToEnd.Readback.Reserved.Points.Graph
import Proof.EndToEnd.Readback.Wrappers.Decode
import Proof.TermAdmission.PublicSupport
import Spec.TermAdmission.Reserved

/-! Compare a term of the setup graph with a con-leche term.

`matchesExpr` walks both terms together. When it succeeds, the shared log
assigns a term to the node, and the naming of a history translates this term
to the con-leche term, provided that the history knows every slot the term
mentions. Names of constants are taken from a table of address nodes. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedPoints
open Swirl K J0 Core.Admission
open K.Expressions (blocks)
open CoreSoundness (level term)
open TermAdmission (References)
open Pins (headAt head_limbs)

abbrev NameTable := List (Nat × ConLeche.Name)

/-- Enough for the preimage of any term node, which absorbs at most four blocks. -/
def opening (n : Nat) : Option (List Nat) := preimage 8 n []

/-- The number packed into a single literal block. -/
def natAt (h : Nat) : Option Nat :=
  (SetupData.literals[h]?).map fun v =>
    Core.Arithmetic.decode (K.Literals.natDigits (K.Literals.payload (v.toList[1]?.getD 0) [v.toList]))

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

theorem opening_blocks (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {n : Nat} {xs : List Nat} (found : opening n = some xs) :
    blocks log (arena n).toList = xs.map fun i => (arena i).toList :=
  preimage_blocks replay good found

theorem natAt_reads (replay : ExportCore.SetupReplay arena params log) {n h m : Nat}
    (opened : blocks log (arena n).toList = [(arena h).toList]) (value : natAt h = some m) :
    K.Literals.natReference log (arena n).toList = m := by
  obtain ⟨v, at_, rfl⟩ := Option.map_eq_some_iff.mp value
  rw [K.Literals.natReference, opened, replay.literal h v at_]
  rfl

-- Keep the literal table and the packed graph folded while Lean derives equations.
attribute [local irreducible] headAt opening natAt

/-- The tag and the scalar of a node, and the nodes after its header. -/
def view (n : Nat) : Option (Nat × Nat × List Nat) :=
  match opening n with
  | some (h :: xs) => (headAt h).map fun e => (e.1, e.2, xs)
  | _ => none

/-- Look a node up with the built-in comparison of numbers. -/
def labelOf : NameTable → Nat → ConLeche.Name
  | [], _ => .anonymous
  | e :: es, n => cond (Nat.beq e.1 n) e.2 (labelOf es n)

def isListed : NameTable → Nat → Bool
  | [], _ => false
  | e :: es, n => Nat.beq e.1 n || isListed es n

/-- The node is in the table under this name. -/
def named (names : NameTable) (x : Nat) (c : ConLeche.Name) : Bool :=
  isListed names x && decide (labelOf names x = c)

/- Both walks recurse on the con-leche term, whose shared subterms are
constants. The kernel caches the head normal form of the scrutinee of a match,
and the trailing `&& true` makes every recursive call such a scrutinee, so each
pair of nodes is compared once. -/

def matchesLevel (ps : List ConLeche.Name) : ConLeche.Level → Nat → Bool
  | .zero, n => match view n with
    | some (t, _, []) => Nat.beq t 1
    | _ => false
  | .succ a, n => match view n with
    | some (t, _, [x]) => Nat.beq t 2 && (matchesLevel ps a x && true)
    | _ => false
  | .max a b, n => match view n with
    | some (t, _, [x, y]) => Nat.beq t 3 && (matchesLevel ps a x && (matchesLevel ps b y && true))
    | _ => false
  | .imax a b, n => match view n with
    | some (t, _, [x, y]) => Nat.beq t 4 && (matchesLevel ps a x && (matchesLevel ps b y && true))
    | _ => false
  | .param p, n => match view n with
    | some (t, i, []) => Nat.beq t 5 && decide (ps[i]?.getD .anonymous = p)
    | _ => false

def matchesAll (ps : List ConLeche.Name) : List ConLeche.Level → List Nat → Bool
  | [], [] => true
  | u :: us, x :: xs => matchesLevel ps u x && matchesAll ps us xs
  | _, _ => false

def matchesLevels (ps : List ConLeche.Name) (us : List ConLeche.Level) (n : Nat) : Bool :=
  match opening n with
  | some (_ :: xs) => matchesAll ps us xs
  | _ => false

def matchesExpr (names : NameTable) (ps : List ConLeche.Name) : ConLeche.Expr → Nat → Bool
  | .bvar j, n => match view n with
    | some (t, i, []) => Nat.beq t 16 && Nat.beq i j
    | _ => false
  | .sort u, n => match view n with
    | some (t, _, [x]) => Nat.beq t 17 && (matchesLevel ps u x && true)
    | _ => false
  | .const c us, n => match view n with
    | some (t, _, [x, y]) => Nat.beq t 18 && (named names x c && matchesLevels ps us y)
    | _ => false
  | .app a b, n => match view n with
    | some (t, _, [x, y]) => Nat.beq t 19 && (matchesExpr names ps a x && (matchesExpr names ps b y && true))
    | _ => false
  | .lam a b, n => match view n with
    | some (t, _, [x, y]) => Nat.beq t 20 && (matchesExpr names ps a x && (matchesExpr names ps b y && true))
    | _ => false
  | .forallE a b, n => match view n with
    | some (t, _, [x, y]) => Nat.beq t 21 && (matchesExpr names ps a x && (matchesExpr names ps b y && true))
    | _ => false
  | .letE a b c, n => match view n with
    | some (t, _, [x, y, z]) => Nat.beq t 22 &&
        (matchesExpr names ps a x && (matchesExpr names ps b y && (matchesExpr names ps c z && true)))
    | _ => false
  | .proj c j a, n => match view n with
    | some (t, i, [x, y]) => Nat.beq t 23 &&
        (named names x c && (Nat.beq i j && (matchesExpr names ps a y && true)))
    | _ => false
  | .lit (.natVal m), n => match opening n with
    | some [h] => decide ((headAt h).map Prod.fst = some 24) && decide (natAt h = some m)
    | _ => false
  | _, _ => false

theorem of_named {names : NameTable} {x : Nat} {c : ConLeche.Name} (ok : named names x c = true) :
    (x, c) ∈ names := by
  obtain ⟨found, eq⟩ := Bool.and_eq_true_iff.mp ok
  replace eq := of_decide_eq_true eq
  clear ok
  induction names with
  | nil => cases found
  | cons e es ih =>
    rw [labelOf] at eq
    rw [isListed] at found
    cases same : Nat.beq e.1 x with
    | true =>
      rw [same] at eq
      obtain rfl := Nat.eq_of_beq_eq_true same
      exact List.mem_cons.mpr (.inl (Prod.ext rfl eq.symm))
    | false =>
      rw [same] at eq found
      exact List.mem_cons_of_mem _ (ih found eq)

private theorem level_step {d : J0.Digest} {bs : List J0.Digest} {u : Level} (opened : blocks log d = bs)
    (eventually : ∃ m, ∀ n ≥ m, LevelHash.interpret (LevelHash.readDepth log n) bs = u) :
    LevelHash.Reads log d u := by
  obtain ⟨m, hm⟩ := eventually
  refine ⟨m + 1, ?_⟩
  rintro (_ | n) le
  · omega
  rw [LevelHash.readDepth, opened]
  exact hm n (Nat.le_of_succ_le_succ le)

private theorem expr_step {refs : Expressions.References} {d : J0.Digest} {bs : List J0.Digest}
    {e : VLean.Expr} (opened : blocks log d = bs)
    (eventually : ∃ m, ∀ n ≥ m,
      Expressions.interpret refs (Expressions.readDepth log refs n) d bs = e) :
    Expressions.Reads log refs d e := by
  obtain ⟨m, hm⟩ := eventually
  refine ⟨m + 1, ?_⟩
  rintro (_ | n) le
  · omega
  rw [Expressions.readDepth, opened]
  exact hm n (Nat.le_of_succ_le_succ le)

/-- How the reserved check names the constants and the parameters of a term. -/
abbrev namesOf (h : Reserved.History) (ps : List ConLeche.Name) : CoreSoundness.Names :=
  ⟨fun i => (h i).getD .anonymous, fun i => ps[i]?.getD .anonymous⟩

section
variable (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
include replay good

theorem view_blocks {n t i : Nat} {xs : List Nat} (found : view n = some (t, i, xs)) :
    ∃ hd : J0.Digest, blocks log (arena n).toList = hd :: xs.map (fun i => (arena i).toList) ∧
      (hd.headD 0).val = t ∧ ((hd[1]?).getD 0).val = i := by
  unfold view at found
  split at found
  case h_2 => cases found
  case h_1 h ys opened =>
    obtain ⟨⟨a, b⟩, head, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact ⟨_, opening_blocks replay good opened, head_limbs replay head⟩

theorem matchesLevel_reads (h : Reserved.History) {ps : List ConLeche.Name}
    {v : ConLeche.Level} {n : Nat} (ok : matchesLevel ps v n = true) :
    ∃ u, LevelHash.Reads log (arena n).toList u ∧ level (namesOf h ps) u = v := by
  induction v generalizing n with
  | zero | param p | succ a iha | max a b iha ihb | imax a b iha ihb =>
    simp only [matchesLevel, Bool.and_true] at ok
    split at ok
    case h_2 => cases ok
    case h_1 found =>
      obtain ⟨hd, opened, tag, scalar⟩ := view_blocks replay good found
      first
      | -- a parameter
        obtain ⟨is, value⟩ := Bool.and_eq_true_iff.mp ok
        have value := of_decide_eq_true value
        obtain rfl := Nat.eq_of_beq_eq_true is
        exact ⟨.param _, level_step opened ⟨0, fun _ _ => by
          simp only [LevelHash.interpret, List.headD_cons, tag, scalar]⟩,
          congrArg ConLeche.Level.param value⟩
      | -- two children
        obtain ⟨is, both⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp both
        obtain rfl := Nat.eq_of_beq_eq_true is
        obtain ⟨u, ⟨i, hi⟩, rfl⟩ := iha left
        obtain ⟨w, ⟨j, hj⟩, rfl⟩ := ihb right
        first
        | exact ⟨.max u w, level_step opened ⟨i + j, fun n le => by
            simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]
            exact congrArg₂ Level.max (hi n (by omega)) (hj n (by omega))⟩, rfl⟩
        | exact ⟨.imax u w, level_step opened ⟨i + j, fun n le => by
            simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]
            exact congrArg₂ Level.imax (hi n (by omega)) (hj n (by omega))⟩, rfl⟩
      | -- a successor
        obtain ⟨is, child⟩ := Bool.and_eq_true_iff.mp ok
        obtain rfl := Nat.eq_of_beq_eq_true is
        obtain ⟨u, ⟨i, hi⟩, rfl⟩ := iha child
        exact ⟨.succ u, level_step opened ⟨i, fun n le => by
          simp only [LevelHash.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg Level.succ (hi n le)⟩, rfl⟩
      | obtain rfl := Nat.eq_of_beq_eq_true ok
        exact ⟨.zero, level_step opened ⟨0, fun _ _ => by
          simp only [LevelHash.interpret, List.headD_cons, tag]⟩, rfl⟩

private theorem matchesAll_reads (h : Reserved.History) {ps : List ConLeche.Name}
    {xs : List Nat} {vs : List ConLeche.Level} (ok : matchesAll ps vs xs = true) :
    (xs.map fun i => LevelHash.readLevel log (arena i).toList).map (level (namesOf h ps)) = vs := by
  induction xs generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons => cases ok
  | cons x xs ih => cases vs with
    | nil => cases ok
    | cons v vs =>
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨u, reads, eq⟩ := matchesLevel_reads replay good h first
      rw [List.map_cons, List.map_cons, ih rest, reads.eq, eq]

theorem matchesLevels_reads (h : Reserved.History) {ps : List ConLeche.Name} {n : Nat}
    {vs : List ConLeche.Level} (ok : matchesLevels ps vs n = true) :
    (LevelHash.readLevels log (arena n).toList).map (level (namesOf h ps)) = vs := by
  rw [matchesLevels] at ok
  split at ok
  case h_2 => cases ok
  case h_1 hd xs found =>
    rw [LevelHash.readLevels, opening_blocks replay good found, List.map_cons, List.drop_succ_cons,
      List.drop_zero, List.map_map]
    simpa only [List.map_map, Function.comp_def] using matchesAll_reads replay good h ok

/-- The slots of the address nodes in a table. -/
def Listed (arena : Nat → Vector F 8) (slot : J0.Digest → Nat) (names : NameTable) (i : Nat) : Prop :=
  ∃ x c, (x, c) ∈ names ∧ i = slot (arena x).toList

/-- **A successful comparison names the term read at the node.** The term
only mentions slots of the table, and the history only has to know these. -/
theorem matchesExpr_reads (h : Reserved.History) {slot : J0.Digest → Nat} {name : Nat → ConLeche.Name}
    {names : NameTable} (labels : ∀ i c, (i, c) ∈ names → name (slot (arena i).toList) = c)
    {ps : List ConLeche.Name} {v : ConLeche.Expr} {n : Nat}
    (ok : matchesExpr names ps v n = true) :
    ∃ e, Expressions.Reads log (Judgment.references log slot) (arena n).toList e ∧
      References (Listed arena slot names) e ∧
      (References (fun i => h i = some (name i)) e → term (namesOf h ps) id e = v) := by
  have known {x : Nat} {c : ConLeche.Name} (found : named names x c = true)
      (at_ : h (slot (arena x).toList) = some (name (slot (arena x).toList))) :
      (namesOf h ps).constant (slot (arena x).toList) = c := by
    change (h _).getD _ = _
    rw [at_, labels x c (of_named found)]
    rfl
  have listed {x : Nat} {c : ConLeche.Name} (found : named names x c = true) :
      Listed arena slot names (slot (arena x).toList) := ⟨x, c, of_named found, rfl⟩
  induction v generalizing n with
  | fvar => cases ok
  | bvar j =>
    simp only [matchesExpr] at ok
    split at ok
    case h_2 => cases ok
    case h_1 found =>
      obtain ⟨hd, opened, tag, scalar⟩ := view_blocks replay good found
      obtain ⟨is, same⟩ := Bool.and_eq_true_iff.mp ok
      obtain rfl := Nat.eq_of_beq_eq_true is
      obtain rfl := Nat.eq_of_beq_eq_true same
      exact ⟨.bvar _, expr_step opened ⟨0, fun _ _ => by
        simp only [Expressions.interpret, List.headD_cons, tag, scalar]⟩, trivial, fun _ => rfl⟩
  | sort u =>
    simp only [matchesExpr, Bool.and_true] at ok
    split at ok
    case h_2 => cases ok
    case h_1 found =>
      obtain ⟨hd, opened, tag, _⟩ := view_blocks replay good found
      obtain ⟨is, child⟩ := Bool.and_eq_true_iff.mp ok
      obtain rfl := Nat.eq_of_beq_eq_true is
      obtain ⟨l, reads, rfl⟩ := matchesLevel_reads replay good h child
      exact ⟨.sort l, expr_step opened ⟨0, fun _ _ => by
        simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
        exact congrArg VLean.Expr.sort reads.eq⟩, trivial, fun _ => rfl⟩
  | const c us =>
    simp only [matchesExpr] at ok
    split at ok
    case h_2 => cases ok
    case h_1 x y found =>
      obtain ⟨hd, opened, tag, _⟩ := view_blocks replay good found
      obtain ⟨is, both⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨at_, levels⟩ := Bool.and_eq_true_iff.mp both
      obtain rfl := Nat.eq_of_beq_eq_true is
      refine ⟨.const (slot (arena x).toList) (LevelHash.readLevels log (arena y).toList),
        expr_step opened ⟨0, fun _ _ => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          rfl⟩, listed at_, fun refs => ?_⟩
      exact congrArg₂ ConLeche.Expr.const (known at_ refs) (matchesLevels_reads replay good h levels)
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    simp only [matchesExpr, Bool.and_true] at ok
    split at ok
    case h_2 => cases ok
    case h_1 found =>
      obtain ⟨hd, opened, tag, _⟩ := view_blocks replay good found
      obtain ⟨is, both⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp both
      obtain rfl := Nat.eq_of_beq_eq_true is
      obtain ⟨p, ⟨i, hi⟩, rp, ep⟩ := iha left
      obtain ⟨q, ⟨j, hj⟩, rq, eq⟩ := ihb right
      first
      | exact ⟨.app p q, expr_step opened ⟨i + j, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ VLean.Expr.app (hi n (by omega)) (hj n (by omega))⟩, ⟨rp, rq⟩,
          fun refs => congrArg₂ ConLeche.Expr.app (ep refs.1) (eq refs.2)⟩
      | exact ⟨.lam p q, expr_step opened ⟨i + j, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ VLean.Expr.lam (hi n (by omega)) (hj n (by omega))⟩, ⟨rp, rq⟩,
          fun refs => congrArg₂ ConLeche.Expr.lam (ep refs.1) (eq refs.2)⟩
      | exact ⟨.pi p q, expr_step opened ⟨i + j, fun n le => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg₂ VLean.Expr.pi (hi n (by omega)) (hj n (by omega))⟩, ⟨rp, rq⟩,
          fun refs => congrArg₂ ConLeche.Expr.forallE (ep refs.1) (eq refs.2)⟩
  | letE a b c iha ihb ihc =>
    simp only [matchesExpr, Bool.and_true] at ok
    split at ok
    case h_2 => cases ok
    case h_1 found =>
      obtain ⟨hd, opened, tag, _⟩ := view_blocks replay good found
      obtain ⟨is, rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨left, rest⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨right, last⟩ := Bool.and_eq_true_iff.mp rest
      obtain rfl := Nat.eq_of_beq_eq_true is
      obtain ⟨p, ⟨i, hi⟩, rp, ep⟩ := iha left
      obtain ⟨q, ⟨j, hj⟩, rq, eq⟩ := ihb right
      obtain ⟨r, ⟨l, hl⟩, rr, er⟩ := ihc last
      exact ⟨.letE p q r, expr_step opened ⟨i + j + l, fun n le => by
        simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
        exact congr (congrArg₂ VLean.Expr.letE (hi n (by omega)) (hj n (by omega)))
          (hl n (by omega))⟩, ⟨rp, rq, rr⟩,
        fun refs => congr (congrArg₂ ConLeche.Expr.letE (ep refs.1) (eq refs.2.1)) (er refs.2.2)⟩
  | proj c j a iha =>
    simp only [matchesExpr, Bool.and_true] at ok
    split at ok
    case h_2 => cases ok
    case h_1 i x y found =>
      obtain ⟨hd, opened, tag, scalar⟩ := view_blocks replay good found
      obtain ⟨is, rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨at_, rest⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨same, child⟩ := Bool.and_eq_true_iff.mp rest
      obtain rfl := Nat.eq_of_beq_eq_true is
      obtain rfl := Nat.eq_of_beq_eq_true same
      obtain ⟨p, ⟨l, hl⟩, rp, ep⟩ := iha child
      refine ⟨.proj (slot (arena x).toList) i p, expr_step opened ⟨l, fun n le => ?_⟩,
        ⟨listed at_, rp⟩, fun refs => ?_⟩
      · simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag, scalar]
        exact congrArg (VLean.Expr.proj _ i) (hl n le)
      · exact congrArg₂ (fun c e => ConLeche.Expr.proj c i e) (known at_ refs.1) (ep refs.2)
  | lit value =>
    cases value with
    | strVal => cases ok
    | natVal m =>
      simp only [matchesExpr] at ok
      split at ok
      case h_2 => cases ok
      case h_1 s found =>
        obtain ⟨is, value⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨⟨t, c⟩, head, eq⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true is)
        cases eq
        have opened := opening_blocks replay good found
        obtain ⟨tag, _⟩ := head_limbs replay head
        exact ⟨.natLit m, expr_step opened ⟨0, fun _ _ => by
          simp only [Expressions.interpret, List.map_cons, List.headD_cons, tag]
          exact congrArg VLean.Expr.natLit (natAt_reads replay opened (of_decide_eq_true value))⟩,
          trivial, fun _ => rfl⟩

end
end VLean.EndToEnd.ReservedPoints
