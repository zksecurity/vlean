import Proof.EndToEnd.Readback.Reserved.Catalog.Read.Check
import Proof.K.Slot.CtorPositions

/-! Compare one run of the encoder with nodes of the generated setup.

The checks in this file follow the setup from a node and compare each header
with the header that the encoder writes. A run of the encoder whose hashes are
in the log then gives the digest of that node, because a functional log gives
equal inputs the same digest. The checks use the level parameters of a pinned
record. The run can use any other distinct names for them, because a level
parameter is hashed by its position. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Basis
open Swirl Encoder
open J0.Encoding (unpack)
open K.Slot.CtorPositions (absorb_functional)
open ReservedNames.Catalog.Read (Next inputs word generated inputs_absorbed word_eq)
open private limbs packed chunks codePoints from Proof.EndToEnd.Encoder.Term
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

/-- The arguments of a setup node whose header has this tag and these fields. -/
def args (next : Next) (tag : Nat) (fields : List Nat) (n : Nat) : Option (List Nat) :=
  match inputs next n with
  | some (header :: nodes) =>
    if word header = some (unpack (limbs (tag :: fields))) then some nodes else none
  | _ => none

/-- Only names whose components have at most six characters occur here, so no
component needs a trailing block. -/
def nameOk (next : Next) : ConLeche.Name → Nat → Bool
  | .anonymous, n => decide (args next 32 [] n = some [])
  | .str p s, n =>
    decide ((codePoints s).length ≤ 6) &&
    match args next 33 ((codePoints s).length :: (codePoints s).take 6) n with
    | some [m] => nameOk next p m
    | _ => false
  | .num _ _, _ => false

def levelOk (next : Next) (ps : List ConLeche.Name) : ConLeche.Level → Nat → Bool
  | .zero, n => decide (args next 1 [] n = some [])
  | .succ u, n =>
    match args next 2 [] n with
    | some [m] => levelOk next ps u m
    | _ => false
  | .max u v, n =>
    match args next 3 [] n with
    | some [m, k] => levelOk next ps u m && levelOk next ps v k
    | _ => false
  | .imax u v, n =>
    match args next 4 [] n with
    | some [m, k] => levelOk next ps u m && levelOk next ps v k
    | _ => false
  | .param p, n =>
    match ps.idxOf? p with
    | some i => decide (args next 5 [i] n = some [])
    | none => false

def allOk {α : Type} (ok : α → Nat → Bool) : List α → List Nat → Bool
  | [], [] => true
  | x :: xs, n :: ns => ok x n && allOk ok xs ns
  | _, _ => false

def levelsOk (next : Next) (ps : List ConLeche.Name) (us : List ConLeche.Level) (n : Nat) : Bool :=
  match args next 6 [us.length] n with
  | some nodes => allOk (levelOk next ps) us nodes
  | none => false

/-- `table` has the setup nodes of the addresses, and `own` has the positions
of the members of the block, as in `TermMode`. -/
def exprOk (next : Next) (table : List (ConLeche.Name × Nat))
    (own : List (ConLeche.Name × (Nat × Nat))) (ps : List ConLeche.Name) :
    ConLeche.Expr → Nat → Bool
  | .bvar i, n => decide (args next 16 [i] n = some [])
  | .sort u, n =>
    match args next 17 [] n with
    | some [m] => levelOk next ps u m
    | _ => false
  | .const c us, n =>
    match own.lookup c with
    | some (i, _) =>
      match args next 26 [i] n with
      | some [m] => levelsOk next ps us m
      | _ => false
    | none =>
      match args next 18 [] n with
      | some [a, m] => decide (table.lookup c = some a) && levelsOk next ps us m
      | _ => false
  | .app a b, n =>
    match args next 19 [] n with
    | some [m, k] => exprOk next table own ps a m && exprOk next table own ps b k
    | _ => false
  | .lam a b, n =>
    match args next 20 [] n with
    | some [m, k] => exprOk next table own ps a m && exprOk next table own ps b k
    | _ => false
  | .forallE a b, n =>
    match args next 21 [] n with
    | some [m, k] => exprOk next table own ps a m && exprOk next table own ps b k
    | _ => false
  | _, _ => false

/-- The digest at a position of the schedule is the digest of a setup node. -/
def At (arena : Nat → Vector F 8) (ds : Array Digest) (i : Ref) (n : Nat) : Prop :=
  digestAt ds i = (arena n).toList

/-- The addresses that the encoder uses are the listed setup nodes. -/
def Knows (arena : Nat → Vector F 8) (ds : Array Digest) (addresses : Addresses)
    (table : List (ConLeche.Name × Nat)) : Prop :=
  ∀ {c a n}, addresses.lookup c = some a → table.lookup c = some n → At arena ds a.digest n

/-- The replay of the setup and the run of the encoder share one functional log. -/
structure Shared (arena : Nat → Vector F 8) (params : Array F) (log : J0.Log) : Prop where
  replay : K.ExportCore.SetupReplay arena params log
  functional : J0.Functional log

/-- Every logged run of a part of the encoder starts from a logged schedule,
and its output has a property. -/
structure Yields {β : Type} (log : J0.Log) (ds : Array Digest) (x : Build β) (post : β → Prop) :
    Prop where
  holds : ∀ {s f out}, x.run s = some (out, f) → Logged log ds f → Logged log ds s ∧ post out

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ds : Array Digest}
  {table : List (ConLeche.Name × Nat)} {ps qs : List ConLeche.Name}

theorem object_node (shared : Shared arena params log) (tag : Nat) (fields refs : List Nat) :
    Yields log ds (object tag fields refs) fun i => ∀ {n nodes},
      args generated tag fields n = some nodes → List.Forall₂ (At arena ds) refs nodes →
        At arena ds i n := by
  constructor
  intro s f i built h
  obtain ⟨before, opened⟩ := h.object built
  refine ⟨before, fun {n nodes} found same => ?_⟩
  unfold args at found
  split at found
  · rename_i header rest hit
    split at found
    · rename_i head
      obtain rfl := Option.some.inj found
      have node := inputs_absorbed shared.replay hit
      rw [List.map_cons, word_eq shared.replay head] at node
      have eq : refs.map (digestAt ds) = rest.map fun i => (arena i).toList := by
        clear found hit node opened built
        induction same with
        | nil => rfl
        | cons first _ ih => rw [List.map_cons, List.map_cons, ih,
          show digestAt ds _ = _ from first]
      rw [eq] at opened
      exact absorb_functional shared.functional opened node
    · cases found
  · cases found

theorem Yields.pure {β : Type} {out : β} {post : β → Prop} (h : post out) :
    Yields log ds (Pure.pure out) post := by
  constructor
  intro s f y built logged
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj built)
  exact ⟨logged, h⟩

theorem Yields.mono {β : Type} {x : Build β} {post weak : β → Prop} (h : Yields log ds x post)
    (imp : ∀ y, post y → weak y) : Yields log ds x weak :=
  ⟨fun built logged => ⟨(h.holds built logged).1, imp _ (h.holds built logged).2⟩⟩

/-- The rest of a program can use the property of its first part, but it must
start from a logged schedule without it. -/
theorem Yields.bind {α β : Type} {x : Build α} {g : α → Build β} {post : α → Prop}
    {last : β → Prop} (first : Yields log ds x post)
    (rest : ∀ a, Yields log ds (g a) fun b => post a → last b) :
    Yields log ds (x >>= g) last := by
  constructor
  intro s f out built logged
  obtain ⟨a, mid, one, two⟩ := build_bind_iff.mp built
  obtain ⟨before, next⟩ := (rest a).holds two logged
  obtain ⟨start, have_⟩ := first.holds one before
  exact ⟨start, next have_⟩

theorem Yields.require (b : Bool) : Yields log ds (require b) fun _ => b = true := by
  constructor
  intro s f out built logged
  obtain ⟨ok, rfl⟩ := built_require built
  exact ⟨logged, ok⟩

theorem Yields.option {α : Type} (x : Option α) :
    Yields log ds (Encoder.liftOption x) fun a => x = some a := by
  constructor
  intro s f out built logged
  obtain ⟨ok, rfl⟩ := built_option built
  exact ⟨logged, ok⟩

theorem Yields.mapM {α β γ : Type} {g : α → Build β} {post : β → γ → Prop} {xs : List α}
    {ys : List γ} (each : List.Forall₂ (fun x y => Yields log ds (g x) (post · y)) xs ys) :
    Yields log ds (xs.mapM g) fun out => List.Forall₂ post out ys := by
  induction each with
  | nil => rw [List.mapM_nil]; exact .pure .nil
  | cons first _ ih =>
    rw [List.mapM_cons]
    exact .bind first fun _ => .bind ih fun _ => .pure fun more one => .cons one more

theorem name_node (shared : Shared arena params log) (name : ConLeche.Name) :
    Yields log ds (nameHash name) fun i => ∀ {n}, nameOk generated name n = true →
      At arena ds i n := by
  induction name with
  | anonymous =>
    refine (object_node shared 32 [] []).mono fun _ h {n} ok => ?_
    exact h (of_decide_eq_true ok) .nil
  | num p k ih =>
    constructor
    intro s f i built h
    rw [nameHash] at built
    obtain ⟨parent, _, first, last⟩ := build_bind_iff.mp built
    obtain ⟨before, _⟩ := Logged.emit last h
    exact ⟨(ih.holds first before).1, fun ok => by cases ok⟩
  | str p s ih =>
    constructor
    intro start f i built h
    rw [nameHash] at built
    obtain ⟨parent, mid, first, last⟩ := build_bind_iff.mp built
    obtain ⟨before, _⟩ := Logged.emit last h
    obtain ⟨begun, named⟩ := ih.holds first before
    refine ⟨begun, fun {n} ok => ?_⟩
    rw [nameOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨short, ok⟩ := ok
    have as_object : packed 33 (codePoints s) [parent] =
        object 33 ((codePoints s).length :: (codePoints s).take 6) [parent] := by
      unfold packed
      rw [List.drop_eq_nil_of_le short]
      rfl
    rw [as_object] at last
    split at ok
    · rename_i m found
      exact ((object_node shared _ _ _).holds last h).2 found (.cons (named ok) .nil)
    · cases ok

theorem allOk_forall {α : Type} {ok : α → Nat → Bool} {xs : List α} {ns : List Nat}
    (h : allOk ok xs ns = true) : List.Forall₂ (fun x n => ok x n = true) xs ns := by
  induction xs generalizing ns with
  | nil => cases ns with
    | nil => exact .nil
    | cons => cases h
  | cons x xs ih => cases ns with
    | nil => cases h
    | cons n ns =>
      rw [allOk, Bool.and_eq_true] at h
      exact .cons h.1 (ih h.2)

/-- A renamed level parameter has the position of the pinned one. -/
theorem renamed_index (nodup : qs.Nodup) (size : qs.length = ps.length) {p : ConLeche.Name}
    {i : Nat} (found : ps.idxOf? p = some i) :
    ∃ q, ConLeche.Level.subst.go ps (qs.map .param) p = .param q ∧ qs.idxOf? q = some i := by
  induction ps generalizing qs i with
  | nil => cases found
  | cons k ps ih =>
    cases qs with
    | nil => cases size
    | cons q qs =>
      rw [List.idxOf?_cons] at found
      by_cases same : k = p
      · subst same
        rw [beq_self_eq_true, ite_eq_left rfl] at found
        obtain rfl := Option.some.inj found
        exact ⟨q, by simp [ConLeche.Level.subst.go], by simp [List.idxOf?_cons]⟩
      · rw [beq_eq_false_iff_ne.mpr same, ite_eq_right (by decide)] at found
        obtain ⟨j, hit, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
        obtain ⟨r, go, at_⟩ := ih nodup (Nat.succ.inj size) hit
        have mem : r ∈ qs := by
          by_contra absent
          rw [List.idxOf?_eq_none_iff.mpr absent] at at_
          cases at_
        have ne : q ≠ r := fun eq => fresh (eq ▸ mem)
        exact ⟨r, by simp [ConLeche.Level.subst.go, same, go], by simp [List.idxOf?_cons, ne, at_]⟩

theorem level_node (shared : Shared arena params log) (nodup : qs.Nodup)
    (size : qs.length = ps.length) (u : ConLeche.Level) :
    Yields log ds (levelHash qs (u.subst ps (qs.map .param))) fun i => ∀ {n},
      levelOk generated ps u n = true → At arena ds i n := by
  induction u with
  | zero =>
    refine (object_node shared 1 [] []).mono fun _ h {n} ok => ?_
    exact h (of_decide_eq_true ok) .nil
  | succ u ih =>
    refine .bind ih fun _ => (object_node shared 2 [] [_]).mono fun _ h first {n} ok => ?_
    rw [levelOk] at ok
    split at ok
    · rename_i found
      exact h found (.cons (first ok) .nil)
    · cases ok
  | max u v ih jh | imax u v ih jh =>
    refine .bind ih fun _ => .bind jh fun _ => (object_node shared _ [] [_, _]).mono
      fun _ h second first {n} ok => ?_
    rw [levelOk] at ok
    split at ok
    · rename_i found
      rw [Bool.and_eq_true] at ok
      exact h found (.cons (first ok.1) (.cons (second ok.2) .nil))
    · cases ok
  | param p =>
    change Yields log ds (levelHash qs (ConLeche.Level.subst.go ps (qs.map .param) p)) _
    cases found : ps.idxOf? p with
    | none =>
      have bad {n} : levelOk generated ps (.param p) n = false := by rw [levelOk, found]
      have ends (v : ConLeche.Level) : Yields log ds (levelHash qs v) fun _ => True := by
        induction v with
        | zero => exact (object_node shared 1 [] []).mono fun _ _ => trivial
        | succ _ ih => exact .bind ih fun _ => (object_node shared 2 [] _).mono fun _ _ _ => trivial
        | max _ _ ih jh | imax _ _ ih jh =>
          exact .bind ih fun _ => .bind jh fun _ =>
            (object_node shared _ [] _).mono fun _ _ _ _ => trivial
        | param q => exact .bind (.option _) fun _ =>
          (object_node shared 5 _ _).mono fun _ _ _ => trivial
      exact (ends _).mono fun _ _ {n} ok => by rw [bad] at ok; cases ok
    | some i =>
      obtain ⟨q, go, at_⟩ := renamed_index nodup size found
      rw [go]
      refine .bind (.option _) fun j => (object_node shared 5 [j] []).mono fun _ h hit {n} ok => ?_
      obtain rfl := Option.some.inj (hit.symm.trans at_)
      rw [levelOk, found] at ok
      exact h (of_decide_eq_true ok) .nil

theorem levels_node (shared : Shared arena params log) (nodup : qs.Nodup)
    (size : qs.length = ps.length) (us : List ConLeche.Level) :
    Yields log ds (levelList qs (us.map (ConLeche.Level.subst ps (qs.map .param)))) fun i => ∀ {n},
      levelsOk generated ps us n = true → At arena ds i n := by
  have all : Yields log ds
      ((us.map (ConLeche.Level.subst ps (qs.map .param))).mapM (levelHash qs))
      fun out => ∀ {ns}, allOk (levelOk generated ps) us ns = true →
        List.Forall₂ (At arena ds) out ns := by
    induction us with
    | nil =>
      rw [List.map_nil, List.mapM_nil]
      exact .pure fun {ns} ok => by cases ns with
        | nil => exact .nil
        | cons => cases ok
    | cons u us ih =>
      rw [List.map_cons, List.mapM_cons]
      refine .bind (level_node shared nodup size u) fun _ => .bind ih fun _ => .pure ?_
      intro more one ns ok
      cases ns with
      | nil => cases ok
      | cons n ns =>
        rw [allOk, Bool.and_eq_true] at ok
        exact .cons (one ok.1) (more ok.2)
  unfold levelList
  refine .bind all fun refs => (object_node shared 6 _ refs).mono fun _ h first {n} ok => ?_
  rw [levelsOk] at ok
  split at ok
  · rename_i nodes found
    rw [List.length_map] at h
    exact h found (first ok)
  · cases ok

theorem expr_node (shared : Shared arena params log) {mode : TermMode}
    (knows : Knows arena ds mode.addresses table) (nodup : qs.Nodup)
    (size : qs.length = ps.length) (e : ConLeche.Expr) (depth : Nat) :
    Yields log ds (exprHash mode qs depth (e.instantiateLevelParams ps (qs.map .param)))
      fun i => ∀ {n}, exprOk generated table mode.selfTypes ps e n = true → At arena ds i n := by
  induction e generalizing depth with
  | bvar i =>
    refine .bind (.require _) fun _ => (object_node shared 16 [i] []).mono fun _ h _ {n} ok => ?_
    exact h (of_decide_eq_true ok) .nil
  | fvar => exact ⟨fun built => by cases built⟩
  | sort u =>
    refine .bind (level_node shared nodup size u) fun _ => (object_node shared 17 [] [_]).mono
      fun _ h first {n} ok => ?_
    rw [exprOk] at ok
    split at ok
    · rename_i found
      exact h found (.cons (first ok) .nil)
    · cases ok
  | const c us =>
    refine .bind (levels_node shared nodup size us) fun levels => ?_
    cases own : mode.selfTypes.lookup c with
    | some entry =>
      obtain ⟨i, arity⟩ := entry
      refine .bind (.require _) fun _ => (object_node shared 26 [i] [levels]).mono
        fun _ h _ first {n} ok => ?_
      rw [exprOk, own] at ok
      dsimp only at ok
      split at ok
      · rename_i found
        exact h found (.cons (first ok) .nil)
      · cases ok
    | none =>
      refine .bind (.option _) fun a => .bind (.require _) fun _ =>
        (object_node shared 18 [] [a.digest, levels]).mono fun _ h _ hit first {n} ok => ?_
      rw [exprOk, own] at ok
      dsimp only at ok
      split at ok
      · rename_i found
        rw [Bool.and_eq_true, decide_eq_true_eq] at ok
        exact h found (.cons (knows hit ok.1) (.cons (first ok.2) .nil))
      · cases ok
  | app a b ih jh | lam a b ih jh | forallE a b ih jh =>
    refine .bind (ih _) fun _ => .bind (jh _) fun _ => (object_node shared _ [] [_, _]).mono
      fun _ h second first {n} ok => ?_
    rw [exprOk] at ok
    split at ok
    · rename_i found
      rw [Bool.and_eq_true] at ok
      exact h found (.cons (first ok.1) (.cons (second ok.2) .nil))
    · cases ok
  | letE t v b it iv ib =>
    exact .bind (it _) fun _ => .bind (iv _) fun _ => .bind (ib _) fun _ =>
      (object_node shared _ [] _).mono fun _ _ _ _ _ _ ok => by cases ok
  | proj c i e ih =>
    exact .bind (.require _) fun _ => .bind (.option _) fun _ => .bind (.option _) fun _ =>
      .bind (.require _) fun _ => .bind (ih _) fun _ =>
        (object_node shared _ _ _).mono fun _ _ _ _ _ _ _ _ ok => by cases ok
  | lit l =>
    cases l <;> exact ⟨fun built h => ⟨(Logged.emit built h).1, fun ok => by cases ok⟩⟩

end VLean.EndToEnd.Selection.Basis
