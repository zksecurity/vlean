import Proof.J0.Reference.Join

set_option autoImplicit false
namespace VLean.J0

variable {log : Log}

/-! ## Binding from the transcript -/

/-- Blocks absorbed from zero, last block first. -/
inductive Chain (log : Log) : List Digest → Digest → Prop where
  | start : Chain log [] zero
  | absorb {blocks : List Digest} {state block out : Digest} :
      Chain log blocks state → ⟨state, block, out⟩ ∈ log → Chain log (block :: blocks) out

theorem Absorb.chain {state : Digest} {blocks : List Digest} {out : Digest}
    (h : Absorb log state blocks out) {prior : List Digest} (c : Chain log prior state) :
    Chain log (blocks.reverse ++ prior) out := by
  induction h generalizing prior with
  | done => simpa using c
  | step call _ ih => simpa using ih (c.absorb call)

theorem same_inputs (good : ¬ Bad log) {a b a' b' out : Digest}
    (h : ⟨a, b, out⟩ ∈ log) (h' : ⟨a', b', out⟩ ∈ log) : a = a' ∧ b = b' := by
  by_cases ha : a = a'
  · by_cases hb : b = b'
    · exact ⟨ha, hb⟩
    · exact (good (.inr ⟨_, h, _, h', rfl, .inr hb⟩)).elim
  · exact (good (.inr ⟨_, h, _, h', rfl, .inl ha⟩)).elim

theorem Chain.unique (good : ¬ Bad log) {xs ys : List Digest} {d : Digest}
    (a : Chain log xs d) (b : Chain log ys d) : xs = ys := by
  induction a generalizing ys with
  | start =>
    cases b with
    | start => rfl
    | absorb _ call => exact (good (.inl ⟨_, call, rfl⟩)).elim
  | absorb _ call ih =>
    cases b with
    | start => exact (good (.inl ⟨_, call, rfl⟩)).elim
    | absorb tail call' =>
      obtain ⟨rfl, rfl⟩ := same_inputs good call call'
      rw [ih tail]

theorem Hash.unique (good : ¬ Bad log) {t t' : Fin 2013265921} {p p' : List Digest}
    {out : Digest} (h : Hash log t p out) (h' : Hash log t' p' out) : t = t' ∧ p = p' := by
  have e := congrArg List.reverse
    (Chain.unique good (Absorb.chain h Chain.start) (Absorb.chain h' Chain.start))
  simp only [List.reverse_cons, List.append_nil, List.reverse_append, List.reverse_reverse] at e
  obtain ⟨hh, rfl⟩ := List.cons.inj e
  exact ⟨(List.cons.inj hh).1, rfl⟩

variable {c c' x y x' y' r out : Digest}

theorem Leaf.inj (good : ¬ Bad log) (a : Leaf log c out) (b : Leaf log c' out) : c = c' := by
  have := (Hash.unique good a b).2
  simpa using this

theorem Node.inj (good : ¬ Bad log) (a : Node log x y out) (b : Node log x' y' out) :
    x = x' ∧ y = y' := by
  have := (Hash.unique good a b).2
  simpa using this

theorem Leaf.not_node (good : ¬ Bad log) (a : Leaf log c out) (b : Node log x y out) : False := by
  have := (Hash.unique good a b).1
  exact absurd this (by decide)

theorem Empty.not_leaf (good : ¬ Bad log) (a : Empty log out) (b : Leaf log c out) : False := by
  have := (Hash.unique good a b).1
  exact absurd this (by decide)

theorem Empty.not_node (good : ¬ Bad log) (a : Empty log out) (b : Node log x y out) : False := by
  have := (Hash.unique good a b).1
  exact absurd this (by decide)

/-! ## Openings -/

theorem Fold.trans {a b root : Digest} {p q : Path} (f : Fold log a p b) (g : Fold log b q root) :
    Fold log a (p ++ q) root := by
  induction f with
  | done => exact g
  | left n _ ih => exact .left n (ih g)
  | right n _ ih => exact .right n (ih g)

theorem Fold.under {path : Path} (f : Fold log x path r) (u : Under log c x) : Under log c r :=
  let ⟨leaf, p, hl, hf⟩ := u
  ⟨leaf, p ++ path, hl, hf.trans f⟩

theorem Under.left (n : Node log x y r) (u : Under log c x) : Under log c r :=
  Fold.under (.left n .done) u

theorem Under.right (n : Node log x y r) (u : Under log c y) : Under log c r :=
  Fold.under (.right n .done) u

/-- `Under` by its last step. -/
inductive Within (log : Log) (core : Digest) : Digest → Prop where
  | leaf {r : Digest} : Leaf log core r → Within log core r
  | left {x y r : Digest} : Node log x y r → Within log core x → Within log core r
  | right {x y r : Digest} : Node log x y r → Within log core y → Within log core r

theorem Fold.within {path : Path} (f : Fold log x path r) (w : Within log c x) :
    Within log c r := by
  induction f with
  | done => exact w
  | left n _ ih => exact ih (.left n w)
  | right n _ ih => exact ih (.right n w)

theorem Within.under (w : Within log c r) : Under log c r := by
  induction w with
  | leaf l => exact ⟨_, [], l, .done⟩
  | left n _ ih => exact ih.left n
  | right n _ ih => exact ih.right n

theorem under_iff_within : Under log c r ↔ Within log c r :=
  ⟨fun ⟨_, _, l, f⟩ => f.within (.leaf l), Within.under⟩

/-! ## Preservation -/

variable {valid : Digest → Prop}

theorem good_empty (good : ¬ Bad log) (e : Empty log r) : Good log valid r := by
  intro _ u
  cases under_iff_within.mp u with
  | leaf l => exact (e.not_leaf good l).elim
  | left n _ | right n _ => exact (e.not_node good n).elim

theorem good_node (good : ¬ Bad log) (n : Node log x y r) :
    Good log valid r ↔ Good log valid x ∧ Good log valid y := by
  constructor
  · intro h
    exact ⟨fun _ u => h _ (u.left n), fun _ u => h _ (u.right n)⟩
  · rintro ⟨hx, hy⟩ _ u
    cases under_iff_within.mp u with
    | leaf l => exact (l.not_node good n).elim
    | left m w =>
      obtain ⟨rfl, rfl⟩ := Node.inj good n m
      exact hx _ w.under
    | right m w =>
      obtain ⟨rfl, rfl⟩ := Node.inj good n m
      exact hy _ w.under

/-- Replace along one path: the folds share every direction and sibling. -/
theorem good_replace (good : ¬ Bad log) {a b d f : Digest} {path : Path}
    (old : Fold log a path d) (new : Fold log b path f)
    (step : Good log valid a → Good log valid b) : Good log valid d → Good log valid f := by
  induction old generalizing b with
  | done => cases new; exact step
  | left n _ ih =>
    cases new with
    | left m rest =>
      refine ih rest fun h => ?_
      obtain ⟨ha, hs⟩ := (good_node good n).mp h
      exact (good_node good m).mpr ⟨step ha, hs⟩
  | right n _ ih =>
    cases new with
    | right m rest =>
      refine ih rest fun h => ?_
      obtain ⟨hs, ha⟩ := (good_node good n).mp h
      exact (good_node good m).mpr ⟨hs, step ha⟩

theorem Rearrange.good (good : ¬ Bad log) {source root : Digest}
    (items : Rearrange log source root) (h : Good log valid source) : Good log valid root := by
  induction items with
  | empty e => exact good_empty good e
  | opened f => exact fun _ u => h _ (f.under u)
  | node _ _ n ih jh => exact (good_node good n).mpr ⟨ih, jh⟩

/-- Good preservation for one join node: if every verified child's
statement holds in the transcript, so does the output. -/
theorem ValidJoin.holds (good : ¬ Bad log) {children : List Roots} {out : Roots}
    (join : ValidJoin log children out) (child : ∀ c ∈ children, Holds log valid c) :
    Holds log valid out := by
  cases join with
  | replace old new => exact good_replace good old new (child _ (by simp))
  | replace2 old new =>
    exact fun h => good_replace good old new (child _ (by simp)) (child _ (by simp) h)
  | rearrange items => exact fun h => items.good good (child _ (by simp) h)

/-- A statement from `E` puts only valid cores under its after root. -/
theorem Holds.good_after (good : ¬ Bad log) {roots : Roots} (h : Holds log valid roots)
    (e : Empty log roots.before) : Good log valid roots.after :=
  h (good_empty good e)

/-! ## Circuit-shaped constructors

The AIRs hash from the setup constants. Given the setup hash facts, their
two-call levels and constants are the logged objects above. -/

variable {setup : Setup}

theorem Setup.Logged.node (s : setup.Logged log) {m : Digest}
    (first : ⟨setup.node, x, m⟩ ∈ log) (second : ⟨m, y, out⟩ ∈ log) : Node log x y out :=
  .step s.1 (.step first (.step second .done))

theorem Setup.Logged.empty (s : setup.Logged log) : Empty log setup.empty :=
  .step s.2 .done

/-- One level of AIRs 42 and 43: `dir` selects the ordered children, then
`mid = P(H(83), left)` and `out = P(mid, right)`. -/
def Level (setup : Setup) (log : Log) (x : Digest) (step : Step) (out : Digest) : Prop :=
  ∃ mid, ⟨setup.node, if step.dir then step.sibling else x, mid⟩ ∈ log ∧
    ⟨mid, if step.dir then x else step.sibling, out⟩ ∈ log

/-- Build a fold from the terminal row upwards, one circuit level at a time. -/
theorem Setup.Logged.fold_cons (s : setup.Logged log) {step : Step} {parent root : Digest}
    {path : Path} (level : Level setup log x step parent) (rest : Fold log parent path root) :
    Fold log x (step :: path) root := by
  obtain ⟨dir, sibling⟩ := step
  obtain ⟨_, first, second⟩ := level
  cases dir with
  | false => exact .left (s.node first second) rest
  | true => exact .right (s.node first second) rest

/-- An AIR 44 empty item: the row's digest equals the setup constant `E`. -/
theorem Setup.Logged.item_empty (s : setup.Logged log) {source : Digest} :
    Rearrange log source setup.empty :=
  .empty s.empty

/-- An AIR 44 branch row with its two lookups. -/
theorem Setup.Logged.item_node (s : setup.Logged log) {source m : Digest}
    (left : Rearrange log source x) (right : Rearrange log source y)
    (first : ⟨setup.node, x, m⟩ ∈ log) (second : ⟨m, y, out⟩ ∈ log) :
    Rearrange log source out :=
  .node left right (s.node first second)

end VLean.J0
