import Proof.EndToEnd.Selection.Nested.Walk.Terms

/-! The recursor types and rules generated for a nested block only use names
of the generator's input: its parameters, its classes with their formers, its
constructors and the recursors called by the rules. A class index past the
classes reads the default major, whose inductive is anonymous. The recursor
type and the motives therefore take a bound on the index. All other default
reads are bound variables or carry no name. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested

/-- The input of the generator is selected. The prefix is an output of the
generator at an empty prefix, see `GenFits.withPrefix`. -/
structure GenFits (Q : ConLeche.Name → Prop) (g : ConLeche.ClassGen) : Prop where
  params : ∀ x ∈ g.params, Fits Q x
  classes : ∀ M ∈ g.cls, Q M.ind ∧ ∀ x ∈ M.ds, Fits Q x
  formers : ∀ t ∈ g.formerTys, Fits Q t
  ctors : ∀ c, ∀ x ∈ g.ctors.getD c [], Q x.cv.name ∧ Fits Q x.tyD ∧ Fits Q x.tyN
  pre : ∀ x ∈ g.pre, Fits Q x

variable {Q : ConLeche.Name → Prop} {g : ConLeche.ClassGen}

namespace Generated

variable {e : ConLeche.Expr} {xs ys : List ConLeche.Expr}

/-! ## Reads and telescopes -/

theorem getD_fits (all : ∀ x ∈ xs, Fits Q x) (i : Nat) : Fits Q (xs.getD i default) := by
  rw [List.getD_eq_getElem?_getD]
  cases eq : xs[i]? with
  | none => exact trivial
  | some x => exact all x (List.mem_of_getElem? eq)

theorem binder_fits (h : Fits Q e) : Fits Q e.fvarTypeD := by
  cases e <;> exact h

theorem binders_fit (all : ∀ x ∈ xs, Fits Q x) : ∀ x ∈ xs.map g.binder, Fits Q x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact binder_fits (all y hy)

theorem append_fit (left : ∀ x ∈ xs, Fits Q x) (right : ∀ x ∈ ys, Fits Q x) :
    ∀ x ∈ xs ++ ys, Fits Q x :=
  fun x hx => (List.mem_append.mp hx).elim (left x) (right x)

theorem single_fits (h : Fits Q e) : ∀ x ∈ [e], Fits Q x :=
  fun _ hx => List.mem_singleton.mp hx ▸ h

theorem lams_fit {d : Nat} (all : ∀ x ∈ xs, Fits Q x) (h : Fits Q e) :
    Fits Q (ConLeche.closeLams xs d e) := by
  induction xs generalizing d with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp all
    exact ⟨hx, (ih hs).abs⟩

/-- The domains of a telescope instantiated at selected terms. -/
theorem doms_fit (all : ∀ x ∈ xs, Fits Q x) (h : Fits Q e)
    (run : ConLeche.targetPiDomsWith xs e = some ys) : ∀ y ∈ ys, Fits Q y := by
  induction xs generalizing e ys with
  | nil => cases run; exact fun _ hy => nomatch hy
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp all
    cases e with
    | forallE dom body =>
      obtain ⟨zs, rest, rfl⟩ := Option.map_eq_some_iff.mp run
      exact List.forall_mem_cons.mpr ⟨h.1, ih hs (h.2.inst hx) rest⟩
    | _ => cases run

theorem mapM_all {α β : Type} {f : α → Option β} {P : β → Prop} :
    ∀ {as : List α} {bs : List β}, (∀ a ∈ as, ∀ b, f a = some b → P b) →
      as.mapM f = some bs → ∀ b ∈ bs, P b
  | [], bs, _, run => by cases run; exact fun _ hb => nomatch hb
  | a :: as, bs, h, run => by
    rw [List.mapM_cons] at run
    obtain ⟨b, hb, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rest, more, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    exact List.forall_mem_cons.mpr ⟨h a (List.mem_cons_self ..) b hb,
      mapM_all (fun x hx => h x (List.mem_cons_of_mem _ hx)) more⟩

theorem filterMapM_all {α β : Type} {f : α → Option (Option β)} {P : β → Prop} :
    ∀ {as : List α} {bs : List β}, (∀ a ∈ as, ∀ b, f a = some (some b) → P b) →
      as.filterMapM f = some bs → ∀ b ∈ bs, P b
  | [], bs, _, run => by
    rw [List.filterMapM_nil] at run
    cases run
    exact fun _ hb => nomatch hb
  | a :: as, bs, h, run => by
    rw [List.filterMapM_cons] at run
    obtain ⟨o, ho, run⟩ := Option.bind_eq_some_iff.mp run
    have tail := fun x hx => h x (List.mem_cons_of_mem a hx)
    cases o with
    | none => exact filterMapM_all tail run
    | some b =>
      obtain ⟨rest, more, run⟩ := Option.bind_eq_some_iff.mp run
      cases run
      exact List.forall_mem_cons.mpr
        ⟨h a (List.mem_cons_self ..) b ho, filterMapM_all tail more⟩

/-! ## The parts of the generator -/

theorem slotVar_fits (s : Nat) : Fits Q (g.slotVar s) := trivial

theorem motVar_fits (c : Nat) : Fits Q (g.motVar c) := trivial

/-- The parameters read at any class index fit: the default has none. -/
theorem args_fit (h : GenFits Q g) (c : Nat) : ∀ x ∈ (g.cls.getD c default).ds, Fits Q x := by
  rw [List.getD_eq_getElem?_getD]
  cases eq : g.cls[c]? with
  | none => exact fun _ hx => nomatch hx
  | some M => exact (h.classes M (List.mem_of_getElem? eq)).2

theorem openMajor_fits (h : GenFits Q g) {c d : Nat} (inside : c < g.cls.length)
    {ifs : List ConLeche.Expr} {maj : ConLeche.Expr} (run : g.major c d = some (ifs, maj)) :
    (∀ x ∈ ifs, Fits Q x) ∧ Fits Q maj := by
  obtain ⟨ty, inst, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨is, body⟩, opened, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  have former := Walk.pis_fit (args_fit h c) (getD_fits h.formers c) inst
  have vars := (former.openPis opened).1
  refine ⟨vars, Walk.apps_fit ?_ (append_fit (args_fit h c) vars)⟩
  change Q (g.cls.getD c default).ind
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
  exact (h.classes _ (List.getElem_mem inside)).1

theorem motiveTy_fits (h : GenFits Q g) {c d : Nat} (inside : c < g.cls.length)
    (run : g.motiveTy c d = some e) : Fits Q e := by
  obtain ⟨⟨ifs, maj⟩, major, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  obtain ⟨vars, dom⟩ := openMajor_fits h inside major
  exact Walk.close_fits (binders_fit (g := g) vars) ⟨dom, trivial⟩

theorem ihParts_fit {t tele d : Nat} {w : ConLeche.Expr} (h : Fits Q w)
    (run : g.ihParts t tele w d = some (xs, ys)) :
    (∀ x ∈ xs, Fits Q x) ∧ ∀ y ∈ ys, Fits Q y := by
  obtain ⟨⟨vars, leaf⟩, opened, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  obtain ⟨hv, hl⟩ := h.openPis opened
  exact ⟨hv, fun y hy => Walk.args_fit hl y (List.mem_of_mem_drop hy)⟩

theorem minorTy_fits (h : GenFits Q g) {c d : Nat} {x : ConLeche.ClassCtor}
    (ctor : x ∈ g.ctors.getD c []) (run : g.minorTy c x d = some e) : Fits Q e := by
  obtain ⟨name, declared, walked⟩ := h.ctors c x ctor
  obtain ⟨⟨fvs, res⟩, opened, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ws, doms, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ihs, hyps, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  obtain ⟨vars, result⟩ := declared.openPis opened
  have domFits := doms_fit vars walked doms
  have hypFits : ∀ y ∈ ihs, Fits Q y := by
    refine mapM_all (fun l _ y eq => ?_) hyps
    obtain ⟨⟨as, idx⟩, parts, eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    obtain ⟨tele, indices⟩ := ihParts_fit (getD_fits domFits _) parts
    exact Walk.close_fits (binders_fit tele) (Walk.apps_fit (motVar_fits _)
      (append_fit indices (single_fits (Walk.apps_fit (getD_fits vars _) tele))))
  refine Walk.close_fits (append_fit (binders_fit vars) hypFits)
    (Walk.apps_fit (motVar_fits _) (append_fit
      (fun y hy => Walk.args_fit result y (List.mem_of_mem_drop hy)) (single_fits ?_)))
  exact Walk.apps_fit name (append_fit (args_fit h c) vars)

/-! ## The prefix -/

/-- The motives of a prefix, as the generator recognizes them. -/
def isMotive : ConLeche.ClassSlot → Bool
  | .motive _ => true
  | .minor .. => false

theorem classes_length (slots : List ConLeche.ClassSlot) (recCls : List Nat) :
    (ConLeche.ClassRead.classes ⟨slots, recCls⟩).length = slots.countP isMotive := by
  induction slots with
  | nil => rfl
  | cons s slots ih =>
    cases s with
    | motive k => rw [List.countP_cons_of_pos rfl, ← ih]; rfl
    | minor => rw [List.countP_cons_of_neg (by simp [isMotive]), ← ih]; rfl

theorem countP_range {α : Type} (p : α → Bool) (xs : List α) (d : α) :
    ∀ n ≤ xs.length, ((List.range n).filter fun i => p (xs.getD i d)).length =
      (xs.take n).countP p := by
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro le
    rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
      List.take_succ_eq_append_getElem (by omega), List.countP_append]
    have read : xs.getD n d = xs[n] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    cases eq : p xs[n] <;> simp only [List.filter_cons, read, eq] <;> simp [eq]

/-- The ordinal of a motive is below the number of motives. -/
theorem ordinal_lt {slots : List ConLeche.ClassSlot} {s : Nat} {key : ConLeche.ClassKey}
    (inside : s < slots.length) (motive : slots.getD s default = .motive key) :
    ((List.range s).filter fun i =>
      match slots.getD i default with | .motive _ => true | _ => false).length <
      (ConLeche.ClassRead.classes ⟨slots, []⟩).length := by
  have same : (fun i => match slots.getD i default with | .motive _ => true | _ => false) =
      fun i => isMotive (slots.getD i default) := by
    funext i
    cases slots.getD i default <;> rfl
  rw [same, countP_range isMotive slots default s (by omega), classes_length]
  have step := countP_range isMotive slots default (s + 1) (by omega)
  rw [List.range_succ, List.filter_append, List.length_append,
    countP_range isMotive slots default s (by omega)] at step
  have total := List.countP_append (p := isMotive) (l₁ := slots.take (s + 1))
    (l₂ := slots.drop (s + 1))
  rw [List.take_append_drop] at total
  simp only [List.filter_cons, motive, isMotive, List.filter_nil, ite_true, List.length_cons,
    List.length_nil] at step
  omega

end Generated

open Generated

/-- **The generated prefix is selected**: the parameters, the motives and
the minor premises. Every motive needs its class. -/
theorem generated_prefix_fits {pre : List ConLeche.Expr} (h : GenFits Q g)
    (motives : (ConLeche.ClassRead.classes ⟨g.slots, []⟩).length ≤ g.cls.length)
    (run : g.prefixBinders = some pre) : ∀ x ∈ pre, Fits Q x := by
  obtain ⟨slots, all, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  refine append_fit (binders_fit h.params) (mapM_all (fun s mem x eq => ?_) all)
  dsimp only at eq
  split at eq
  · next key slot =>
    exact motiveTy_fits h
      (Nat.lt_of_lt_of_le (ordinal_lt (List.mem_range.mp mem) slot) motives) eq
  · obtain ⟨y, found, eq⟩ := Option.bind_eq_some_iff.mp eq
    exact minorTy_fits h (List.mem_of_find?_eq_some found) eq

/-- The generator input completed by its prefix, as the checker builds it. -/
theorem GenFits.withPrefix {pre : List ConLeche.Expr} (h : GenFits Q g)
    (motives : (ConLeche.ClassRead.classes ⟨g.slots, []⟩).length ≤ g.cls.length)
    (run : g.prefixBinders = some pre) : GenFits Q { g with pre := pre } :=
  ⟨h.params, h.classes, h.formers, h.ctors, generated_prefix_fits h motives run⟩

/-- **A generated recursor type is selected**, at a class of the block. -/
theorem generated_rec_fits {c : Nat} {t : ConLeche.Expr} (h : GenFits Q g)
    (inside : c < g.cls.length) (run : ConLeche.classGenRecTy g c = some t) : Fits Q t := by
  obtain ⟨⟨ifs, maj⟩, major, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  obtain ⟨vars, dom⟩ := openMajor_fits h inside major
  exact Walk.close_fits (append_fit (append_fit h.pre (binders_fit vars)) (single_fits dom))
    (Walk.apps_fit (motVar_fits c) (append_fit vars (single_fits (e := .fvar _ maj) dom)))

/-- **A generated rule is selected**, when the recursors it calls are. -/
theorem generated_rule_fits {c : Nat} {recOf : Nat → Option ConLeche.Name}
    {us : List ConLeche.Level} {x : ConLeche.ClassCtor} {e : ConLeche.Expr} (h : GenFits Q g)
    (ctor : x ∈ g.ctors.getD c []) (calls : ∀ i r, recOf i = some r → Q r)
    (run : ConLeche.classGenRule g recOf us c x = some e) : Fits Q e := by
  obtain ⟨-, declared, walked⟩ := h.ctors c x ctor
  obtain ⟨⟨s, slot⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨fvs, res⟩, opened, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ws, doms, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ihs, hyps, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  have vars := (declared.openPis opened).1
  have domFits := doms_fit vars walked doms
  have hypFits : ∀ y ∈ ihs, Fits Q y := by
    refine filterMapM_all (fun i _ y eq => ?_) hyps
    split at eq
    · cases eq
    · obtain ⟨⟨as, idx⟩, parts, eq⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨r, called, eq⟩ := Option.bind_eq_some_iff.mp eq
      cases eq
      obtain ⟨tele, indices⟩ := ihParts_fit (getD_fits domFits _) parts
      refine lams_fit (binders_fit tele) (Walk.apps_fit (calls _ r called)
        (append_fit (append_fit (fun z hz => ?_) indices)
          (single_fits (Walk.apps_fit (getD_fits vars _) tele))))
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz
      split
      · exact getD_fits h.params j
      · exact slotVar_fits _
  exact lams_fit (append_fit h.pre (binders_fit vars))
    (Walk.apps_fit (slotVar_fits s) (append_fit vars hypFits))

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.generated_prefix_fits
#print axioms VLean.EndToEnd.Selection.Nested.generated_rec_fits
#print axioms VLean.EndToEnd.Selection.Nested.generated_rule_fits
