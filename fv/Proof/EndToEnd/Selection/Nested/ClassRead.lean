import Proof.EndToEnd.Selection.Nested.Context
import ConLeche.Verify.EnvBound

/-! The class reading of a nested block's recursors, in two views that agree
on the selected names. A class is read off a recursor's type, so its
inductive is selected and its parameters are again selected expressions.
The view is consulted only for the parameter count of such an inductive. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested

variable {Q : ConLeche.Name → Prop}

/-! ## Subterms and openings -/

private theorem classRead_inst {e x : ConLeche.Expr} (he : Fits Q e) (hx : Fits Q x) :
    ∀ d, Fits Q (e.instantiate1 x d) := by
  induction e with
  | bvar i =>
    intro d
    simp only [ConLeche.Expr.instantiate1]
    split
    · exact hx
    · split <;> trivial
  | fvar _ _ _ => exact fun _ => he
  | sort _ => exact fun _ => trivial
  | const _ _ => exact fun _ => he
  | lit _ => exact fun _ => he
  | app _ _ iha ihb => exact fun d => ⟨iha he.1 d, ihb he.2 d⟩
  | lam _ _ iha ihb => exact fun d => ⟨iha he.1 d, ihb he.2 (d + 1)⟩
  | forallE _ _ iha ihb => exact fun d => ⟨iha he.1 d, ihb he.2 (d + 1)⟩
  | letE _ _ _ iht ihv ihb =>
    exact fun d => ⟨iht he.1 d, ihv he.2.1 d, ihb he.2.2 (d + 1)⟩
  | proj _ _ _ ih => exact fun d => ih he d

/-- Opening leading binders at fresh variables keeps the domains, which
become the types of the variables, and the body. -/
theorem Fits.openPis {n d : Nat} {e b : ConLeche.Expr} {xs : List ConLeche.Expr}
    (h : Fits Q e) (run : ConLeche.openPisAtFvars n e d = some (xs, b)) :
    (∀ x ∈ xs, Fits Q x) ∧ Fits Q b := by
  induction n generalizing e d xs with
  | zero =>
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨fun _ hx => (nomatch hx), h⟩
  | succ n ih =>
    cases e with
    | forallE dom body =>
      simp only [ConLeche.openPisAtFvars] at run
      split at run
      next ys b' hr =>
        simp only [Option.some.injEq, Prod.mk.injEq] at run
        obtain ⟨rfl, rfl⟩ := run
        obtain ⟨hys, hb⟩ := ih (classRead_inst h.2 (x := .fvar d dom) h.1 0) hr
        exact ⟨List.forall_mem_cons.mpr ⟨h.1, hys⟩, hb⟩
      next => exact nomatch run
    | _ => simp [ConLeche.openPisAtFvars] at run

private theorem classRead_head {e : ConLeche.Expr} (h : Fits Q e) : Fits Q e.getAppFn := by
  induction e with
  | app _ _ iha _ => exact iha h.1
  | _ => exact h

private theorem classRead_args {e : ConLeche.Expr} (h : Fits Q e) :
    ∀ x ∈ e.getAppArgs, Fits Q x := by
  induction e with
  | app _ _ iha _ =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact iha h.1 x hx
    · exact List.mem_singleton.mp hx ▸ h.2
  | _ => exact fun _ hx => nomatch hx

private theorem classRead_binders {e : ConLeche.Expr} (h : Fits Q e) :
    ∀ x ∈ e.piBinders.1, Fits Q x := by
  induction e with
  | forallE _ _ _ ihb => exact List.forall_mem_cons.mpr ⟨h.1, ihb h.2⟩
  | _ => exact fun _ hx => nomatch hx

/-! ## The slots -/

/-- A motive's class is selected; a minor premise carries no class. -/
private def SlotFits (Q : ConLeche.Name → Prop) : ConLeche.ClassSlot → Prop
  | .motive key => Q key.ind ∧ ∀ x ∈ key.ds, Fits Q x
  | .minor .. => True

private theorem readMinor_minor {nP d : Nat} {motPos : List Nat} {dom : ConLeche.Expr}
    {slot : ConLeche.ClassSlot} (read : ConLeche.classReadMinor nP motPos d dom = some slot) :
    SlotFits Q slot := by
  simp only [ConLeche.classReadMinor, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
  obtain ⟨⟨fvs, concl⟩, -, read⟩ := read
  dsimp only at read
  split at read
  · obtain ⟨c, -, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨last, -, read⟩ := Option.bind_eq_some_iff.mp read
    split at read
    · cases read; trivial
    · exact nomatch read
  · exact nomatch read

/-- The slot a binder of the prefix reads. -/
private def slotAt (count : ConLeche.Name → Nat) (np : Nat) (motPos : List Nat) (d : Nat)
    (dom : ConLeche.Expr) : Option ConLeche.ClassSlot :=
  match dom.piResult with
  | .sort _ => dom.piBinders.1.getLast?.bind fun mdom =>
    match mdom.getAppFn with
    | .const I us => some (.motive ⟨I, us, mdom.getAppArgs.take (count I)⟩)
    | _ => none
  | _ => ConLeche.classReadMinor np motPos d dom

private theorem readSlots_succ (count : ConLeche.Name → Nat) (np n : Nat) (motPos : List Nat)
    (d : Nat) (dom body : ConLeche.Expr) :
    ConLeche.classReadSlots count np (n + 1) motPos d (.forallE dom body) =
      (slotAt count np motPos d dom).bind fun slot =>
        (ConLeche.classReadSlots count np n
          (match slot with | .motive _ => motPos ++ [d - np] | _ => motPos) (d + 1)
          (body.instantiate1 (.fvar d dom))).bind fun rest => some (slot :: rest) := by
  rw [ConLeche.classReadSlots]
  unfold slotAt
  cases dom.piResult with
  | sort =>
    cases hl : dom.piBinders.1.getLast? with
    | none => simp [hl]
    | some mdom => cases hf : mdom.getAppFn <;> simp [hl, hf]
  | _ => rfl

private theorem slotAt_both {count count' : ConLeche.Name → Nat}
    (same : ∀ I, Q I → count' I = count I) {np d : Nat} {motPos : List Nat}
    {dom : ConLeche.Expr} {slot : ConLeche.ClassSlot} (fits : Fits Q dom)
    (read : slotAt count np motPos d dom = some slot) :
    slotAt count' np motPos d dom = some slot ∧ SlotFits Q slot := by
  unfold slotAt at read ⊢
  split at read
  · obtain ⟨mdom, last, read⟩ := Option.bind_eq_some_iff.mp read
    have domFits := classRead_binders fits mdom (List.mem_of_getLast? last)
    have head := classRead_head domFits
    split at read
    next I us hf =>
      rw [hf] at head
      cases read
      refine ⟨Option.bind_eq_some_iff.mpr ⟨mdom, last, ?_⟩, head,
        fun x hx => classRead_args domFits x (List.mem_of_mem_take hx)⟩
      simp only [hf, same I head]
    next => exact nomatch read
  · exact ⟨read, readMinor_minor read⟩

/-- The slots read with one parameter count are the slots read with any
other that agrees on the selected names. -/
private theorem readSlots {count count' : ConLeche.Name → Nat}
    (same : ∀ I, Q I → count' I = count I) {np n d : Nat} {motPos : List Nat}
    {e : ConLeche.Expr} {slots : List ConLeche.ClassSlot} (fits : Fits Q e)
    (read : ConLeche.classReadSlots count np n motPos d e = some slots) :
    ConLeche.classReadSlots count' np n motPos d e = some slots ∧
      ∀ slot ∈ slots, SlotFits Q slot := by
  induction n generalizing motPos d e slots with
  | zero =>
    simp only [ConLeche.classReadSlots, Option.some.injEq] at read ⊢
    subst read
    exact ⟨rfl, fun _ h => nomatch h⟩
  | succ n ih =>
    cases e with
    | forallE dom body =>
      rw [readSlots_succ] at read ⊢
      obtain ⟨slot, first, read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨rest, more, eq⟩ := Option.bind_eq_some_iff.mp read
      cases eq
      obtain ⟨first', slotFits⟩ := slotAt_both same fits.1 first
      obtain ⟨more', restFits⟩ :=
        ih (classRead_inst fits.2 (x := .fvar d dom) fits.1 0) more
      rw [first', Option.bind_some, more']
      exact ⟨rfl, List.forall_mem_cons.mpr ⟨slotFits, restFits⟩⟩
    | _ => simp [ConLeche.classReadSlots] at read

/-! ## The reading -/

private theorem readBoth {count count' : ConLeche.Name → Nat}
    (same : ∀ I, Q I → count' I = count I) {nP : Nat} {recs : List ConLeche.RecShape}
    {rd : ConLeche.ClassRead} (read : ConLeche.classRead nP count recs = some rd)
    (fits : ∀ rc ∈ recs, Fits Q rc.cvR.type) :
    ConLeche.classRead nP count' recs = some rd ∧ ∀ slot ∈ rd.slots, SlotFits Q slot := by
  simp only [ConLeche.classRead, Option.bind_eq_bind, Option.bind_eq_some_iff] at read ⊢
  obtain ⟨rc, first, ⟨ps, body⟩, opened, slots, slotsRead, heads, headsRead, eq⟩ := read
  cases eq
  obtain ⟨slotsRead', slotFits⟩ := readSlots same
    ((fits rc (List.mem_of_head? first)).openPis opened).2 slotsRead
  exact ⟨⟨rc, first, ⟨ps, body⟩, opened, slots, slotsRead', heads, headsRead, rfl⟩, slotFits⟩

variable {v v' : ConLeche.Env} {sh : ConLeche.BlockShape} {rd : ConLeche.ClassRead}

/-- The parameter counts agree at a selected inductive. -/
private theorem classNPcOf_move (view : ViewMoves Q v v') {I : ConLeche.Name} (selected : Q I) :
    ConLeche.classNPcOf sh (ConLeche.mkFEnv v') I =
      ConLeche.classNPcOf sh (ConLeche.mkFEnv v) I := by
  simp only [ConLeche.classNPcOf, ConLeche.mkFEnv_find?, view.find I selected]

/-- The classes read at the full view are read at the selected one. -/
theorem classRead_move (view : ViewMoves Q v v')
    (read : ConLeche.classRead sh.nP (ConLeche.classNPcOf sh (ConLeche.mkFEnv v)) sh.recs = some rd)
    (fits : ∀ rc ∈ sh.recs, Fits Q rc.cvR.type) :
    ConLeche.classRead sh.nP (ConLeche.classNPcOf sh (ConLeche.mkFEnv v')) sh.recs = some rd :=
  (readBoth (fun _ => classNPcOf_move view) read fits).1

/-- Every class read is at a selected inductive, with selected parameters. -/
theorem classRead_fits
    (read : ConLeche.classRead sh.nP (ConLeche.classNPcOf sh (ConLeche.mkFEnv v)) sh.recs = some rd)
    (fits : ∀ rc ∈ sh.recs, Fits Q rc.cvR.type) :
    ∀ key ∈ rd.classes, Q key.ind ∧ ∀ x ∈ key.ds, Fits Q x := by
  intro key hk
  obtain ⟨slot, hs, hkey⟩ := List.mem_filterMap.mp hk
  have := (readBoth (fun _ _ => rfl) read fits).2 slot hs
  cases slot with
  | motive k => cases hkey; exact this
  | minor => exact nomatch hkey

/-! ## Canonical parameters -/

private theorem classRead_replace {f : Nat → Option ConLeche.Expr}
    (hf : ∀ i x, f i = some x → Fits Q x) {e : ConLeche.Expr} (h : Fits Q e) :
    Fits Q (e.replaceFVars f) := by
  induction e with
  | fvar i t _ =>
    change Fits Q ((f i).getD (.fvar i t))
    cases hi : f i with
    | none => exact h
    | some x => exact hf i x hi
  | bvar | sort => trivial
  | const | lit => exact h
  | app _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | lam _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | forallE _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ih => exact ih h

/-- The parameters of a class stay selected when moved to the block's own. -/
theorem classKeyCanon_fits {key : ConLeche.ClassKey} {params : List ConLeche.Expr}
    (fits : ∀ x ∈ key.ds, Fits Q x) (paramFits : ∀ x ∈ params, Fits Q x) :
    ∀ x ∈ (ConLeche.classKeyCanon params key).ds, Fits Q x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact classRead_replace (fun i z hz => paramFits z (List.mem_of_getElem? hz)) (fits y hy)

end VLean.EndToEnd.Selection.Nested
