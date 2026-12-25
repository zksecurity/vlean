import Proof.EndToEnd.Selection.Nested.Rows.Apart
import Proof.EndToEnd.Selection.Nested.ClassRead
import Spec.Rules.Families.NestedPublicSelection

/-! Class-row selection at a smaller view. A key match occurs both as a
conclusion and as a premise of a row, so it is transported as an equivalence.
A class index out of bounds reads the default major, which has no terms. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q : ConLeche.Name → Prop} {Γ Δ : Context} {v v' : ConLeche.Env}
  {ps : List ConLeche.Name} {d : Nat} {e t : ConLeche.Expr} {s s' : Environment}
  {sh : ConLeche.BlockShape} {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead}
  {Ms : List ConLeche.TargetMajor} {row : ConLeche.NestCtorNf}

/-! ## Terms of a row -/

/-- Replacing free variables by terms that fit. -/
theorem Fits.replace {f : Nat → Option ConLeche.Expr} (h : Fits Q e)
    (hf : ∀ i x, f i = some x → Fits Q x) : Fits Q (e.replaceFVars f) := by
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

/-- Abstracting the members at holes that fit. -/
theorem Fits.targetAbs {names : List ConLeche.Name} {lvls : List ConLeche.Level}
    {holes : List ConLeche.Expr} (h : Fits Q e) (hh : ∀ x ∈ holes, Fits Q x) :
    Fits Q (ConLeche.targetAbs names lvls holes e) := by
  induction e with
  | bvar | sort => trivial
  | fvar | lit => exact h
  | const n us =>
    simp only [ConLeche.targetAbs]
    split
    · split
      · next t _ =>
        rw [List.getD_eq_getElem?_getD]
        cases found : holes[t]? with
        | none => exact h
        | some x => exact hh x (List.mem_of_getElem? found)
      · exact h
    · exact h
  | app _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | lam _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | forallE _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ih => exact ih h

/-- The holes of the members carry the types of the formers. -/
theorem targetHoles_fits {tys : List ConLeche.Expr} {base : Nat} (h : ∀ x ∈ tys, Fits Q x) :
    ∀ x ∈ ConLeche.targetHoles tys base, Fits Q x := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have bound := List.mem_range.mp ht
  change Fits Q (tys.getD t default)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]
  exact h _ (List.getElem_mem bound)

private theorem piDoms_fits {xs ws : List ConLeche.Expr} (h : Fits Q e)
    (hx : ∀ x ∈ xs, Fits Q x) (run : ConLeche.targetPiDomsWith xs e = some ws) :
    ∀ x ∈ ws, Fits Q x := by
  induction xs generalizing e ws with
  | nil => cases run; exact fun _ h => nomatch h
  | cons x xs ih =>
    cases e with
    | forallE dom body =>
      obtain ⟨rest, more, rfl⟩ := Option.map_eq_some_iff.mp run
      obtain ⟨first, others⟩ := List.forall_mem_cons.mp hx
      exact List.forall_mem_cons.mpr ⟨h.1, ih (h.2.inst first) others more⟩
    | _ => cases run

private theorem stripPis_fits {n : Nat} {bs : List ConLeche.Expr} {b : ConLeche.Expr}
    (h : Fits Q e) (run : e.stripPis n = some (bs, b)) : Fits Q b := by
  induction n generalizing e bs with
  | zero => cases run; exact h
  | succ n ih =>
    cases e with
    | forallE dom body =>
      simp only [ConLeche.Expr.stripPis, Option.map_eq_some_iff] at run
      obtain ⟨⟨_, _⟩, more, eq⟩ := run
      cases eq
      exact ih h.2 more
    | _ => cases run

/-- The leaf of a recursive field fits when the row's type does. -/
theorem canonLeaf_fits {k nF i tele : Nat} {bs : List ConLeche.Expr} {l : ConLeche.Expr}
    (h : Fits Q e) (run : canonLeaf k nF e i tele = some (bs, l)) : Fits Q l := by
  obtain ⟨ws, doms, run⟩ := Option.bind_eq_some_iff.mp run
  have erased : Fits Q e.eraseFVarTys := h.replace fun _ _ eq => by cases eq; trivial
  have vars : ∀ x ∈ cfvs k nF, Fits Q x := fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    trivial
  have fits := piDoms_fits erased vars doms
  refine stripPis_fits ?_ run
  rw [List.getD_eq_getElem?_getD]
  cases found : ws[i]? with
  | none => trivial
  | some x => exact fits x (List.mem_of_getElem? found)

/-! ## Keys -/

private theorem alias_iff (view : ViewMoves Q v v') {N C : ConLeche.Name} (hN : Q N) (hC : Q C) :
    AliasPair v' N C ↔ AliasPair v N C := by
  constructor <;> rintro ⟨ne, zero, «alias», family, same⟩ <;>
    refine ⟨ne, zero, ?_, ?_, ?_⟩ <;>
    simp only [view.find N hN, view.find C hC] at * <;> assumption

/-- The parameters of a pair, as they are compared, fit. -/
private abbrev AbsFits (Q : ConLeche.Name → Prop) (absM : ConLeche.Expr → ConLeche.Expr)
    (pfvs : List ConLeche.Expr) : Prop :=
  ∀ a, Fits Q a → Fits Q (absM (ConLeche.targetCanonParams pfvs a))

private theorem pairLit_iff (view : ViewMoves Q v v') {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs : List ConLeche.Expr} (abs : AbsFits Q absM pfvs) (left : Fits Q e) (right : Fits Q t) :
    ParamPairLit v' absM pfvs e t ↔ ParamPairLit v absM pfvs e t := by
  have hl := abs e left
  have hr := abs t right
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => or_congr_right (exists_congr fun N => exists_congr fun C =>
      and_congr_left fun shape => ?_)
  rcases shape with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at hl <;> rw [b] at hr
  · exact alias_iff view hl hr
  · exact alias_iff view hr hl

/-- The terms of a class. -/
private abbrev MajorFits (Q : ConLeche.Name → Prop) (M : ConLeche.TargetMajor) : Prop :=
  (∀ x ∈ M.pfvs, Fits Q x) ∧ ∀ x ∈ M.ds, Fits Q x

private theorem getD_fits {Ks : List ConLeche.TargetMajor} (h : ∀ M ∈ Ks, MajorFits Q M)
    (c : Nat) : MajorFits Q (Ks.getD c default) := by
  rw [List.getD_eq_getElem?_getD]
  cases found : Ks[c]? with
  | none => exact ⟨fun _ hx => (nomatch hx), fun _ hx => (nomatch hx)⟩
  | some M => exact h M (List.mem_of_getElem? found)

private theorem abs_fits {M : ConLeche.TargetMajor} (formers : ∀ cv ∈ sh.formers, Fits Q cv.type)
    (major : MajorFits Q M) :
    AbsFits Q (ConLeche.targetAbs sh.memberNames (sh.lps.map .param)
      (ConLeche.targetHoles (sh.formers.map (·.type)) M.pfvs.length)) M.pfvs := by
  refine fun a ha => Fits.targetAbs
    (ha.replace fun i x hx => major.1 x (List.mem_of_getElem? hx)) (targetHoles_fits fun x hx => ?_)
  obtain ⟨cv, mem, rfl⟩ := List.mem_map.mp hx
  exact formers cv mem

/-- **A key matches a class in one view exactly when it does in the other.** -/
theorem keyMatch_iff (view : ViewMoves Q v v') {M : ConLeche.TargetMajor}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (formers : ∀ cv ∈ sh.formers, Fits Q cv.type)
    (major : (∀ x ∈ M.pfvs, Fits Q x) ∧ ∀ x ∈ M.ds, Fits Q x) (args : ∀ x ∈ ds, Fits Q x) :
    KeyMatch v' sh (sh.formers.map (·.type)) M us ds ↔
      KeyMatch v sh (sh.formers.map (·.type)) M us ds :=
  and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun ha => forall_congr' fun hb =>
      pairLit_iff view (abs_fits formers major) (major.2 _ (List.mem_of_getElem? ha))
        (args _ (List.mem_of_getElem? hb))

private theorem params_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs as bs : List ConLeche.Expr} (abs : AbsFits Q absM pfvs)
    (h : ParamsApartAt s Γ ps v absM pfvs d as bs)
    (left : ∀ x ∈ as, Fits Q x) (right : ∀ x ∈ bs, Fits Q x) :
    ParamsApartAt s' Δ ps v' absM pfvs d as bs := by
  induction h with
  | here apart =>
    refine .here ?_
    cases apart with
    | open_ scope => exact .open_ scope
    | rigid leftBound rightBound leftFree rightFree apart =>
      exact .rigid leftBound rightBound leftFree rightFree
        (apart_move lit stage view apart (abs _ (left _ (List.mem_cons_self ..)))
          (abs _ (right _ (List.mem_cons_self ..))))
  | skip same _ rest =>
    obtain ⟨ha, left⟩ := List.forall_mem_cons.mp left
    obtain ⟨hb, right⟩ := List.forall_mem_cons.mp right
    exact .skip ((pairLit_iff view abs ha hb).mpr same) (rest left right)
  | shortL => exact .shortL
  | shortR => exact .shortR

/-- Apartness of a key from a class, at the selected stage and view. -/
theorem keyApart_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') {M : ConLeche.TargetMajor}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h : KeyApartAt s Γ ps v sh (sh.formers.map (·.type)) M us ds)
    (formers : ∀ cv ∈ sh.formers, Fits Q cv.type)
    (major : (∀ x ∈ M.pfvs, Fits Q x) ∧ ∀ x ∈ M.ds, Fits Q x) (args : ∀ x ∈ ds, Fits Q x) :
    KeyApartAt s' Δ ps v' sh (sh.formers.map (·.type)) M us ds :=
  h.imp_right fun ⟨levels, apart⟩ =>
    ⟨levels, params_move lit stage view (abs_fits formers major) apart major.2 args⟩

/-! ## Rows -/

private theorem rowMatch_move (view : ViewMoves Q v v') {x : ConLeche.ClassCtor}
    (h : RowMatch v sh (sh.formers.map (·.type)) g x row)
    (formers : ∀ cv ∈ sh.formers, Fits Q cv.type) (classes : ∀ M ∈ g.cls, MajorFits Q M)
    (type : Fits Q row.ty) : RowMatch v' sh (sh.formers.map (·.type)) g x row := by
  intro i t tele kind
  obtain ⟨bs, l, us, leaf, head, key⟩ := h i t tele kind
  exact ⟨bs, l, us, leaf, head, (keyMatch_iff view formers (getD_fits classes t)
    fun y hy => (canonLeaf_fits type leaf).args y (List.mem_of_mem_take hy)).mpr key⟩

/-- **The selection of a recorded row, at the selected stage and view.** -/
theorem row_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') (read : RowSelectAt s Γ ps v sh g rd Ms row)
    (formers : ∀ cv ∈ sh.formers, Fits Q cv.type)
    (classes : ∀ M ∈ Ms ++ g.cls, (∀ x ∈ M.pfvs, Fits Q x) ∧ (∀ x ∈ M.ds, Fits Q x))
    (args : ∀ x ∈ row.ds, Fits Q x) (type : Fits Q row.ty) :
    RowSelectAt s' Δ ps v' sh g rd Ms row := by
  obtain ⟨majors, generated⟩ := List.forall_mem_append.mp classes
  refine ⟨fun M mem named => (read.1 M mem named).imp
    (keyMatch_iff view formers (majors M mem) args).mpr
    fun apart => keyApart_move lit stage view apart formers (majors M mem) args, ?_⟩
  intro c x mem named key
  obtain ⟨ref, leaves⟩ := read.2 c x mem named
    ((keyMatch_iff view formers (getD_fits majors c) args).mp key)
  exact ⟨ref, rowMatch_move view leaves formers generated type⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.keyMatch_iff
#print axioms VLean.EndToEnd.Selection.Nested.keyApart_move
#print axioms VLean.EndToEnd.Selection.Nested.row_move
