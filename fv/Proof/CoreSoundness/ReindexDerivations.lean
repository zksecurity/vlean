import Proof.CoreSoundness.Reindexing
import Proof.CoreSoundness.Strings

set_option autoImplicit false

namespace VLean.CoreSoundness.Renaming
open VLean.Core

variable {s : Environment}

private def Change (J : Expr → Expr → Prop) (e t : Expr) :=
  ∀ w : World, Scoped w.available e → J (reindex w.index e) (reindex w.index t)

private def ChangeEq (s : Environment) (e t : Expr) (m : Bool) :=
  ∀ w : World, Scoped w.available e → Scoped w.available t → DefEq s (reindex w.index e) (reindex w.index t) m

private theorem mapApps (r : Nat → Nat) (args : List Expr) (e : Expr) :
    (args.map (reindex r)).foldl Expr.app (reindex r e) = reindex r (args.foldl Expr.app e) := by
  induction args generalizing e with
  | nil => rfl
  | cons a args ih => exact ih (.app e a)

private theorem targetBound (w : World) {e : Expr} (sc : Scoped w.available e) :
    (reindex w.index e).fvb ≤ w.depth := bound _ sc w.below

private theorem openedScope (w : World) {b a o : Expr} {d : Nat} (op : Inst b [.fvar d a] 0 o)
    (sb : Scoped w.available b) (sa : Scoped w.available a) (fb : b.fvb ≤ d) (fa : a.fvb ≤ d) :
    Scoped (w.bind d).available o :=
  by
    apply substScope op _ (scopedBind w b sb fb)
    simpa using (show Scoped (w.bind d).available (.fvar d a) from ⟨Or.inr rfl,fa,scopedBind w a sa fa⟩)

private theorem scopedBoth {P Q R : Nat → Prop} {e : Expr}
    (sp : Scoped P e) (sq : Scoped Q e) (incl : ∀ i, P i → Q i → R i) : Scoped R e := by
  induction e <;> simp_all [Scoped]

private theorem leaveScope {e : Expr} {d : Nat} (w : World) (sc : Scoped (w.bind d).available e)
    (bd : e.fvb ≤ d) : Scoped w.available e := by
  apply scopedBoth sc (scopedBound e sc bd)
  rintro i (⟨av,_⟩ | rfl) lt
  · exact av
  · omega

private theorem closeAbs (w : World) {t a out : Expr} {d : Nat} (ab : Abs t [.fvar d a] d 0 out)
    (st : Scoped (w.bind d).available t) (sa : Scoped w.available a) (fa : a.fvb ≤ d) (bd : out.fvb ≤ d) :
    Abs (reindex (w.bind d).index t) [.fvar w.depth (reindex w.index a)] w.depth 0 (reindex w.index out) :=
  by simpa only [under w sa fa, under w (leaveScope w (absScope ab st) bd) bd] using absUnder w ab st

private theorem neBefore {a b : Expr} (w : World) (ne : reindex w.index a ≠ reindex w.index b) : a ≠ b :=
  fun eq => ne (congrArg _ eq)

mutual
theorem mapCheck {e t : Expr} (h : Check s e t) : Change (Check s) e t := by
  intro w sc
  match h with
  | .check_string _ _ _ _ pin decl support out => exact .check_string _ _ _ _ pin decl support out
  | .check_nat _ _ _ _ valid pin decl support out => exact .check_nat _ _ _ _ valid pin decl support out
  | .check_fvar _ _ cl => exact .check_fvar _ _ (pair _ cl)
  | .check_sort _ cl => exact .check_sort _ cl
  | .check_const _ _ _ _ _ _ ar decl sub cl =>
    rw [closed _ _ (universeClosed sub)]; exact .check_const _ _ _ _ _ _ ar decl sub cl
  | .check_app _ _ _ _ _ _ _ f pi x eq op cl =>
    exact .check_app _ _ _ _ _ _ _ (mapCheck f w sc.1) (maybeRed _ pi) (mapCheck x w sc.2)
      (fun ne => mapEq (eq (neBefore w ne)) w (checkScope x _ sc.2) (reduceScope pi (checkScope f _ sc.1)).1)
      (inst _ op) (pair _ cl)
  | .check_app_open _ _ _ _ _ _ _ f pi x eq guard op cl =>
    exact .check_app_open _ _ _ _ _ _ _ (mapCheck f w sc.1) (maybeRed _ pi) (mapCheck x w sc.2)
      (fun ne => mapEq (eq (neBefore w ne)) w (checkScope x _ sc.2) (reduceScope pi (checkScope f _ sc.1)).1)
      (eager _ guard) (inst _ op) (pair _ cl)
  | .check_pi a b o _ _ d _ _ _ fr op dom ds body bs combine cl =>
    obtain ⟨fa,fb⟩ := Nat.max_le.mp fr
    exact .check_pi _ _ _ _ _ _ _ _ _ (targetBound w sc) (openInst w op sc.2 sc.1 fb fa)
      (mapCheck dom w sc.1) (maybeRed _ ds) (mapCheck body (w.bind d) (openedScope w op sc.2 sc.1 fb fa))
      (maybeRed _ bs) combine (pair _ cl)
  | .check_lam a b o t out _ d _ fr op dom ds body ab bd cl =>
    obtain ⟨fa,fb⟩ := Nat.max_le.mp fr
    have scO := openedScope w op sc.2 sc.1 fb fa
    exact .check_lam _ _ _ _ _ _ _ _ (targetBound w sc) (openInst w op sc.2 sc.1 fb fa)
      (mapCheck dom w sc.1) (maybeRed _ ds) (mapCheck body (w.bind d) scO)
      (closeAbs w ab (checkScope body _ scO) sc.1 fa bd) (targetBound w (leaveScope w (absScope ab (checkScope body _ scO)) bd)) (pair _ cl)
  | .check_let _ _ _ _ _ _ _ _ op dom ds val eq body cl =>
    exact .check_let _ _ _ _ _ _ _ _ (inst _ op) (mapCheck dom w sc.1) (maybeRed _ ds)
      (mapCheck val w sc.2.1) (fun ne => mapEq (eq (neBefore w ne)) w (checkScope val _ sc.2.1) sc.1)
      (mapCheck body w (substScope op _ sc.2.2 (by simpa using sc.2.1))) (pair _ cl)
termination_by structural h

theorem mapInfer {e t : Expr} (h : Infer s e t) : Change (Infer s) e t := by
  intro w sc
  match h with
  | .infer_string _ _ _ _ pin decl support out => exact .infer_string _ _ _ _ pin decl support out
  | .infer_nat _ _ _ _ valid pin decl support out => exact .infer_nat _ _ _ _ valid pin decl support out
  | .infer_fvar _ _ cl => exact .infer_fvar _ _ (pair _ cl)
  | .infer_sort _ cl => exact .infer_sort _ cl
  | .infer_const _ _ _ _ _ _ ar decl sub cl =>
    rw [closed _ _ (universeClosed sub)]; exact .infer_const _ _ _ _ _ _ ar decl sub cl
  | .infer_app _ _ _ _ _ _ f pi op cl =>
    exact .infer_app _ _ _ _ _ _ (mapInfer f w sc.1) (maybeRed _ pi) (inst _ op) (pair _ cl)
  | .infer_pi a b o _ _ d _ _ _ fr op dom ds body bs combine cl =>
    obtain ⟨fa,fb⟩ := Nat.max_le.mp fr
    exact .infer_pi _ _ _ _ _ _ _ _ _ (targetBound w sc) (openInst w op sc.2 sc.1 fb fa)
      (mapInfer dom w sc.1) (maybeRed _ ds) (mapInfer body (w.bind d) (openedScope w op sc.2 sc.1 fb fa))
      (maybeRed _ bs) combine (pair _ cl)
  | .infer_lam a b o t out d fr op body ab bd cl =>
    obtain ⟨fa,fb⟩ := Nat.max_le.mp fr
    have scO := openedScope w op sc.2 sc.1 fb fa
    exact .infer_lam _ _ _ _ _ _ (targetBound w sc) (openInst w op sc.2 sc.1 fb fa)
      (mapInfer body (w.bind d) scO) (closeAbs w ab (inferScope body _ scO) sc.1 fa bd)
      (targetBound w (leaveScope w (absScope ab (inferScope body _ scO)) bd)) (pair _ cl)
  | .infer_let _ _ _ _ _ op body cl =>
    exact .infer_let _ _ _ _ _ (inst _ op) (mapInfer body w (substScope op _ sc.2.2 (by simpa using sc.2.1))) (pair _ cl)
  | .infer_check _ _ ch cl => exact .infer_check _ _ (mapCheck ch w sc) (pair _ cl)
termination_by structural h

theorem mapEq {a b : Expr} {mode : Bool} (h : DefEq s a b mode) : ChangeEq s a b mode := by
  intro w sa sb
  match h with
  | .defeq_delta_nat c p v t a b full safeB args strict mode cls bin val decl op sp ar rest reduce openPair lazy safeB' norm cl =>
    have fixed := closed w.index v (universeClosed op)
    have unfolded := replaceHeadScope (y := v) args (sp ▸ sa) (closedScope v (universeClosed op))
    have head := mapApps w.index args (.const c [])
    have body := mapApps w.index args v
    rw [fixed] at body
    apply DefEq.defeq_delta_nat c p v t _ _ (reindex w.index full) (reindex w.index safeB)
      (args.map (reindex w.index)) strict mode cls bin val decl op (head.trans (congrArg _ sp))
      (by simpa using ar) _ (maybeRed _ reduce) _ (by simpa using lazy) _ _ (output _ cl)
    · rw [body]; exact fun ne => mapEq (rest (neBefore w ne)) w unfolded sb
    · simpa only [List.length_map,fvZero] using openPair
    · simpa only [primitive,fvZero] using safe w.index safeB'
    · simpa only [primitive] using fun cond => normal w.index (norm cond)
  | .defeq_proj _ _ _ _ _ _ targets nx ny cl =>
    exact .defeq_proj _ _ _ _ _ _ (fun ne => mapEq (targets (neBefore w ne)) w sa sb)
      (normal _ nx) (normal _ ny) (output _ cl)
  | .defeq_string _ _ _ _ expanded _ _ _ exp head step rest cl =>
    have step' := maybeRed w.index step
    rw [closed _ _ (expansionClosed exp)] at step'
    exact .defeq_string _ _ _ _ _ _ _ _ exp head step'
      (fun ne => mapEq (rest (neBefore w ne)) w (reduceScope step (closedScope _ (expansionClosed exp))) sb)
      (output _ cl)
  | .defeq_symm _ _ _ _ rev cl => exact .defeq_symm _ _ _ _ (mapEq rev w sb sa) (output _ cl)
  | .defeq_red _ _ _ _ _ _ step rest done sh cl =>
    exact .defeq_red _ _ _ _ _ _ (red _ step) (fun y => mapEq (rest y) w (redScope step sa) sb)
      (fun y => congrArg _ (done y)) (fun y => shape _ (sh y)) (output _ cl)
  | .defeq_red_ev _ _ _ _ safeTerm _ _ _ _ _ _ _ _ step rest done tp uf toFull safety fn pn pt ts us toS sn pl cl =>
    apply DefEq.defeq_red_ev _ _ _ _ (reindex w.index safeTerm) _ _ _ _ _ _ _ _ (red _ step)
      (fun y => mapEq (rest y) w (redScope step sa) sb) (fun y => congrArg _ (done y)) tp
      (fun y => congrArg _ (uf y)) (maybeRed _ toFull) _ _ (fun y => normal _ (pn y))
      (fun y => mapInfer (pt y) w sb) (fun y => mapInfer (ts y) w (inferScope (pt y) _ sb))
      (fun y => congrArg _ (us y)) (maybeRed _ toS) (fun y => congrArg (reindex w.index) (sn y)) pl (output _ cl)
    · simpa only [primitive, positiveLit, fvZero] using safe w.index safety
    · simpa only [primitive] using fun y => normal w.index (fn y)
  | .defeq_app _ _ _ _ _ _ fn arg ls rs cl =>
    exact .defeq_app _ _ _ _ _ _ (fun ne => mapEq (fn (neBefore w ne)) w sa.1 sb.1)
      (fun ne => mapEq (arg (neBefore w ne)) w sa.2 sb.2) (shape _ ls) (shape _ rs) (output _ cl)
  | .defeq_app_ev _ _ _ _ _ _ _ _ fn arg sides' cl =>
    exact .defeq_app_ev _ _ _ _ _ _ _ _ (fun ne => mapEq (fn (neBefore w ne)) w sa.1 sb.1)
      (fun ne => mapEq (arg (neBefore w ne)) w sa.2 sb.2) (sides _ sides') (output _ cl)
  | .defeq_sort _ _ _ _ _ l r cl => exact .defeq_sort _ _ _ _ _ l r cl
  | .defeq_const _ _ _ _ _ eq lev cl => exact .defeq_const _ _ _ _ _ eq lev cl
  | .defeq_pi _ _ _ _ _ _ d _ _ dom fl fr hs ht body cl =>
    obtain ⟨fa,fs⟩ := Nat.max_le.mp fl
    have ft := (Nat.max_le.mp fr).2
    exact .defeq_pi _ _ _ _ _ _ _ _ _ (fun ne => mapEq (dom (neBefore w ne)) w sa.1 sb.1)
      (targetBound w sa) (targetBound w sb) (openInst w hs sa.2 sa.1 fs fa) (openInst w ht sb.2 sa.1 ft fa)
      (fun ne => mapEq (body (neBefore (w.bind d) ne)) (w.bind d) (openedScope w hs sa.2 sa.1 fs fa)
        (openedScope w ht sb.2 sa.1 ft fa)) (output _ cl)
  | .defeq_lam _ _ _ _ _ _ d _ _ dom fl fr hs ht body _ _ _ hu hv types cl =>
    obtain ⟨fa,fs⟩ := Nat.max_le.mp fl
    have ft := (Nat.max_le.mp fr).2
    have ss := openedScope w hs sa.2 sa.1 fs fa
    have st := openedScope w ht sb.2 sa.1 ft fa
    let wb := w.bind d
    exact .defeq_lam _ _ _ _ _ _ _ _ _ (fun ne => mapEq (dom (neBefore w ne)) w sa.1 sb.1)
      (targetBound w sa) (targetBound w sb) (openInst w hs sa.2 sa.1 fs fa) (openInst w ht sb.2 sa.1 ft fa)
      (fun ne => mapEq (body (neBefore wb ne)) wb ss st) _ _ _
      (fun ne => mapCheck (hu (neBefore wb ne)) wb ss) (fun ne => mapCheck (hv (neBefore wb ne)) wb st)
      (fun ne une => mapEq (types (neBefore wb ne) (neBefore wb une)) wb
        (checkScope (hu (neBefore wb ne)) _ ss) (checkScope (hv (neBefore wb ne)) _ st)) (output _ cl)
  | .defeq_eta a _ f _ _ _ b _ _ d _ _ sp guard nl fi rp dom fl fr hs body _ _ _ hu hv types nf cl =>
    obtain ⟨fa,fs⟩ := Nat.max_le.mp fl
    have ps {P : Nat → Prop} (sc : Scoped P f) := reduceScope rp (inferScope fi _ sc)
    have fb := fvbBound b (ps (scopedBound f sb fr)).2
    have ss := openedScope w hs sa.2 sa.1 fs fa
    have sv := openedScope w hv (ps sb).2 sa.1 fb fa
    apply DefEq.defeq_eta _ _ _ _ _ _ _ _ _ _ _ _ (spine _ sp) (deltaHead _ guard) (by simpa using nl)
      (mapInfer fi w sb) (maybeRed _ rp) (fun ne => mapEq (dom (neBefore w ne)) w sa.1 (ps sb).1)
      (targetBound w sa) (targetBound w sb) (openInst w hs sa.2 sa.1 fs fa) _ _ _ _ (mapCheck hu (w.bind d) ss)
      (openInst w hv (ps sb).2 sa.1 fb fa) (fun ne => mapEq (types (neBefore (w.bind d) ne)) (w.bind d)
        (checkScope hu _ ss) sv) (normal _ nf) (output _ cl)
    have renamed : reindex (w.bind d).index (.app f (.fvar d a)) = .app (reindex w.index f) (.fvar w.depth (reindex w.index a)) := by
      simp only [reindex, under w sb fr, under w sa.1 fa]
      simp [World.bind,extend]
    rw [← renamed]
    exact fun ne => mapEq (body (neBefore (w.bind d) ne)) (w.bind d) ss
      ⟨scopedBind w f sb fr, Or.inr rfl, fa, scopedBind w a sa.1 fa⟩
  | .defeq_irrel _ _ _ _ _ _ _ _ lg pg ha hp rd z hb types na nb cl =>
    exact .defeq_irrel _ _ _ _ _ _ _ _ (by simpa using lg) (by simpa using pg) (mapInfer ha w sa)
      (mapInfer hp w (inferScope ha _ sa)) (maybeRed _ rd) z (mapInfer hb w sb)
      (fun ne => mapEq (types (neBefore w ne)) w (inferScope ha _ sa) (inferScope hb _ sb))
      (normal _ na) (normal _ nb) (output _ cl)
termination_by structural h
end

end VLean.CoreSoundness.Renaming
