import Proof.CoreSoundness.LiteralSupport
import Proof.CoreSoundness.EqualityKit
import Proof.CoreSoundness.Strings
import ConLeche.Model.Rules.InferSoundStr
import ConLeche.Model.Env.BasisPinned
import ConLeche.Model.Rules.InferSoundG

set_option autoImplicit false

namespace VLean.CoreSoundness
open VLean.Core ConLeche.Model ConLeche.Model.Rules
open ConLeche.Sem (eval_sort eval_const)

variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat}

private theorem fullApp (m : EnvModel V env) (ag : EnvironmentAgreement s n env) {f x ft a b xt out : Expr} (cf : Check s f ft) (cx : Check s x xt)
    (pi : ft = .pi a b ∨ Red s ft (.pi a b)) (op : Inst b [x] 0 out)
    (fn : Typed m s n φ .full f ft) (arg : Typed m s n φ .full x xt) (dom : Related m n φ xt a) :
    Typed m s n φ .full (.app f x) out := by
  apply ordinary ag rfl
  intro w sc
  rw [instOne op]
  exact Infer.app_sound (fn w sc.1).1 (redOr ag w pi) (arg w sc.2).1
    (dom w (checkScope cx _ sc.2) (reduceScope pi (checkScope cf _ sc.1)).1)

private theorem tail (m : EnvModel V env) (ag : EnvironmentAgreement s n env) {a b c : Expr} {present : Bool} (hr : Red s a b)
    (endEq : present = false → b = c) (ih : present = true → Related m n φ b c) :
    Related m n φ a c := by
  intro w sa sc
  apply DefEq.redL_sound (redSound m ag _ _ hr)
  cases present with
  | false => rw [endEq rfl]; exact DefEq.refl_sound
  | true => exact ih rfl w (redScope hr sa) sc

theorem applyArgs {M : ConLeche.Name → List Nat → V} (n : Names) (r : Nat → Nat) (d : Nat)
    {f g : Expr} (h : RedSem M φ d (term n r f) (term n r g)) (args : List Expr) :
    RedSem M φ d (term n r (args.foldl Expr.app f)) (term n r (args.foldl Expr.app g)) := by
  induction args generalizing f g with
  | nil => exact h
  | cons x args ih => exact ih (f := .app f x) (g := .app g x) (Red.appFn_sound h)

mutual
theorem checkSem (m : EnvModel V env) (ag : EnvironmentAgreement s n env) {e t : Expr} (h : Check s e t) : Typed m s n φ .full e t := by
  match h with
  | .check_string lit c _ t pin decl support _ =>
    have name := ag.stringLookup _ _ _ pin decl
    have stored := LiteralSupport.stringStored m ag (by assumption)
    apply ordinary ag rfl
    intro w _
    have sem := Infer.strLit_sound (φ := φ) (d := w.depth) (s := lit) m
      (ConLeche.strLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored)
    simpa only [term, List.map_nil, name] using sem.toSem (g := .full)
  | .check_nat lit c _ t _ pin decl support _ =>
    have name := ag.natLookup _ _ _ pin decl
    have stored := LiteralSupport.natStored m ag (by assumption)
    apply ordinary ag rfl
    intro w _
    have sem := Infer.natLit_sound (φ := φ) (d := w.depth) (n := lit) m
      (ConLeche.natLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored)
    simpa only [term, List.map_nil, name] using sem.toSem (g := .full)
  | .check_fvar _ _ _ =>
    exact ordinary ag rfl fun w s => Infer.fvar_sound (w.below _ s.1)
  | .check_sort _ _ => exact ordinary ag rfl fun _ _ => Infer.sort_sound
  | .check_const _ _ _ _ _ _ ar decl sub lb =>
    exact ordinary ag rfl fun w _ => storedType m ag _ w.depth ar decl sub lb.2
  | .check_app _ _ _ _ _ _ _ f pi x eq op _ =>
    exact fullApp m ag f x pi op (checkSem m ag f) (checkSem m ag x) (opt fun ne => eqSem m ag (eq ne))
  | .check_app_open _ _ _ _ _ _ _ f pi x eq _ op _ =>
    exact fullApp m ag f x pi op (checkSem m ag f) (checkSem m ag x) (opt fun ne => eqSem m ag (eq ne))
  | .check_pi _ _ _ _ _ _ _ _ _ fr op dom ds body bs combine _ =>
    exact piTyped ag fr op ds bs combine (checkSem m ag dom) (checkSem m ag body)
  | .check_lam a b o t out _ d _ fr op dom sort body ab bd _ =>
    apply ordinary ag rfl
    intro w sc
    obtain ⟨eq,so⟩ := openAt w n op sc.2 sc.1 (Nat.max_le.mp fr).2 (Nat.max_le.mp fr).1
    have eab := abstractAt w n ab (checkScope body _ so) bd
    exact (show InferSemFull _ _ _ _ _ from by
      change InferSemFull _ _ _ (.lam _ _) (.forallE _ (term n w.index out))
      rw [eab]
      apply Infer.lam_sound (checkSem m ag dom w sc.1).1 (redOr ag w sort)
      rw [← eq]; exact (checkSem m ag body (w.bind d) so).1)
  | .check_let _ _ _ _ _ _ _ _ op _ _ val _ body _ =>
    apply ordinary ag rfl
    intro w sc
    have so := substScope op _ sc.2.2 (by simpa using sc.2.1)
    exact Infer.letE_sound (checkSem m ag val w sc.2.1).1
      (instOne op n w.index ▸ (checkSem m ag body w so).1)
termination_by structural h

theorem inferSem (m : EnvModel V env) (ag : EnvironmentAgreement s n env) {e t : Expr} (h : Infer s e t) : Typed m s n φ .io e t := by
  match h with
  | .infer_string lit c _ t pin decl support _ =>
    have name := ag.stringLookup _ _ _ pin decl
    have stored := LiteralSupport.stringStored m ag (by assumption)
    apply ordinary ag rfl
    intro w _
    have sem := Infer.strLit_sound (φ := φ) (d := w.depth) (s := lit) m
      (ConLeche.strLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored)
    simpa only [term, List.map_nil, name] using sem.toSem (g := .io)
  | .infer_nat lit c _ t _ pin decl support _ =>
    have name := ag.natLookup _ _ _ pin decl
    have stored := LiteralSupport.natStored m ag (by assumption)
    apply ordinary ag rfl
    intro w _
    have sem := Infer.natLit_sound (φ := φ) (d := w.depth) (n := lit) m
      (ConLeche.natLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored)
    simpa only [term, List.map_nil, name] using sem.toSem (g := .io)
  | .infer_fvar _ _ _ =>
    exact ordinary ag rfl fun w s => (Infer.fvar_sound (w.below _ s.1)).toIO
  | .infer_sort _ _ => exact ordinary ag rfl fun _ _ => Infer.sort_sound.toIO
  | .infer_const _ _ _ _ _ _ ar decl sub lb =>
    exact ordinary ag rfl fun w _ => (storedType m ag _ w.depth ar decl sub lb.2).toIO
  | .infer_app _ _ _ _ _ _ fn pi op _ =>
    apply ordinary ag rfl
    intro w sc
    rw [instOne op]
    exact Grades.appSoundIO (inferSem m ag fn w sc.1).1 (redOr ag w pi) (piRigid w pi)
  | .infer_pi _ _ _ _ _ _ _ _ _ fr op dom ds body bs combine _ =>
    exact piTyped ag fr op ds bs combine (inferSem m ag dom) (inferSem m ag body)
  | .infer_lam a b o t out d fr op body ab bd _ =>
    apply ordinary ag rfl
    intro w sc
    obtain ⟨eq,so⟩ := openAt w n op sc.2 sc.1 (Nat.max_le.mp fr).2 (Nat.max_le.mp fr).1
    change InferSemIO _ _ _ (.lam _ _) (.forallE _ (term n w.index out))
    rw [abstractAt w n ab (inferScope body _ so) bd]
    apply Infer.lam_soundIO
    rw [← eq]; exact (inferSem m ag body (w.bind d) so).1
  | .infer_let _ _ _ _ _ op body _ =>
    apply ordinary ag rfl
    intro w sc
    have so := substScope op _ sc.2.2 (by simpa using sc.2.1)
    apply Infer.letE_soundG (g := .io) (tv := .sort .zero) (fun h => nomatch h)
    rw [← instOne op n w.index]
    exact (inferSem m ag body w so).1
  | .infer_check _ _ ch _ =>
    intro w sc
    have res := checkSem m ag ch w sc
    exact ⟨InferSemFull.toIO res.1, res.2⟩
termination_by structural h

theorem eqSem (m : EnvModel V env) (ag : EnvironmentAgreement s n env) {a b : Expr} {mode : Bool} (h : DefEq s a b mode) : Related m n φ a b := by
  match h with
  | .defeq_delta_nat c p v t a b _ _ args strict mode cls bin val decl op sp _ rest .. =>
    intro w sa sb
    rw [← sp] at sa ⊢
    apply DefEq.redL_sound (applyArgs n w.index w.depth (primitiveDelta m ag _ _ cls bin val decl op) args)
    exact (opt fun ne => eqSem m ag (rest ne)) w (replaceHeadScope args sa (closedScope v (universeClosed op))) sb
  | .defeq_proj _ _ _ _ _ _ targets _ _ _ =>
    exact fun w sx sy => DefEq.proj_sound ((opt fun ne => eqSem m ag (targets ne)) w sx sy)
  | .defeq_string _ _ _ _ _ _ _ _ exp _ step rest _ =>
    intro w _ sb
    apply DefEq.redL_sound Red.strLit_soundU.cond
    rw [← expansionTerm ag w.index exp]
    exact DefEq.redL_sound (redOr ag w step)
      ((opt fun ne => eqSem m ag (rest ne)) w (reduceScope step (closedScope _ (expansionClosed exp))) sb)
  | .defeq_symm _ _ _ _ rev _ => exact fun w sa sb => DefEq.symm_sound (eqSem m ag rev w sb sa)
  | .defeq_red _ _ _ _ _ _ step rest done _ _ =>
    exact tail m ag step done fun yes => eqSem m ag (rest yes)
  | .defeq_red_ev _ _ _ _ _ _ _ _ _ _ _ _ _ step rest done .. =>
    exact tail m ag step done fun yes => eqSem m ag (rest yes)
  | .defeq_app _ _ _ _ _ _ f x _ _ _ =>
    exact fun w sa sb => DefEq.app_sound ((opt fun ne => eqSem m ag (f ne)) w sa.1 sb.1)
      ((opt fun ne => eqSem m ag (x ne)) w sa.2 sb.2)
  | .defeq_app_ev _ _ _ _ _ _ _ _ f x _ _ =>
    exact fun w sa sb => DefEq.app_sound ((opt fun ne => eqSem m ag (f ne)) w sa.1 sb.1)
      ((opt fun ne => eqSem m ag (x ne)) w sa.2 sb.2)
  | .defeq_pi _ _ _ _ _ _ _ _ _ dom fl fr hs ht body _ =>
    exact piEq (opt fun ne => eqSem m ag (dom ne)) fl fr hs ht (opt fun ne => eqSem m ag (body ne))
  | .defeq_lam _ _ _ _ _ _ _ _ _ dom fl fr hs ht body _ _ _ hu hv types _ =>
    exact lamEq (opt fun ne => eqSem m ag (dom ne)) fl fr hs ht (opt fun ne => eqSem m ag (body ne))
      hu hv (fun ne => checkSem m ag (hu ne)) (fun ne => checkSem m ag (hv ne))
      (fun ne => opt fun une => eqSem m ag (types ne une))
  | .defeq_eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ nl fi rp dom fl fr hs body _ _ _ hu hv types nf out =>
    exact etaEq ag nf nl out.2.1 fi (inferSem m ag fi) rp (opt fun ne => eqSem m ag (dom ne))
      fl fr hs (opt fun ne => eqSem m ag (body ne)) hu (checkSem m ag hu) hv (opt fun ne => eqSem m ag (types ne))
  | .defeq_irrel _ _ _ _ _ _ _ _ _ _ ha hp redP hz .. =>
    intro w sa _
    exact DefEq.proofIrrel_sound (inferSem m ag ha w sa).1
      ((inferSem m ag hp w (inferScope ha _ sa)).2 _ redP (zeroLevel _ _ _ hz))
  | .defeq_sort _ _ _ _ _ hl hr _ =>
    intro w _ _ _ _ σ _ _ _ _ _ _
    simp only [term, eval_sort, readLevel, normValue _ hl, normValue _ hr]
  | .defeq_const _ _ _ _ _ _ hs _ =>
    intro w _ _ _ _ σ _ _ _ _ _ _
    simp only [term, eval_const, List.map_map, Function.comp_def, readLevel, arrayValue _ hs]
termination_by structural h
end

end VLean.CoreSoundness
