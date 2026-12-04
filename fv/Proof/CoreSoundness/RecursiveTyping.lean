import Proof.CoreSoundness.LiteralSupport
import Proof.CoreSoundness.RecursiveEquality
set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive
open VLean.Core ConLeche.Model ConLeche.Model.Rules
open ConLeche.Sem (eval_sort eval_const)
open VLean.Core.Recursive (Fact BaseRow)
open ConLeche.Rules (Grade)
variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {facts : Fact → Prop} {e t : Expr}

private theorem applicationScope {f x ft a b out : Expr} (ih : ScopeResult f ft)
    (toPi : ScopeResult ft (.pi a b)) (op : Inst b [x] 0 out) : ScopeResult (.app f x) out := by
  intro P sc
  exact substScope op _ (toPi _ (ih _ sc.1)).2 (by simpa using sc.2)

private theorem fullApplication {f x ft a b xt out : Expr}
    (cf : ScopeResult f ft) (cx : ScopeResult x xt) (pi : Reduced m n φ ft (.pi a b))
    (op : Inst b [x] 0 out) (fn : TypingValue m n φ .full f ft) (arg : TypingValue m n φ .full x xt)
    (dom : Related m n φ xt a) : TypingValue m n φ .full (.app f x) out := by
  apply ordinaryType rfl (applicationScope cf pi.scope op)
  intro w sc
  rw [instOne op]
  exact Infer.app_sound (fn w sc.1).1 (pi.value w (cf _ sc.1)) (arg w sc.2).1
    (dom w (cx _ sc.2) (pi.scope _ (cf _ sc.1)).1)

private theorem tail {a b c : Expr} {present : Bool} (hr : Reduced m n φ a b)
    (endEq : present = false → b = c) (ih : present = true → Related m n φ b c) :
    Related m n φ a c := by
  intro w sa sc
  apply DefEq.redL_sound (hr.value w sa)
  cases present with
  | false => rw [endEq rfl]; exact DefEq.refl_sound
  | true => exact ih rfl w (hr.scope _ sa) sc

theorem checkRow (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (ih : ∀ {f}, facts f → Motive m n φ f) (h : BaseRow s binderConditions facts (.check e t)) :
    Motive m n φ (.check e t) := by
  have optional {a b : Expr} (h : a = b ∨ Core.Recursive.Red facts a b) : Reduced m n φ a b :=
    Reduced.orEq (red := Core.Recursive.Red facts) (fun h => ih (f := .red _ _) h) h
  have scope : ScopeResult e t := by
    cases h with
    | check_app => exact applicationScope (ih (by assumption : facts (.check _ _))).1 (optional (by assumption)).scope (by assumption)
    | check_app_open => exact applicationScope (ih (by assumption : facts (.check _ _))).1 (optional (by assumption)).scope (by assumption)
    | check_lam => apply lamScope (by assumption) (by assumption) (ih (by assumption : facts (.check _ _))).1 (by assumption) (by assumption)
    | check_let => apply letScope (by assumption) (ih (by assumption : facts (.check _ _))).1
    | check_const => intro _ _; exact closedScope _ (universeClosed (by assumption))
    | check_fvar => exact fun _ sc => sc.2.2
    | _ => exact fun _ _ => trivial
  refine ⟨scope,?_⟩
  cases h with
  | check_string lit c _ t pin decl support _ =>
    have name := ag.stringLookup _ _ _ pin decl
    have stored := LiteralSupport.stringStored m ag (by assumption)
    apply ordinaryType rfl scope
    intro w _
    have sem := Infer.strLit_sound (φ := φ) (d := w.depth) (s := lit) m
      (ConLeche.strLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored)
    simpa only [term, List.map_nil, name] using sem.toSem (g := .full)
  | check_nat lit c _ t _ pin decl support _ =>
    have name := ag.natLookup _ _ _ pin decl
    have stored := LiteralSupport.natStored m ag (by assumption)
    apply ordinaryType rfl scope
    intro w _
    have sem := Infer.natLit_sound (φ := φ) (d := w.depth) (n := lit) m
      (ConLeche.natLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored)
    simpa only [term, List.map_nil, name] using sem.toSem (g := .full)
  | check_fvar _ _ _ =>
    exact ordinaryType rfl scope fun w s => Infer.fvar_sound (w.below _ s.1)
  | check_sort _ _ => exact ordinaryType rfl scope fun _ _ => Infer.sort_sound
  | check_const _ _ _ _ _ _ ar decl sub lb =>
    exact ordinaryType rfl scope fun w _ => storedType m ag _ w.depth ar decl sub lb.2
  | check_app _ _ _ _ _ _ _ f pi x eq op _ =>
    exact fullApplication (ih f).1 (ih x).1 (optional pi) op (ih f).2 (ih x).2 (opt fun ne => ih (eq ne))
  | check_app_open _ _ _ _ _ _ _ f pi x eq _ op _ =>
    exact fullApplication (ih f).1 (ih x).1 (optional pi) op (ih f).2 (ih x).2 (opt fun ne => ih (eq ne))
  | check_pi _ _ _ _ _ _ _ _ _ fr op dom ds body bs combine _ =>
    exact piType fr op (optional ds) (optional bs) combine (ih dom).1 (ih body).1 (ih dom).2 (ih body).2
  | check_lam a b o t out _ d _ fr op dom sort body ab bd _ =>
    apply ordinaryType rfl scope
    intro w sc
    obtain ⟨eq,so⟩ := openAt w n op sc.2 sc.1 (Nat.max_le.mp fr).2 (Nat.max_le.mp fr).1
    have eab := abstractAt w n ab ((ih body).1 _ so) bd
    exact (show InferSemFull _ _ _ _ _ from by
      change InferSemFull _ _ _ (.lam _ _) (.forallE _ (term n w.index out))
      rw [eab]
      apply Infer.lam_sound ((ih dom).2 w sc.1).1 ((optional sort).value w ((ih dom).1 _ sc.1))
      rw [← eq]; exact ((ih body).2 (w.bind d) so).1)
  | check_let _ _ _ _ _ _ _ _ op _ _ val _ body _ =>
    apply ordinaryType rfl scope
    intro w sc
    have so := substScope op _ sc.2.2 (by simpa using sc.2.1)
    exact Infer.letE_sound ((ih val).2 w sc.2.1).1
      (instOne op n w.index ▸ ((ih body).2 w so).1)

theorem inferRow (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (ih : ∀ {f}, facts f → Motive m n φ f) (h : BaseRow s binderConditions facts (.infer e t)) :
    Motive m n φ (.infer e t) := by
  have optional {a b : Expr} (h : a = b ∨ Core.Recursive.Red facts a b) : Reduced m n φ a b :=
    Reduced.orEq (red := Core.Recursive.Red facts) (fun h => ih (f := .red _ _) h) h
  have scope : ScopeResult e t := by
    cases h with
    | infer_app => exact applicationScope (ih (by assumption : facts (.infer _ _))).1 (optional (by assumption)).scope (by assumption)
    | infer_lam => apply lamScope (by assumption) (by assumption) (ih (by assumption : facts (.infer _ _))).1 (by assumption) (by assumption)
    | infer_let => apply letScope (by assumption) (ih (by assumption : facts (.infer _ _))).1
    | infer_check _ _ ch _ => exact (ih ch).1
    | infer_const => intro _ _; exact closedScope _ (universeClosed (by assumption))
    | infer_fvar => exact fun _ sc => sc.2.2
    | _ => exact fun _ _ => trivial
  refine ⟨scope,?_⟩
  cases h with
  | infer_string lit c _ t pin decl support _ =>
    have name := ag.stringLookup _ _ _ pin decl
    have stored := LiteralSupport.stringStored m ag (by assumption)
    apply ordinaryType rfl scope
    intro w _
    have sem := Infer.strLit_sound (φ := φ) (d := w.depth) (s := lit) m
      (ConLeche.strLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored)
    simpa only [term, List.map_nil, name] using sem.toSem (g := .io)
  | infer_nat lit c _ t _ pin decl support _ =>
    have name := ag.natLookup _ _ _ pin decl
    have stored := LiteralSupport.natStored m ag (by assumption)
    apply ordinaryType rfl scope
    intro w _
    have sem := Infer.natLit_sound (φ := φ) (d := w.depth) (n := lit) m
      (ConLeche.natLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds stored)
    simpa only [term, List.map_nil, name] using sem.toSem (g := .io)
  | infer_fvar _ _ _ =>
    exact ordinaryType rfl scope fun w s => (Infer.fvar_sound (w.below _ s.1)).toIO
  | infer_sort _ _ => exact ordinaryType rfl scope fun _ _ => Infer.sort_sound.toIO
  | infer_const _ _ _ _ _ _ ar decl sub lb =>
    exact ordinaryType rfl scope fun w _ => (storedType m ag _ w.depth ar decl sub lb.2).toIO
  | infer_app _ _ _ _ _ _ fn pi op _ =>
    apply ordinaryType rfl scope
    intro w sc
    rw [instOne op]
    exact Grades.appSoundIO ((ih fn).2 w sc.1).1 ((optional pi).value w ((ih fn).1 _ sc.1)) (fun _ _ h => congrArg (term n w.index) ((optional pi).pi h))
  | infer_pi _ _ _ _ _ _ _ _ _ fr op dom ds body bs combine _ =>
    exact piType fr op (optional ds) (optional bs) combine (ih dom).1 (ih body).1 (ih dom).2 (ih body).2
  | infer_lam a b o t out d fr op body ab bd _ =>
    apply ordinaryType rfl scope
    intro w sc
    obtain ⟨eq,so⟩ := openAt w n op sc.2 sc.1 (Nat.max_le.mp fr).2 (Nat.max_le.mp fr).1
    change InferSemIO _ _ _ (.lam _ _) (.forallE _ (term n w.index out))
    rw [abstractAt w n ab ((ih body).1 _ so) bd]
    apply Infer.lam_soundIO
    rw [← eq]; exact ((ih body).2 (w.bind d) so).1
  | infer_let _ _ _ _ _ op body _ =>
    apply ordinaryType rfl scope
    intro w sc
    have so := substScope op _ sc.2.2 (by simpa using sc.2.1)
    apply Infer.letE_soundG (g := .io) (tv := .sort .zero) (fun h => nomatch h)
    rw [← instOne op n w.index]
    exact ((ih body).2 w so).1
  | infer_check _ _ ch _ =>
    intro w sc
    have res := (ih ch).2 w sc
    exact ⟨InferSemFull.toIO res.1, res.2⟩

theorem defeqRow (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (ih : ∀ {f}, facts f → Motive m n φ f) {mode : Bool} (h : BaseRow s binderConditions facts (.defeq e t mode)) :
    Motive m n φ (.defeq e t mode) := by
  have optional {a b : Expr} (h : a = b ∨ Core.Recursive.Red facts a b) : Reduced m n φ a b :=
    Reduced.orEq (red := Core.Recursive.Red facts) (fun h => ih (f := .red _ _) h) h
  cases h with
  | defeq_delta_nat c p v t a b _ _ args strict mode cls bin val decl op sp _ rest =>
    intro w sa sb
    rw [← sp] at sa ⊢
    apply DefEq.redL_sound (applyArgs n w.index w.depth (primitiveDelta m ag _ _ cls bin val decl op) args)
    exact (opt fun ne => ih (rest ne)) w (replaceHeadScope args sa (closedScope v (universeClosed op))) sb
  | defeq_proj _ _ _ _ _ _ targets _ _ _ =>
    exact fun w sx sy => DefEq.proj_sound ((opt fun ne => ih (targets ne)) w sx sy)
  | defeq_string _ _ _ _ _ _ _ _ exp _ step rest _ =>
    intro w _ sb
    apply DefEq.redL_sound Red.strLit_soundU.cond
    rw [← (ih exp).2 w.index]
    exact DefEq.redL_sound ((optional step).value w (closedScope _ (ih exp).1))
      ((opt fun ne => ih (rest ne)) w ((optional step).scope _ (closedScope _ (ih exp).1)) sb)
  | defeq_symm _ _ _ _ rev _ => exact fun w sa sb => DefEq.symm_sound (ih rev w sb sa)
  | defeq_red _ _ _ _ _ _ step rest done _ _ =>
    exact tail (ih step) done fun yes => ih (rest yes)
  | defeq_red_ev _ _ _ _ _ _ _ _ _ _ _ _ _ step rest done =>
    exact tail (ih step) done fun yes => ih (rest yes)
  | defeq_app _ _ _ _ _ _ f x _ _ _ =>
    exact fun w sa sb => DefEq.app_sound ((opt fun ne => ih (f ne)) w sa.1 sb.1)
      ((opt fun ne => ih (x ne)) w sa.2 sb.2)
  | defeq_app_ev _ _ _ _ _ _ _ _ f x _ _ =>
    exact fun w sa sb => DefEq.app_sound ((opt fun ne => ih (f ne)) w sa.1 sb.1)
      ((opt fun ne => ih (x ne)) w sa.2 sb.2)
  | defeq_pi _ _ _ _ _ _ _ _ _ dom fl fr hs ht body _ =>
    exact piEq (opt fun ne => ih (dom ne)) fl fr hs ht (opt fun ne => ih (body ne))
  | defeq_lam _ _ _ _ _ _ _ _ _ dom fl fr hs ht body binder _ =>
    obtain ⟨_,_,_,hu,hv,types⟩ := binder
    exact lamEq (opt fun ne => ih (dom ne)) fl fr hs ht (opt fun ne => ih (body ne))
      (fun ne => (ih (hu ne)).1) (fun ne => (ih (hv ne)).1) (fun ne => (ih (hu ne)).2) (fun ne => (ih (hv ne)).2)
      (fun ne => opt fun une => ih (types ne une))
  | defeq_eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ nl fi rp dom fl fr hs body binder nf out =>
    obtain ⟨_,_,_,hu,hv,types⟩ := binder
    exact etaEq (fun r => ih nf rfl r nl out.2.1) (ih fi).1 (ih fi).2 (optional rp) (opt fun ne => ih (dom ne))
      fl fr hs (opt fun ne => ih (body ne)) (ih hu).1 (ih hu).2 hv (opt fun ne => ih (types ne))
  | defeq_irrel _ _ _ _ _ _ _ _ _ _ ha hp redP hz =>
    intro w sa _
    exact DefEq.proofIrrel_sound ((ih ha).2 w sa).1
      (((ih hp).2 w ((ih ha).1 _ sa)).2 _ (optional redP) (zeroLevel _ _ _ hz))
  | defeq_sort _ _ _ _ _ hl hr _ =>
    intro w _ _ _ _ σ _ _ _ _ _ _
    simp only [term, eval_sort, readLevel, normValue _ hl, normValue _ hr]
  | defeq_const _ _ _ _ _ _ hs _ =>
    intro w _ _ _ _ σ _ _ _ _ _ _
    simp only [term, eval_const, List.map_map, Function.comp_def, readLevel, arrayValue _ hs]

end VLean.CoreSoundness.Recursive
