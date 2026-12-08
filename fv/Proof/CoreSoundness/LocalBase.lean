import Proof.CoreSoundness.ErasedRows
import Proof.CoreSoundness.LocalTerms
import Lean.Elab.Tactic

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core
open VLean.Core.Recursive (Fact BaseRowSchema BaseConditions Derivation)
open Primitive

abbrev Filter (K : Nat → Prop) (P : Fact → Prop) (f : Fact) := P f ∧ Subjects K f
abbrev Produces (K : Nat → Prop) (P : Fact → Prop) := ∀ f, P f → Subjects K f → Output K f
def basePolicy : Bool → BaseConditions
  | false => Core.Recursive.transcribedBase
  | true => Core.Recursive.basePremises

variable {s : Environment} {K A : Nat → Prop} {P : Fact → Prop}

theorem redOut (h : Produces K P) {a b : Expr} (r : P (.red a b)) : Kept K a → Kept K b := h _ r
theorem checkOut (h : Produces K P) {a b : Expr} (r : P (.check a b)) : Kept K a → Kept K b := h _ r
theorem inferOut (h : Produces K P) {a b : Expr} (r : P (.infer a b)) : Kept K a → Kept K b := h _ r
theorem optionalOut (h : Produces K P) {a b : Expr} (r : a = b ∨ P (.red a b)) (k : Kept K a) : Kept K b := by
  rcases r with rfl | r
  exact k
  exact redOut h r k

theorem opt {a b : Expr} (r : a = b ∨ P (.red a b)) (k : Kept K a) :
    a = b ∨ Filter K P (.red a b) := r.imp_right (fun step => ⟨step,k⟩)

theorem optIfRead {a b : Expr} (r : a = b ∨ P (.red a b)) (k : a ≠ b → Kept K a) :
    a = b ∨ Filter K P (.red a b) := by
  by_cases same : a = b
  · exact .inl same
  · exact opt r (k same)

private theorem reads {flags : ReadFlags} {arg w : Expr} {lit : Literal}
    (h : flags.steps (Core.Recursive.Red P) arg lit.expr w) (k : Kept K arg) :
    flags.steps (Core.Recursive.Red (Filter K P)) arg lit.expr w := by
  intro b on
  exact ⟨h b on, by cases b <;> first | exact k | trivial⟩

private theorem safety {a b : Expr} {need : Prop}
    (h : safePremise (Core.Recursive.NatSafe P) a b need) (k : Kept K a) :
    safePremise (Core.Recursive.NatSafe (Filter K P)) a b need := h.imp_left (fun step => ⟨step,k⟩)

private theorem sides {a b x y : Expr} {env : Environment} {strict : Bool}
    (h : congruenceSides env (Core.Recursive.NatSafe P) (Core.Recursive.Normal P) a b x y strict)
    (ka : Kept K a) (kb : Kept K b) :
    congruenceSides env (Core.Recursive.NatSafe (Filter K P)) (Core.Recursive.Normal (Filter K P)) a b x y strict :=
  ⟨safety h.1 ka,safety h.2.1 kb,fun k => ⟨h.2.2.1 k,ka⟩,fun k => ⟨h.2.2.2 k,kb⟩⟩

private theorem lam {b : Bool} {x y : Expr} {strict : Bool} (prod : Produces K P)
    (h : (basePolicy b).lam P x y strict) (kx : Kept K x) (ky : Kept K y) :
    (basePolicy b).lam (Filter K P) x y strict := by
  cases b
  · trivial
  · obtain ⟨u,v,m,hu,hv,eq⟩ := h
    exact ⟨u,v,m,fun ne => ⟨hu ne,kx⟩,fun ne => ⟨hv ne,ky⟩,
      fun ne diff => ⟨eq ne diff,checkOut prod (hu ne) kx,checkOut prod (hv ne) ky⟩⟩

private theorem eta {b : Bool} {x cod dom : Expr} {d : Nat} {strict : Bool} (prod : Produces K P)
    (h : (basePolicy b).eta P x cod dom d strict) (kx : Kept K x) (kc : Kept K cod) (kd : Kept K dom) :
    (basePolicy b).eta (Filter K P) x cod dom d strict := by
  cases b
  · trivial
  · obtain ⟨u,v,m,hu,op,eq⟩ := h
    exact ⟨u,v,m,⟨hu,kx⟩,op,fun diff => ⟨eq diff,checkOut prod hu kx,openKept op kc kd⟩⟩

private theorem natPin (cl : ClosedBase s K) {c p : Nat} {t : Expr} {b : Bool}
    (ad : s.natCtorAddress c = some b) (typed : s.constType c 0 t p) : K c :=
  cl.pinned _ _ _ _ (.inl ⟨rfl,.inr (.inl ⟨b,ad⟩)⟩) typed
private theorem boolPin (cl : ClosedBase s K) {c p : Nat} {t : Expr} {b : Bool}
    (ad : s.boolCtorAddress c = some b) (typed : s.constType c 0 t p) : K c :=
  cl.pinned _ _ _ _ (.inl ⟨rfl,.inr (.inr (.inl ⟨b,ad⟩))⟩) typed
private theorem formerPin (cl : ClosedBase s K) {c p : Nat} {t : Expr}
    (ad : s.natAddress c = true) (typed : s.constType c 0 t p) : K c :=
  cl.pinned _ _ _ _ (.inl ⟨rfl,.inl ad⟩) typed
private theorem stringPin (cl : ClosedBase s K) {c p : Nat} {t : Expr}
    (ad : s.stringAddress c = some .stringType) (typed : s.constType c 0 t p) : K c :=
  cl.pinned _ _ _ _ (.inl ⟨rfl,.inr (.inr (.inr (.inl ad)))⟩) typed

private def pinArity : StringPin → Nat
  | .listNil | .listCons => 1
  | _ => 0

private theorem stringHead (cl : ClosedBase s K) (sub : ∀ i, K i → A i)
    {c p : Nat} {pin : StringPin} (h : stringConstant s c pin (pinArity pin) p) :
    K c ∧ stringConstant (source s A) c pin (pinArity pin) p := by
  have kept : K c := cl.pinned _ _ _ _ (by cases pin <;> simp_all [ImplicitPin,stringConstant,pinArity]) h.2
  exact ⟨kept,h.1,sub _ kept,h.2⟩

private theorem packing (cl : ClosedBase s K) (sub : ∀ i, K i → A i) {b : Bool}
    (h : NatCtorSlot s b) : NatCtorSlot (source s A) b := by
  obtain ⟨c,p,t,ad,ty⟩ := h
  exact ⟨c,p,t,ad,sub _ (natPin cl ad ty),ty⟩

private theorem stringSlot (cl : ClosedBase s K) (sub : ∀ i, K i → A i) {pin : StringPin}
    (h : StringSlot s pin (pinArity pin)) :
    StringSlot (source s A) pin (pinArity pin) := by
  obtain ⟨c,p,head⟩ := h
  exact ⟨c,p,(stringHead cl sub head).2⟩

private theorem support (cl : ClosedBase s K) (sub : ∀ i, K i → A i) (b : Bool) :
    ((basePolicy b).packing s → (basePolicy b).packing (source s A)) ∧
    ((basePolicy b).natural s → (basePolicy b).natural (source s A)) ∧
    ((basePolicy b).string s → (basePolicy b).string (source s A)) := by
  cases b
  · exact ⟨id,id,id⟩
  · have nat (h : NatSlots s) : NatSlots (source s A) := ⟨packing cl sub h.1,packing cl sub h.2⟩
    exact ⟨packing cl sub,nat,fun ⟨n,o,l,c,f⟩ => ⟨nat n,stringSlot cl sub o,stringSlot cl sub l,
      stringSlot cl sub c,stringSlot cl sub f⟩⟩

private theorem characters (cl : ClosedBase s K) (sub : ∀ i, K i → A i)
    {str : String} {i : Nat} {xs : Expr} (h : StringList s str i xs) :
    Kept K xs ∧ StringList (source s A) str i xs := by
  induction h with
  | string_list_nil _ _ _ _ _ last hn hc =>
    obtain ⟨kn,hn⟩ := stringHead cl sub hn
    obtain ⟨kc,hc⟩ := stringHead cl sub hc
    exact ⟨⟨kn,kc⟩,.string_list_nil _ _ _ _ _ last hn hc⟩
  | string_list_cons _ _ _ _ _ _ _ _ _ _ cons char ofNat scalar ih =>
    obtain ⟨ks,hs⟩ := stringHead cl sub cons
    obtain ⟨kc,hc⟩ := stringHead cl sub char
    obtain ⟨kf,hf⟩ := stringHead cl sub ofNat
    exact ⟨⟨⟨⟨ks,kc⟩,kf,trivial⟩,ih.1⟩,.string_list_cons _ _ _ _ _ _ _ _ _ ih.2 hs hc hf scalar⟩

private theorem shape {e : Expr} (h : Shape s e) : Shape (source s A) e := by
  cases h with
  | shape_const => apply Shape.shape_const <;> assumption
  | shape_other => apply Shape.shape_other <;> assumption

-- In a replay the data columns are the original row's columns. Reuse each proof
-- column whose type is unchanged and expose only the filtered bus reads as goals.
open Lean Elab Tactic Meta in
local elab "replayBase" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← goal.getType
  let name := (← getMainTag).getString!
  let ctorName := ``BaseRowSchema |>.str name
  let ctor ← getConstInfoCtor ctorName
  let args := t.getAppArgs
  let mut term := mkAppN (mkConst ctorName) (args.extract 0 ctor.numParams)
  let fields := (← getLCtx).getFVarIds
  let start := fields.size - 1 - ctor.numFields
  let mut goals := #[]
  for j in [:ctor.numFields] do
    let .forallE _ domain _ _ ← whnf (← inferType term) | throwError "expected a row operand"
    let original := mkFVar fields[start+j]!
    if ← isDefEq (← inferType original) domain then
      term := mkApp term original
    else
      let g ← mkFreshExprSyntheticOpaqueMVar domain
      goals := goals.push g.mvarId!
      term := mkApp term g
  goal.assign term
  replaceMainGoal goals.toList

theorem baseOut {b : Bool} {f : Fact} (cl : ClosedBase s K) (h : Produces K P)
    (row : BaseRowSchema s (basePolicy b) P f) (k : Subjects K f) : Output K f := by
  cases row
  all_goals try trivial
  case red_beta op _ => exact openKept op k.1.2 k.2
  case red_zeta op _ => exact openKept op k.2.2 k.2.1
  case red_app step _ => exact ⟨redOut h step k.1,k.2⟩
  case red_trans first second _ => exact redOut h second (redOut h first k)
  case red_delta => exact levelsKept (by assumption) (cl.value _ _ _ k (by assumption))
  case red_delta_nat_left | red_delta_nat_right =>
    exact ⟨⟨cl.value _ _ _ k.1.1 (by assumption),k.1.2⟩,k.2⟩
  case red_nat_zero => exact natPin cl (by assumption) (by assumption)
  case red_nat_succ => exact ⟨natPin cl (by assumption) (by assumption),trivial⟩
  case red_nat_beq_true | red_nat_beq_less | red_nat_beq_greater | red_nat_ble_true | red_nat_ble_false =>
    exact boolPin cl (by assumption) (by assumption)
  case nat_safe_red step _ => exact redOut h step k
  case nat_safe_stuck => exact k.2
  case check_string | infer_string => exact stringPin cl (by assumption) (by assumption)
  case check_nat | infer_nat => exact formerPin cl (by assumption) (by assumption)
  case check_const | infer_const => exact levelsKept (by assumption) (cl.type _ _ _ _ k (by assumption))
  case check_app f x ft a body argType out fn pi _ _ inst _ =>
    exact openKept inst (optionalOut h pi (checkOut h fn k.1)).2 k.2
  case check_app_open f x ft a body argType out fn pi _ _ _ inst _ =>
    exact openKept inst (optionalOut h pi (checkOut h fn k.1)).2 k.2
  case infer_app f x ft a body out fn pi inst _ =>
    exact openKept inst (optionalOut h pi (inferOut h fn k.1)).2 k.2
  case check_lam op _ _ body abs _ _ =>
    exact ⟨k.1,absKept abs (checkOut h body (openKept op k.2 k.1))⟩
  case infer_lam op body abs _ _ =>
    exact ⟨k.1,absKept abs (inferOut h body (openKept op k.2 k.1))⟩
  case check_let op _ _ _ _ body _ =>
    exact checkOut h body (openKept op k.2.2 k.2.1)
  case infer_let op body _ => exact inferOut h body (openKept op k.2.2 k.2.1)
  case infer_check ck _ => exact checkOut h ck k
  case string_expand chars head _ =>
    exact ⟨(stringHead cl (fun i (h : K i) => h) head).1,(characters cl (fun i (h : K i) => h) chars).1⟩

private theorem keepReduct {a b : Expr} {flag : Bool} (h : Produces K P)
    (step : flag = true → P (.red a b)) (skip : flag = false → a = b) (k : Kept K a) : Kept K b := by
  cases flag
  · exact skip rfl ▸ k
  · exact redOut h (step rfl) k

private theorem spineHead {e t : Expr} {xs : List Expr} (sp : Spine e t xs) (k : Kept K e) :
    Kept K t := (spineKept sp k).1

-- The explicit keep lemmas follow the data flow from the subjects to derived
-- types, reducts and opened bodies. The row operands themselves stay fixed.
set_option maxHeartbeats 2500000 in
theorem baseReplay {b : Bool} {f : Fact} (cl : ClosedBase s K) (sub : ∀ i, K i → A i)
    (prod : Produces K P) (row : BaseRowSchema s (basePolicy b) P f) :
    Subjects K f → BaseRowSchema (source s A) (basePolicy b) (Filter K P) f := by
  obtain ⟨pack,nat,str⟩ := support cl sub b
  have typ := cl.type
  have val := cl.value
  have ro := @redOut K P prod
  have co := @checkOut K P prod
  have io := @inferOut K P prod
  have optional := @optionalOut K P prod
  have expansion (str : String) (e : Expr) (step : P (.expansion str e)) : Kept K e := prod _ step trivial
  have np := @natPin s K cl
  have bp := @boolPin s K cl
  have fp := @formerPin s K cl
  have sp := @stringPin s K cl
  cases row <;> intro k <;> replayBase
  all_goals first
    | exact shape (by assumption)
    | apply pack; assumption
    | apply nat; assumption
    | apply str; assumption
    | apply reads (by assumption)
    | apply sides (by assumption)
    | apply safety (by assumption)
    | apply optIfRead (by assumption)
    | apply lam prod (by assumption)
    | apply eta prod (by assumption)
    | exact (stringHead cl sub (by assumption)).2
    | exact (characters cl sub (by assumption)).2
    | skip
  all_goals (try intros)
  all_goals try (apply shape; solve_by_elim)
  all_goals try (change P (.normal _ _) ∧ _; constructor; solve_by_elim)
  all_goals (try simp only [Environment.isDefOrThm,source,Filter,Subjects,Primitive.app₂,Primitive.Literal.expr,Kept,
    Core.Recursive.Red, Core.Recursive.Check, Core.Recursive.Infer, Core.Recursive.Stuck,
    Core.Recursive.DefEq, Core.Recursive.Normal, Core.Recursive.StringExpansion] at *)
  all_goals try (solve | grind only)
  all_goals try (solve | grind only [= Kept, openKept, spineHead])
  all_goals
    have folded := @foldKept K
    have spined := @spineKept K
    have selected {x : Expr} {xs ys : List Expr} : All K (xs ++ [x] ++ ys) → Kept K x :=
      fun kept => kept _ (by simp)
    have reduced {a b : Expr} {flag : Bool} := @keepReduct K P a b flag prod
    try (solve | grind only [= Kept, openKept])
theorem replayBaseTree (s : Environment) (K A : Nat → Prop) (b : Bool) (cl : ClosedBase s K)
    (sub : ∀ i, K i → A i) {f : Fact} (tree : Derivation (BaseRowSchema s (basePolicy b)) f) :
    Subjects K f → Output K f ∧ Derivation (BaseRowSchema (source s A) (basePolicy b)) f := by
  induction tree with
  | step inputs row _ ih =>
    intro k
    have prod : Produces K inputs := fun i h u => (ih i h u).1
    exact ⟨baseOut cl prod row k,.step (Filter K inputs) (baseReplay cl sub prod row k)
      (fun i ⟨h,u⟩ => (ih i h u).2)⟩

end VLean.CoreSoundness.Locality
