import Proof.Families.NormalizedFormer
import Proof.Families.SharedFormerTelescope
import Proof.Families.FormerDomainBounds

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Sem ConLeche.Model ConLeche.Model.Rules ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower

/-- Static scope and frame of each opened variable's annotation, under
the world of the variables before it. Unlike `SharedLocals`, this holds
even where an earlier domain is empty. -/
def BinderContext (n : Names) : World → List Expr → Prop
  | _, [] => True
  | w, .fvar d X :: xs => Scoped w.available X ∧ Frame w.depth (term n w.index X) ∧
      BinderContext n (w.bind d) xs
  | _, _ :: _ => False

theorem BinderContext.take {n : Names} {w : World} {xs : List Expr}
    (h : BinderContext n w xs) (p : Nat) : BinderContext n w (xs.take p) := by
  induction p generalizing xs w with
  | zero => trivial
  | succ p ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      cases x <;> try contradiction
      case fvar d A => exact ⟨h.1,h.2.1,ih h.2.2⟩

/-- The binder domains of a context are framed at consecutive depths. -/
theorem BinderContext.domainFrames {n : Names} {w : World} {xs : List Expr}
    (h : BinderContext n w xs) :
    ∀ k a, (binderDomains n w xs)[k]? = some a → Frame (w.depth + k) a := by
  induction xs generalizing w with
  | nil => simp [binderDomains]
  | cons x xs ih =>
    cases x <;> try contradiction
    case fvar d X =>
      rintro (_|k) a ha
      · simp only [binderDomains,List.getElem?_cons_zero,Option.some.injEq] at ha
        subst ha
        exact h.2.1
      · simp only [binderDomains,List.getElem?_cons_succ] at ha
        rw [show w.depth + (k+1) = (w.bind d).depth+k by change _ = w.depth+1+k; omega]
        exact ih h.2.2 k a ha

section
variable {V : Type _} [ConLeche.SetTheory V] {Γ : Context} {n : Names} {env : ConLeche.Env}
variable {annotations : Nat → Option Nat} {raw : Bool} {t z : Expr} {xs ds : List Expr} {u : Level}

private def reindex (w : World) : Reindexing :=
  ⟨w.available,w.index,w.depth,w.below,w.ordered⟩

private theorem redScope {a b : Expr} (red : Reduces Γ a b) (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) (P : Nat → Prop)
    (sa : Scoped P a) : Scoped P b := by
  rcases red with rfl | hr
  · exact sa
  · exact (Core.Recursive.fullSound (φ := fun _ => 0) m ag.environment ag.projection
      ag.projectionBodies ag.structureEta ag.recursor ag.recursorDomain ag.recursorK
      ag.quotientLift ag.quotientInd hr).scope P sa

/-- The binder context of an opening whose shared prefix already has one. -/
theorem OpensWith.sharedBinderContext {shared : Nat} (h : Opens annotations Γ raw shared t xs ds z)
    (m : EnvModel V env) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    (w : World) (sc : Scoped w.available t) (fr : Frame w.depth (term n w.index t))
    (prior : BinderContext n w (xs.take shared)) : BinderContext n w xs := by
  induction h generalizing w with
  | nil => trivial
  | @pi t A X B body z d shared xs ds head strip cv typed fresh variableScope _ inst _ ih =>
    have reduce : Reduces Γ t (.pi A B) := head.imp_right And.right
    have sp := redScope reduce m ag w.available sc
    have fp : Frame w.depth (term n w.index (.pi A B)) := by
      rcases reduce with rfl | red
      · exact fr
      · exact ((soundness V Γ.1 Γ.2 n env m (fun _ => 0) ag (reindex w)).1 _ _ red sc fr).1
    obtain ⟨fa,wb,bb,lb,_⟩ := Frame.binder (Or.inr rfl) fp
    have x : Scoped w.available X ∧ Frame w.depth (term n w.index X) ∧
        BinderContext n (w.bind d) (xs.take (shared-1)) := by
      cases shared with
      | zero =>
        obtain ⟨sx,fx,_⟩ := (strip rfl).context w n sp.1 fa
        exact ⟨sx,fx,trivial⟩
      | succ k => exact prior
    have fxBound : X.fvb ≤ d := variableScope.2.2.1
    obtain ⟨bodyEq,bodyScope⟩ := openAt (n := n) w inst sp.2 x.1 (Nat.max_le.mp fresh.2).2 fxBound
    have bodyFrame : Frame (w.bind d).depth (term n (w.bind d).index body) := by
      rw [bodyEq]; exact Frame.open x.2.1 wb bb lb
    exact ⟨x.1,x.2.1,ih (w.bind d) bodyScope bodyFrame x.2.2⟩

theorem OpensWith.binderContext (h : Opens annotations Γ raw 0 t xs ds z)
    (m : EnvModel V env) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    (w : World) (sc : Scoped w.available t) (fr : Frame w.depth (term n w.index t)) :
    BinderContext n w xs :=
  h.sharedBinderContext m ag w sc fr (by simp; trivial)

theorem OpensWith.domainFramesShared {shared : Nat} (h : Opens annotations Γ raw shared t xs ds z)
    (m : EnvModel V env) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    (w : World) (sc : Scoped w.available t) (fr : Frame w.depth (term n w.index t))
    (prior : BinderContext n w (xs.take shared)) :
    ∀ k a, (binderDomains n w xs)[k]? = some a → Frame (w.depth + k) a :=
  (h.sharedBinderContext m ag w sc fr prior).domainFrames

theorem OpensWith.formerValueShared {shared : Nat} (h : Opens annotations Γ raw shared t xs ds z)
    (endSort : Reduces Γ z (.sort u))
    (m : EnvModel V env) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    (φ : ConLeche.Name → Nat) (w : World) (σ : Nat → V)
    (formed : FormedAt m.M φ n w σ t) (params : SharedLocals m.M φ n w σ (xs.take shared)) :
    eval m.M φ σ ConLeche.ρ₀ (term n w.index t) =
      piTele (openTele m.M φ ConLeche.ρ₀ σ w.depth (binderDomains n w xs))
        (fun _ => univ ((level n u).eval φ)) :=
  (h.readSharedTelescope m ag φ w σ formed params
    (fun _ _ => univ ((level n u).eval φ)) (fun _ _ => True) fun w _ sc fr ok wt =>
    ⟨(endSort.readType (r := reindex w) m ag sc fr ok wt).2.2.2,trivial⟩).2.1

end

private theorem stripSortAbstract {k : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr}
    {u : ConLeche.Level} (st : e.stripPis k = some (ds,.sort u)) (d i : Nat) :
    ∃ qs, (e.abstract1 d i).stripPis k = some (qs,.sort u) := by
  induction k generalizing ds e i with
  | zero =>
    change some ([],e) = some (ds,.sort u) at st
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj st)
    exact ⟨[],rfl⟩
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a body =>
      obtain ⟨⟨qs,r⟩,hp,h⟩ := Option.map_eq_some_iff.mp st
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain ⟨tail,ht⟩ := ih hp (i+1)
      exact ⟨a.abstract1 d i :: tail, by simp only [ConLeche.Expr.abstract1,ConLeche.Expr.stripPis,ht]; rfl⟩

private theorem normalizedSpine (domains : List ConLeche.Expr) (u : ConLeche.Level) (i : Nat) :
    ∃ ds, (ConLeche.closeTelescope domains i (.sort u)).stripPis domains.length = some (ds,.sort u) := by
  induction domains generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons a rest ih =>
    obtain ⟨ds,h⟩ := ih (i+1)
    obtain ⟨xs,hs⟩ := stripSortAbstract h i 0
    exact ⟨a :: xs, by simp only [ConLeche.closeTelescope,List.length_cons,ConLeche.Expr.stripPis,hs]; rfl⟩

/-- `normalizedFormer` for an opening with a shared prefix. The prefix's
static binder context and, at every level assignment, its local
formation come from the opening that introduced those variables. -/
theorem normalizedFormerShared {annotations : Nat → Option Nat} {Γ : Context}
    {t z : Expr} {xs ds : List Expr} {u : Level} {shared : Nat}
    (h : Opens annotations Γ false shared t xs ds z)
    (terminal : Reduces Γ z (.sort u)) (n : Names) {V : Type _} [ConLeche.SetTheory V]
    {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (closed : t.fvb = 0 ∧ t.lbr = 0)
    (formation : ∀ φ, WellDenotedTy m.M φ ConLeche.σ₀ ConLeche.ρ₀ (term n id t))
    (context : BinderContext n emptyWorld (xs.take shared))
    (locals : ∀ φ, SharedLocals m.M φ n emptyWorld ConLeche.σ₀ (xs.take shared)) :
    let normalized := ConLeche.closeTelescope (binderDomains n emptyWorld xs) 0 (.sort (level n u))
    (∃ ps, normalized.stripPis xs.length = some (ps,.sort (level n u))) ∧
    ∀ φ, evalS m.M φ (term n id t) = evalS m.M φ normalized := by
  dsimp only
  constructor
  · rw [← h.binderCount n emptyWorld]
    exact normalizedSpine _ _ _
  · intro φ
    obtain ⟨fr,leaves⟩ := closedFrame n id 0 t closed.1 closed.2
    have sc := closedScope (P := emptyWorld.available) t closed.1
    have fit : FvarsOk m.M φ ConLeche.σ₀ (term n id t) := by
      intro l hl
      have empty := leaves (.sort .zero) l hl
      simp [ConLeche.Expr.fvarLeaves] at empty
    have eq := h.formerValueShared terminal m ag φ emptyWorld ConLeche.σ₀
      ⟨sc,fr,fit,formation φ⟩ (locals φ)
    refine eq.trans ?_
    symm
    apply eval_closeTelescope
    apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
    intro k a mem
    have f := h.domainFramesShared m ag emptyWorld sc fr context k a mem
    exact ⟨f.1,f.2.1⟩

private theorem openedSort {Γ : Context} {ann : Nat → Option Nat} {raw : Bool} {p : Nat}
    {t z : Expr} {xs ds : List Expr} {u w : Level} {k : Nat}
    (opening : Opens ann Γ raw p t xs ds z) (shape : PiTail t k (.sort u))
    (endSort : Reduces Γ z (.sort w)) : k = xs.length ∧ u = w := by
  induction opening generalizing k with
  | nil t _ =>
    rcases endSort with h | red
    · subst t
      cases shape
      exact ⟨rfl,rfl⟩
    · cases shape with
      | pi_tail_nil => exact (Core.Examples.Inversion.noSort red).elim
      | pi_tail_step => exact (VLean.TermAdmission.noPiRed red).elim
  | @pi t A X B body z d shared xs ds head _ _ _ _ _ _ inst tail ih =>
    have eq : t = .pi A B := by
      rcases head with h | ⟨_,red⟩
      · exact h
      · cases shape with
        | pi_tail_nil => exact (Core.Examples.Inversion.noSort red).elim
        | pi_tail_step => exact (VLean.TermAdmission.noPiRed red).elim
    subst t
    cases shape with
    | pi_tail_step _ _ _ _ next =>
      obtain ⟨count,levelEq⟩ := ih (VLean.TermAdmission.piTailSubst next inst) endSort
      exact ⟨congrArg Nat.succ count,levelEq⟩

private theorem translatedSpine {t : Expr} {k : Nat} {u : Level} (sp : PiTail t k (.sort u))
    (n : Names) : ∃ ds, (term n id t).stripPis k = some (ds,.sort (level n u)) := by
  generalize eq : Expr.sort u = last at sp
  induction sp with
  | pi_tail_nil => rw [← eq]; exact ⟨[],rfl⟩
  | pi_tail_step a b _ k _ ih =>
    obtain ⟨ds,st⟩ := ih eq
    exact ⟨term n id a :: ds,by simp [term,ConLeche.Expr.stripPis,st]⟩

/-- `visibleFormer` for an opening with any shared prefix. -/
theorem visibleFormerShared {Γ : Context} {ann : Nat → Option Nat} {b : Block}
    {t shifted z : Expr} {xs ds : List Expr} {w : Level} {shared : Nat}
    (shift : LInst t (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false shared shifted xs ds z) (endSort : Reduces Γ z (.sort w))
    (n : Names) (visible : (ConLeche.formerResSort (term (declarationNames n (familyFormals b.numUniverses)) id t)).isSome) :
    ∃ qs, (term (declarationNames n (familyFormals b.numUniverses)) id t).stripPis xs.length =
      some (qs,.sort (level (declarationNames n b.recFormals) w)) := by
  obtain ⟨k,u,sp⟩ := visibleSpine _ _ visible
  obtain ⟨v,st⟩ := VLean.TermAdmission.shiftedFormer sp shift
  obtain ⟨rfl,rfl⟩ := openedSort opening st endSort
  rw [← translatedShift b n id shift]
  exact translatedSpine st _

/-- `normalizeFormer` for an opening with a shared prefix, read at the
recursor's level formals as the opening is. -/
theorem normalizeFormerShared {annotations : Nat → Option Nat} {Γ : Context} {b : Block} {member : Member}
    {shifted terminal : Expr} {params pd : List Expr} {w : Level} {k shared : Nat} (count : params.length = k)
    (formed : ∃ u, HasSort Γ member.former.type u) (closed : Closed b.numUniverses member.former.type)
    (subst : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens annotations Γ false shared shifted params pd terminal) (endSort : Reduces Γ terminal (.sort w))
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    (context : BinderContext (declarationNames n b.recFormals) emptyWorld (params.take shared))
    (locals : ∀ φ, SharedLocals m.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀
      (params.take shared)) :
    let cv := member.former.translate n (familyFormals b.numUniverses)
    let normalized := preparedFormer b n member.former.type params w
    let result := preparedLevel b n w
    ∃ domains, normalized.stripPis k = some (domains,.sort result) ∧
      (∀ φ, evalS m.M φ cv.type = evalS m.M φ normalized) ∧
      (ConLeche.formerDefHeaded cv = false → cv.type = normalized) := by
  intro cv normalized result
  let ps := familyFormals b.numUniverses
  let ns := declarationNames n b.recFormals
  let norm := ConLeche.closeTelescope (binderDomains ns emptyWorld params) 0 (.sort (level ns w))
  have instEq : term ns id shifted = cv.type := translatedShift b n id subst
  have shiftBounds {e e' : Expr} {us : List Level} (h : LInst e us e') :
      e'.fvb = e.fvb ∧ e'.lbr = e.lbr := by
    induction h <;> simp_all [Expr.lbr,Expr.fvb]
  have cb := shiftBounds subst
  obtain ⟨_,formed⟩ := formed
  have checked := formed.closedDenotation m (agreementsAtFormals (Γ := Γ) ag (familyFormals b.numUniverses)) closed
  obtain ⟨⟨ds,st⟩,ev⟩ := normalizedFormerShared opening endSort ns m (agreementsAtFormals (Γ := Γ) ag b.recFormals)
    ⟨cb.1.trans closed.1,cb.2.trans closed.2.1⟩ (fun φ => instEq.symm ▸ checked φ) context locals
  change norm.stripPis params.length = _ at st
  rw [count] at st
  rw [instEq] at ev
  let selected := if (ConLeche.formerResSort cv.type).isSome then cv.type else norm
  have declared : ConLeche.formerDefHeaded cv = false → cv.type = selected := by
    cases hr : ConLeche.formerResSort cv.type <;> simp [ConLeche.formerDefHeaded,selected,hr]
  have selectedSpine : ∃ doms, selected.stripPis k = some (doms,.sort (level ns w)) := by
    unfold selected
    split
    next h =>
      rw [← count]
      exact visibleFormerShared subst opening endSort n h
    next => exact ⟨ds,st⟩
  have selectedEval (φ) : evalS m.M φ cv.type = evalS m.M φ selected := by
    unfold selected
    split
    · rfl
    · exact ev φ
  obtain ⟨doms,hdoms⟩ := selectedSpine
  have bounded : cv.type.allLevelParamsDefined ps = true :=
    templateLevels n ps _ (by simpa [ps,familyFormals] using closed.2.2)
  have read (φ) : evalS m.M φ cv.type = evalS m.M φ normalized := by
    change _ = evalS _ _ (formalTerm ps selected)
    rw [show evalS m.M φ (formalTerm ps selected) = evalS m.M (restrictLv ps φ) selected from formalTerm_eval ..,
      ← selectedEval]
    exact eval_congr_φ (fun p hp => by simp [restrictLv,hp]) _ bounded
  have raw (h : ConLeche.formerDefHeaded cv = false) : cv.type = normalized := by
    change cv.type = formalTerm ps selected
    rw [← declared h,formalTerm_id ps cv.type bounded]
  have spine := formalTerm_spine hdoms ps
  exact ⟨_,spine,read,raw⟩

end VLean.Core.Families
