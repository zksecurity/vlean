import ConLeche.Kernel.CheckDecl

/-! Forms of a few specification functions that the kernel evaluates well,
each equal to the original. Some originals do not evaluate at all: those
defined by well-founded recursion, and the two range fields that read the
opaque hash word. The others are the recursions a check spends its time in.
They are written with the recursor, which costs one reduction a node, and
the substitutions return a subterm they leave unchanged. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open ConLeche

/-- `bif`, as one reduction. -/
scoped macro "pick " c:term " then " t:term " else " e:term : term =>
  `(Bool.rec (motive := fun _ => _) $e $t $c)

theorem pick_eq {α : Type} {c : Bool} {t e : α} : (pick c then t else e) = if c then t else e := by
  cases c <;> rfl

attribute [local simp] pick_eq

/-! ## Ranges of variables -/

private noncomputable def larger (m n : Nat) : Nat := pick Nat.ble m n then n else m

private theorem larger_eq (m n : Nat) : larger m n = max m n := by
  unfold larger
  by_cases h : m ≤ n
  · simp [Nat.ble_eq.mpr h, Nat.max_eq_right h]
  · simp [Bool.eq_false_iff.mpr (fun e => h (Nat.ble_eq.mp e)), Nat.max_eq_left (Nat.le_of_not_le h)]

/-- `Expr.bvarBound`. -/
noncomputable def bvarBound (e : Expr) : Nat :=
  Expr.rec (motive := fun _ => Nat) (fun i => i + 1) (fun _ _ _ => 0) (fun _ => 0) (fun _ _ => 0)
    (fun _ _ f a => larger f a) (fun _ _ t b => larger t (b - 1)) (fun _ _ t b => larger t (b - 1))
    (fun _ _ _ t v b => larger (larger t v) (b - 1)) (fun _ => 0) (fun _ _ _ e => e) e

theorem bvarBound_eq : @Expr.bvarBound = @bvarBound := by
  funext e
  unfold bvarBound
  induction e <;> simp_all [Expr.bvarBound, larger_eq]

/-- `Expr.fvarRange`. -/
noncomputable def fvarRange (e : Expr) : Nat :=
  Expr.rec (motive := fun _ => Nat) (fun _ => 0) (fun i _ _ => i + 1) (fun _ => 0) (fun _ _ => 0)
    (fun _ _ f a => larger f a) (fun _ _ t b => larger t b) (fun _ _ t b => larger t b)
    (fun _ _ _ t v b => larger (larger t v) b) (fun _ => 0) (fun _ _ _ e => e) e

theorem fvarRange_eq : @Expr.fvarRange = @fvarRange := by
  funext e
  unfold fvarRange
  induction e <;> simp_all [Expr.fvarRange, larger_eq]

theorem bvarB_eq : @Expr.bvarB = @bvarBound := (funext Expr.bvarB_eq).trans bvarBound_eq

theorem fvarB_eq : @Expr.fvarB = @fvarRange := (funext Expr.fvarB_eq).trans fvarRange_eq

/-- `Expr.hasFvar`. -/
noncomputable def hasFvar (e : Expr) : Bool :=
  Expr.rec (motive := fun _ => Bool) (fun _ => false) (fun _ _ _ => true) (fun _ => false) (fun _ _ => false)
    (fun _ _ f a => pick f then true else a) (fun _ _ t b => pick t then true else b)
    (fun _ _ t b => pick t then true else b)
    (fun _ _ _ t v b => pick t then true else pick v then true else b) (fun _ => false) (fun _ _ _ e => e) e

theorem hasFvar_eq : @Expr.hasFvar = @hasFvar := by
  funext e
  unfold hasFvar
  induction e <;> simp_all [Expr.hasFvar, Bool.or_assoc] <;> grind

/-- `r`, or `e` itself if its bound variables are all below `d`. -/
private noncomputable def keep (e : Expr) (d : Nat) (r : Expr) : Expr :=
  pick Nat.ble (bvarBound e) d then e else r

private theorem keep_eq {e : Expr} {d : Nat} {r : Expr} (h : e.bvarBound ≤ d → e = r) : keep e d r = r := by
  unfold keep
  rw [← bvarBound_eq]
  cases le : Nat.ble e.bvarBound d with
  | true => exact h (Nat.ble_eq.mp le)
  | false => rfl

/-! ## Instantiation -/

/-- `Expr.instantiate1`. -/
noncomputable def instantiate1 (e v : Expr) (d : Nat := 0) : Expr :=
  Expr.rec (motive := fun _ => Nat → Expr)
    (fun i d => pick Nat.beq i d then v else pick Nat.blt d i then .bvar (i - 1) else .bvar i)
    (fun i t _ _ => .fvar i t) (fun u _ => .sort u) (fun n us _ => .const n us)
    (fun f a f' a' d => keep (.app f a) d (.app (f' d) (a' d)))
    (fun t b t' b' d => keep (.lam t b) d (.lam (t' d) (b' (d + 1))))
    (fun t b t' b' d => keep (.forallE t b) d (.forallE (t' d) (b' (d + 1))))
    (fun t v b t' v' b' d => keep (.letE t v b) d (.letE (t' d) (v' d) (b' (d + 1))))
    (fun l _ => .lit l) (fun s i e e' d => keep (.proj s i e) d (.proj s i (e' d))) e d

theorem instantiate1_eq : @Expr.instantiate1 = @instantiate1 := by
  funext e v d
  have closed {e : Expr} {d : Nat} (h : e.bvarBound ≤ d) : e = e.instantiate1 v d :=
    (Expr.instantiate1_eq_self (Expr.looseBVarsBounded_iff.mpr h)).symm
  unfold instantiate1
  induction e generalizing d with
  | bvar i =>
    simp only [Expr.instantiate1]
    by_cases h : i = d
    · simp [h]
    · by_cases l : d < i <;> simp [h, l, Nat.blt, Nat.beq_eq, Nat.succ_le_iff]
  | fvar _ _ _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app _ _ h₁ h₂ | lam _ _ h₁ h₂ | forallE _ _ h₁ h₂ =>
    change _ = keep _ _ _
    rw [← h₁ _, ← h₂ _]
    exact (keep_eq closed).symm
  | letE _ _ _ h₁ h₂ h₃ =>
    change _ = keep _ _ _
    rw [← h₁ _, ← h₂ _, ← h₃ _]
    exact (keep_eq closed).symm
  | proj _ _ _ h =>
    change _ = keep _ _ _
    rw [← h _]
    exact (keep_eq closed).symm

private noncomputable def instGo (enter : Expr → List Expr → Nat → Expr) (vs : List Expr) (e : Expr) (d : Nat) : Expr :=
  Expr.rec (motive := fun _ => Nat → Expr)
    (fun j d => pick Nat.blt j d then .bvar j else match vs[j - d]? with
      | some v => enter v (vs.take (j - d)) d
      | none => .bvar (j - vs.length))
    (fun i t _ _ => .fvar i t) (fun u _ => .sort u) (fun n us _ => .const n us)
    (fun f a f' a' d => keep (.app f a) d (.app (f' d) (a' d)))
    (fun t b t' b' d => keep (.lam t b) d (.lam (t' d) (b' (d + 1))))
    (fun t b t' b' d => keep (.forallE t b) d (.forallE (t' d) (b' (d + 1))))
    (fun t v b t' v' b' d => keep (.letE t v b) d (.letE (t' d) (v' d) (b' (d + 1))))
    (fun l _ => .lit l) (fun s i e e' d => keep (.proj s i e) d (.proj s i (e' d))) e d

private noncomputable def instRounds : Nat → Expr → List Expr → Nat → Expr
  | 0, e, _, _ => e
  | n + 1, e, vs, d => instGo (instRounds n) vs e d

/-- `Expr.instantiateList` by recursion on the list's length, then the term. -/
noncomputable def instantiateList (e : Expr) (vs : List Expr) (d : Nat := 0) : Expr :=
  instRounds (vs.length + 1) e vs d

private theorem instRounds_eq : ∀ (n : Nat) (e : Expr) (vs : List Expr) (d : Nat),
    vs.length < n → instRounds n e vs d = Expr.instantiateList e vs d
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, vs, d, h => by
    have closed {e : Expr} {d : Nat} (h : e.bvarBound ≤ d) : e = e.instantiateList vs d :=
      (Expr.instantiateList_eq_self (Expr.looseBVarsBounded_iff.mpr h)).symm
    unfold instRounds instGo
    induction e generalizing d with
    | bvar j =>
      rw [Expr.instantiateList]
      by_cases hj : j < d
      · simp [hj, Nat.blt, Nat.succ_le_iff]
      by_cases hv : j - d < vs.length
      · simp only [hj, hv, ↓reduceIte, ↓reduceDIte, List.getElem?_eq_getElem, Nat.blt,
          Bool.eq_false_iff.mpr (fun e => hj (Nat.ble_eq.mp e))]
        exact instRounds_eq n _ _ _ (by simp [List.length_take]; omega)
      · simp [hj, hv, Nat.blt, Nat.succ_le_iff]
    | fvar _ _ => simp [Expr.instantiateList]
    | sort _ => simp [Expr.instantiateList]
    | const _ _ => simp [Expr.instantiateList]
    | lit _ => simp [Expr.instantiateList]
    | app _ _ h₁ h₂ | lam _ _ h₁ h₂ | forallE _ _ h₁ h₂ =>
      change keep _ _ _ = _
      rw [h₁ _, h₂ _]
      exact (keep_eq fun h => (closed h).trans (by rw [Expr.instantiateList])).trans (by rw [Expr.instantiateList])
    | letE _ _ _ h₁ h₂ h₃ =>
      change keep _ _ _ = _
      rw [h₁ _, h₂ _, h₃ _]
      exact (keep_eq fun h => (closed h).trans (by rw [Expr.instantiateList])).trans (by rw [Expr.instantiateList])
    | proj _ _ _ h' =>
      change keep _ _ _ = _
      rw [h' _]
      exact (keep_eq fun h => (closed h).trans (by rw [Expr.instantiateList])).trans (by rw [Expr.instantiateList])

theorem instantiateList_eq : @Expr.instantiateList = @instantiateList := by
  funext e vs d
  exact (instRounds_eq _ e vs d (Nat.lt_succ_self _)).symm

/-! ## Abstraction -/

/-- `Expr.abstract1`. A term whose free variables are below `d` stays. -/
noncomputable def abstract1 (e : Expr) (d : Nat) (k : Nat := 0) : Expr :=
  let stay (e r : Expr) := pick Nat.ble (fvarRange e) d then e else r
  Expr.rec (motive := fun _ => Nat → Expr)
    (fun i _ => .bvar i) (fun i t _ k => pick Nat.beq i d then .bvar k else .fvar i t)
    (fun u _ => .sort u) (fun n us _ => .const n us)
    (fun f a f' a' k => stay (.app f a) (.app (f' k) (a' k)))
    (fun t b t' b' k => stay (.lam t b) (.lam (t' k) (b' (k + 1))))
    (fun t b t' b' k => stay (.forallE t b) (.forallE (t' k) (b' (k + 1))))
    (fun t v b t' v' b' k => stay (.letE t v b) (.letE (t' k) (v' k) (b' (k + 1))))
    (fun l _ => .lit l) (fun s i e e' k => stay (.proj s i e) (.proj s i (e' k))) e k

private theorem abstract1_self {d : Nat} : ∀ {e : Expr} {k : Nat}, e.fvarRange ≤ d → e.abstract1 d k = e := by
  intro e
  induction e <;> intro k h <;> simp only [Expr.fvarRange, Nat.max_le] at h <;> simp_all [Expr.abstract1]
  omega

theorem abstract1_eq : @Expr.abstract1 = @abstract1 := by
  funext e d k
  have stay {e : Expr} {k : Nat} : (pick Nat.ble (fvarRange e) d then e else e.abstract1 d k) = e.abstract1 d k := by
    rw [← fvarRange_eq]
    cases le : Nat.ble e.fvarRange d with
    | true => exact (abstract1_self (Nat.ble_eq.mp le)).symm
    | false => rfl
  unfold abstract1
  induction e generalizing k with
  | bvar _ => rfl
  | fvar i t _ => by_cases h : i = d <;> simp [Expr.abstract1, h, Nat.beq_eq]
  | sort _ => rfl
  | const _ _ => rfl
  | lit _ => rfl
  | app _ _ h₁ h₂ | lam _ _ h₁ h₂ | forallE _ _ h₁ h₂ =>
    refine stay.symm.trans ?_
    dsimp only [Expr.abstract1]
    rw [h₁ _, h₂ _]
  | letE _ _ _ h₁ h₂ h₃ =>
    refine stay.symm.trans ?_
    dsimp only [Expr.abstract1]
    rw [h₁ _, h₂ _, h₃ _]
  | proj _ _ _ h =>
    refine stay.symm.trans ?_
    dsimp only [Expr.abstract1]
    rw [h _]

/-- `Expr.getAppFn`. -/
noncomputable def getAppFn (e : Expr) : Expr :=
  Expr.rec (motive := fun _ => Expr) (fun i => .bvar i) (fun i t _ => .fvar i t) (fun u => .sort u)
    (fun n us => .const n us) (fun _ _ f _ => f) (fun t b _ _ => .lam t b) (fun t b _ _ => .forallE t b)
    (fun t v b _ _ _ => .letE t v b) (fun l => .lit l) (fun s i e _ => .proj s i e) e

theorem getAppFn_eq : @Expr.getAppFn = @getAppFn := by
  funext e
  unfold getAppFn
  induction e <;> simp_all [Expr.getAppFn]

/-! ## Equality -/

/-- Decides an equality by a Boolean test. -/
private noncomputable def decideBy {α : Type} {a b : α} (t : Bool) (h : t = true ↔ a = b) : Decidable (a = b) :=
  Bool.rec (motive := fun x => t = x → Decidable (a = b))
    (fun e => isFalse fun eq => Bool.false_ne_true (e.symm.trans (h.mpr eq))) (fun e => isTrue (h.mp e)) t rfl

/-- Compares names from the last component, which tells most of them apart. -/
noncomputable def sameName (a b : Name) : Bool :=
  Name.rec (motive := fun _ => Name → Bool)
    (fun b => Name.rec (motive := fun _ => Bool) true (fun _ _ _ => false) (fun _ _ _ => false) b)
    (fun _ s p' b => Name.rec (motive := fun _ => Bool) false
      (fun q t _ => pick decide (s = t) then p' q else false) (fun _ _ _ => false) b)
    (fun _ n p' b => Name.rec (motive := fun _ => Bool) false (fun _ _ _ => false)
      (fun q m _ => pick Nat.beq n m then p' q else false) b) a b

theorem sameName_iff {a b : Name} : sameName a b = true ↔ a = b := by
  unfold sameName
  induction a generalizing b with
  | anonymous => cases b <;> simp
  | str p s ih => cases b <;> simp_all [and_comm]
  | num p n ih => cases b <;> simp_all [and_comm]

/-- `Name.decEq`. -/
noncomputable def nameDecEq (a b : Name) : Decidable (a = b) := decideBy (sameName a b) sameName_iff

theorem nameDecEq_eq : @Name.decEq = @nameDecEq := by
  funext a b; exact Subsingleton.elim _ _

/-- Compares levels. -/
noncomputable def sameLevel (u v : Level) : Bool :=
  Level.rec (motive := fun _ => Level → Bool)
    (fun v => Level.rec (motive := fun _ => Bool) true (fun _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ => false) v)
    (fun _ u' v => Level.rec (motive := fun _ => Bool) false (fun v _ => u' v) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ => false) v)
    (fun _ _ a' b' v => Level.rec (motive := fun _ => Bool) false (fun _ _ => false)
      (fun a b _ _ => pick a' a then b' b else false) (fun _ _ _ _ => false) (fun _ => false) v)
    (fun _ _ a' b' v => Level.rec (motive := fun _ => Bool) false (fun _ _ => false) (fun _ _ _ _ => false)
      (fun a b _ _ => pick a' a then b' b else false) (fun _ => false) v)
    (fun n v => Level.rec (motive := fun _ => Bool) false (fun _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun m => sameName n m) v) u v

theorem sameLevel_iff {u v : Level} : sameLevel u v = true ↔ u = v := by
  unfold sameLevel
  induction u generalizing v <;> cases v <;> simp_all [sameName_iff] <;> grind

/-- `Level.decEq`. -/
noncomputable def levelDecEq (u v : Level) : Decidable (u = v) := decideBy (sameLevel u v) sameLevel_iff

theorem levelDecEq_eq : @Level.decEq = @levelDecEq := by
  funext a b; exact Subsingleton.elim _ _

/-- Compares lists of levels. -/
noncomputable def sameLevels (us vs : List Level) : Bool :=
  List.rec (motive := fun _ => List Level → Bool)
    (fun vs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) vs)
    (fun u _ us' vs => List.rec (motive := fun _ => Bool) false
      (fun v vs _ => pick sameLevel u v then us' vs else false) vs) us vs

theorem sameLevels_iff {us vs : List Level} : sameLevels us vs = true ↔ us = vs := by
  unfold sameLevels
  induction us generalizing vs <;> cases vs <;> simp_all [sameLevel_iff] <;> grind

/-- Tests the term `b` with the case for its constructor. -/
private noncomputable def test (bvar : Nat → Bool := fun _ => false) (fvar : Nat → Expr → Bool := fun _ _ => false)
    (sort : Level → Bool := fun _ => false) (const : Name → List Level → Bool := fun _ _ => false)
    (app : Expr → Expr → Bool := fun _ _ => false) (lam : Expr → Expr → Bool := fun _ _ => false)
    (pi : Expr → Expr → Bool := fun _ _ => false) (letE : Expr → Expr → Expr → Bool := fun _ _ _ => false)
    (lit : Literal → Bool := fun _ => false) (proj : Name → Nat → Expr → Bool := fun _ _ _ => false) (b : Expr) : Bool :=
  Expr.rec (motive := fun _ => Bool) bvar (fun i t _ => fvar i t) sort const (fun f a _ _ => app f a)
    (fun t b _ _ => lam t b) (fun t b _ _ => pi t b) (fun t v b _ _ _ => letE t v b) lit (fun s i e _ => proj s i e) b

/-- Compares terms, an application by its function first. -/
noncomputable def same (a b : Expr) : Bool :=
  Expr.rec (motive := fun _ => Expr → Bool)
    (fun i => test (bvar := fun j => Nat.beq i j))
    (fun i _ t' => test (fvar := fun j u => pick Nat.beq i j then t' u else false))
    (fun u => test (sort := fun v => sameLevel u v))
    (fun n us => test (const := fun m vs => pick sameName n m then sameLevels us vs else false))
    (fun _ _ f' a' => test (app := fun g b => pick f' g then a' b else false))
    (fun _ _ t' b' => test (lam := fun u c => pick t' u then b' c else false))
    (fun _ _ t' b' => test (pi := fun u c => pick t' u then b' c else false))
    (fun _ _ _ t' v' b' => test (letE := fun u w c => pick t' u then pick v' w then b' c else false else false))
    (fun l => test (lit := fun m => decide (l = m)))
    (fun s i _ e' => test (proj := fun r j e => pick Nat.beq i j then pick sameName s r then e' e else false else false)) a b

theorem same_iff {a b : Expr} : same a b = true ↔ a = b := by
  unfold same
  induction a generalizing b <;> cases b <;>
    simp_all [test, sameName_iff, sameLevel_iff, sameLevels_iff] <;> grind

/-- `Expr.decEq`. -/
noncomputable def exprDecEq (a b : Expr) : Decidable (a = b) := decideBy (same a b) same_iff

theorem exprDecEq_eq : @Expr.decEq = @exprDecEq := by
  funext a b; exact Subsingleton.elim _ _

/-! ## Environment lookup -/

/-- `Env.find?`. -/
noncomputable def findConst (env : Env) (n : Name) : Option ConstantInfo :=
  List.rec (motive := fun _ => Option ConstantInfo) none
    (fun c _ rest => pick sameName c.name n then some c else rest) env.consts

theorem findConst_eq : @Env.find? = @findConst := by
  funext env n
  unfold Env.find? findConst
  induction env.consts with
  | nil => rfl
  | cons c cs ih =>
    have eq : (c.name == n) = sameName c.name n := by
      rw [Bool.eq_iff_iff, beq_iff_eq, sameName_iff]
    rw [List.find?_cons, eq, ih]
    change _ = pick sameName c.name n then some c else _
    cases sameName c.name n <;> rfl

/-! ## Free-variable scopes -/

private def scopedBelow : Expr → Nat → Bool
  | .fvar idx ty, d => idx < d && scopedBelow ty idx
  | .app f a, d => scopedBelow f d && scopedBelow a d
  | .lam ty body, d => scopedBelow ty d && scopedBelow body d
  | .forallE ty body, d => scopedBelow ty d && scopedBelow body d
  | .letE ty val body, d => scopedBelow ty d && scopedBelow val d && scopedBelow body d
  | .proj _ _ e, d => scopedBelow e d
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => true

/-- `Expr.wscopedB` by recursion on the term. -/
def wscopedB (d : Nat) (e : Expr) : Bool := scopedBelow e d

theorem wscopedB_eq : @Expr.wscopedB = @wscopedB := by
  funext d e
  unfold wscopedB
  induction e generalizing d <;> simp_all [scopedBelow, Expr.wscopedB]

/-- `Expr.fvarLeaves` by recursion on the term. -/
def fvarLeaves : Expr → List (Nat × Expr)
  | .fvar idx ty => (idx, ty) :: fvarLeaves ty
  | .app f a => fvarLeaves f ++ fvarLeaves a
  | .lam ty b | .forallE ty b => fvarLeaves ty ++ fvarLeaves b
  | .letE t v b => fvarLeaves t ++ fvarLeaves v ++ fvarLeaves b
  | .proj _ _ e => fvarLeaves e
  | _ => []

theorem fvarLeaves_eq : @Expr.fvarLeaves = @fvarLeaves := by
  funext e
  induction e <;> simp_all [fvarLeaves, Expr.fvarLeaves]

/-! ## Universe comparison -/

section
variable (le : Level → Level → Int → Option Bool)

private def splitParam (p : Name) (l r : Level) (diff : Int) : Option Bool := do
  if ← le (Level.simplify (Level.subst [p] [.zero] l)) (Level.simplify (Level.subst [p] [.zero] r)) diff then
    le (Level.simplify (Level.subst [p] [.succ (.param p)] l))
      (Level.simplify (Level.subst [p] [.succ (.param p)] r)) diff
  else pure false

private def imaxRules (l r : Level) (diff : Int) : Option Bool :=
  match l, r with
  | .imax _ (.param p), _ => splitParam le p l r diff
  | _, .imax _ (.param p) => splitParam le p l r diff
  | .imax a (.imax x y), _ => le (.max (.imax a y) (.imax x y)) r diff
  | .imax a (.max x y), _ => le (Level.simplify (.max (.imax a x) (.imax a y))) r diff
  | _, .imax x (.imax j k) => le l (.max (.imax x k) (.imax j k)) diff
  | _, .imax x (.max j k) => le l (Level.simplify (.max (.imax x j) (.imax x k))) diff
  | _, _ => none

private def leqRest (l r : Level) (diff : Int) : Option Bool :=
  match l, r with
  | .param a, .param x => some (a = x && diff ≥ 0)
  | .param _, .zero => some false
  | .zero, .param _ => some (diff ≥ 0)
  | .succ s, _ => le s r (diff - 1)
  | _, .succ s => le l s (diff + 1)
  | .max a b, _ => do
    if ← le a r diff then le b r diff else pure false
  | .param _, .max x y => do
    if ← le l x diff then pure true else le l y diff
  | .zero, .max x y => do
    if ← le l x diff then pure true else le l y diff
  | _, _ =>
    match l, r with
    | .imax a b, .imax x y =>
      if a = x && b = y && diff ≥ 0 then some true else imaxRules le l r diff
    | _, _ => imaxRules le l r diff

end

/-- `Level.leqCore` by recursion on its fuel alone. -/
def leqCore : Nat → Level → Level → Int → Option Bool
  | 0, _, _, _ => none
  | n + 1, l, r, diff =>
    if l = .zero ∧ diff ≥ 0 then some true
    else if r = .zero ∧ diff < 0 then some false
    else leqRest (leqCore n) l r diff

theorem leqCore_eq : @Level.leqCore = @leqCore := by
  funext n
  induction n with
  | zero => funext l r diff; rw [Level.leqCore, leqCore]
  | succ n ih =>
    have split : Level.byCases n = splitParam (leqCore n) := by
      funext p l r diff; rw [Level.byCases, splitParam, ih]
    have imax : Level.imaxRules n = imaxRules (leqCore n) := by
      funext l r diff
      unfold Level.imaxRules imaxRules
      rw [split, ih]
      rcases l with _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ | _ <;>
        rcases r with _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ | _ <;> rfl
    have rest : Level.rest n = leqRest (leqCore n) := by
      funext l r diff
      unfold Level.rest leqRest
      rw [imax, ih]
      cases l <;> cases r <;> rfl
    funext l r diff
    rw [Level.leqCore, leqCore, rest]

end VLean.EndToEnd.Prelude
