import Proof.Families.NestedCompilerSpine
import Proof.Families.NestedCheckedInstall

/-!
Constant heads of the compiled constructor telescopes. For a raw original constructor, the head
constant of its result (after the syntactic binders) is traced through the scan: abstraction,
instantiation by locals and level instantiation keep the head index; expansion keeps a constant head
under `shadowSlot`, or replaces it by the shadow former of a discovered auxiliary.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested
open VLean.CoreSoundness (lookupExpr)

/-- Head constant index of an application spine. -/
def headIdx : Expr → Option Nat
  | .app f _ => headIdx f
  | .const c _ => some c
  | _ => none

/-- Strip `k` syntactic Pi binders. -/
def stripP : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .pi _ b => stripP k b
  | _ + 1, _ => none

/-- The head constant index of the result after `k` syntactic Pi binders. -/
def hdIdx (k : Nat) (e : Expr) : Option Nat := (stripP k e).bind headIdx

theorem hdIdx_zero (e : Expr) : hdIdx 0 e = headIdx e := rfl

theorem hdIdx_pi (k : Nat) (a b : Expr) : hdIdx (k + 1) (.pi a b) = hdIdx k b := rfl

theorem hdIdx_succ_of_ne (k : Nat) {e : Expr} (h : ∀ a b, e ≠ .pi a b) : hdIdx (k + 1) e = none := by
  cases e <;> first | rfl | exact absurd rfl (h _ _)

theorem hdIdx_nonpi_succ (k : Nat) (e : Expr) (h : ∀ a b, e ≠ .pi a b) : hdIdx (k + 1) e = none :=
  hdIdx_succ_of_ne k h

private theorem hdIdx_succ_leaf (k : Nat) (e : Expr)
    (h : (∀ a b, e ≠ .pi a b)) : hdIdx (k + 1) e = none := hdIdx_succ_of_ne k h

theorem abs_hd {e s d j out} (h : Abs e s d j out) : ∀ k, hdIdx k out = hdIdx k e := by
  induction h with
  | abs_skip => intro k; rfl
  | abs_hit => intro k; cases k <;> rfl
  | abs_keep => intro k; cases k <;> rfl
  | abs_proj => intro k; cases k <;> rfl
  | abs_app a b a' b' s d k scope aChild bChild ih₁ ih₂ =>
    intro k'; cases k' with
    | zero => exact ih₁ 0
    | succ k' => rfl
  | abs_lam => intro k; cases k <;> rfl
  | abs_pi a b a' b' s d k scope aChild bChild ih₁ ih₂ =>
    intro k'; cases k' with
    | zero => rfl
    | succ k' => exact ih₂ k'
  | abs_let => intro k; cases k <;> rfl

theorem localInst_hd {e A d j out} (h : Inst e [.fvar d A] j out) : ∀ k, hdIdx k out = hdIdx k e := by
  generalize hs : [Expr.fvar d A] = s at h
  induction h with
  | inst_skip => intro k; rfl
  | inst_var _ x _ _ _ _ _ hit =>
    intro k
    rw [← hs] at hit
    rw [List.mem_singleton.mp (List.mem_of_getElem? (lookupExpr hit))]
    cases k <;> rfl
  | inst_proj => intro k; cases k <;> rfl
  | inst_app a b a' b' s j scope aChild bChild ih₁ ih₂ =>
    intro k'; cases k' with
    | zero => exact ih₁ hs 0
    | succ k' => rfl
  | inst_lam => intro k; cases k <;> rfl
  | inst_pi a b a' b' s j scope aChild bChild ih₁ ih₂ =>
    intro k'; cases k' with
    | zero => rfl
    | succ k' => exact ih₂ hs k'
  | inst_let => intro k; cases k <;> rfl

theorem linst_hd {e us out} (h : LInst e us out) : ∀ k, hdIdx k out = hdIdx k e := by
  induction h with
  | linst_skip => intro k; rfl
  | linst_sort => intro k; cases k <;> rfl
  | linst_const => intro k; cases k <;> rfl
  | linst_proj => intro k; cases k <;> rfl
  | linst_app a b a' b' us scope aChild bChild ih₁ ih₂ =>
    intro k'; cases k' with
    | zero => exact ih₁ 0
    | succ k' => rfl
  | linst_lam => intro k; cases k <;> rfl
  | linst_pi a b a' b' us scope aChild bChild ih₁ ih₂ =>
    intro k'; cases k' with
    | zero => rfl
    | succ k' => exact ih₂ k'
  | linst_let => intro k; cases k <;> rfl

theorem closePi_hd {body params ty} (h : ClosePi Abs body params ty) :
    ∀ k, hdIdx (params.length + k) ty = hdIdx k body := by
  induction h with
  | close_pi_nil => intro k; simp
  | close_pi_snoc e ty' body' out d p bound abstracted prev src dst ih =>
    intro k
    have := ih (k + 1)
    rw [List.length_append,List.length_singleton,show p.length + 1 + k = p.length + (k + 1) by omega,this,
      hdIdx_pi,abs_hd abstracted]

/-- Opening a raw telescope keeps the head constant index of its result. -/
theorem rawOpens_hd {ann G added shared e xs ds endpoint}
    (h : OpensWith ann G true added shared e xs ds endpoint) :
    hdIdx xs.length e = headIdx endpoint := by
  induction h with
  | nil => rfl
  | @pi t A X B body z d shared xs ds head _ _ _ _ _ _ inst _ ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · rw [List.length_cons,hdIdx_pi,← localInst_hd inst xs.length]
      exact ih
    · contradiction

theorem headIdx_foldl (f : Expr) (args : List Expr) : headIdx (args.foldl Expr.app f) = headIdx f := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih => simp only [List.foldl_cons]; rw [ih]; rfl

theorem headIdx_apps (i : Nat) (us : List Level) (args : List Expr) :
    headIdx (apps (.const i us) args) = some i := headIdx_foldl _ _


/-! ## Spines, occurrences and uniformity -/

theorem spine_det {e h₁ h₂ : Expr} {a₁ a₂ : List Expr} (s₁ : Spine e h₁ a₁) (s₂ : Spine e h₂ a₂) :
    h₁ = h₂ ∧ a₁ = a₂ := by
  induction s₁ generalizing h₂ a₂ with
  | spine_head e head =>
    cases s₂ with
    | spine_head => exact ⟨rfl,rfl⟩
    | spine_app f a h args function => exact absurd rfl (head f a)
  | spine_app f a h args function ih =>
    cases s₂ with
    | spine_head _ head => exact absurd rfl (head f a)
    | spine_app f' a' h' args' function' =>
      obtain ⟨rfl,rfl⟩ := ih function'
      exact ⟨rfl,rfl⟩

theorem indMember_det {slot : Nat} {block : List Expr} {b₁ b₂ : Bool}
    (h₁ : IndMember slot block b₁) : IndMember slot block b₂ → b₁ = b₂ := by
  induction h₁ generalizing b₂ with
  | ind_member_nil =>
    intro h₂
    generalize hl : ([] : List Expr) = bl at h₂
    cases h₂ with
    | ind_member_nil => rfl
    | ind_member_snoc => simp at hl
  | ind_member_snoc entry us p b prev ih =>
    intro h₂
    generalize hl : p ++ [Expr.const entry us] = bl at h₂
    cases h₂ with
    | ind_member_nil => simp at hl
    | ind_member_snoc entry' us' p' b' prev' =>
      obtain ⟨rfl,h2⟩ := List.append_inj' hl rfl
      simp only [List.cons.injEq,Expr.const.injEq,and_true] at h2
      obtain ⟨rfl,rfl⟩ := h2
      rw [ih prev']

theorem occurs_pi_inv {a b : Expr} {block : List Expr}
    (h : Occurs (.pi a b) block false) : Occurs a block false ∧ Occurs b block false := by
  generalize hf : false = f at h
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_pi _ _ _ left right first second =>
    cases left <;> cases right <;> simp at hf <;> exact ⟨‹_›,‹_›⟩

theorem occurs_app_inv {a b : Expr} {block : List Expr}
    (h : Occurs (.app a b) block false) : Occurs a block false ∧ Occurs b block false := by
  generalize hf : false = f at h
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_app _ _ _ left right first second =>
    cases left <;> cases right <;> simp at hf <;> exact ⟨‹_›,‹_›⟩

theorem occurs_const_inv {slot : Nat} {us : List Level} {block : List Expr} {b : Bool}
    (h : Occurs (.const slot us) block b) : IndMember slot block b := by
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_const _ _ _ _ member => exact member

theorem occurs_head_absurd {block : List Expr} {slot : Nat} {us : List Level} (hm : IndMember slot block true)
    {e hd : Expr} {args : List Expr} (hs : Spine e hd args) (hhd : hd = .const slot us) :
    Occurs e block false → False := by
  induction hs with
  | spine_head e head =>
    intro occ
    subst hhd
    have := indMember_det hm (occurs_const_inv occ)
    cases this
  | spine_app f a h args function ih =>
    intro occ
    exact ih hhd (occurs_app_inv occ).1

theorem indApp_spine {e block params i us nidx} (h : IndApp e block i us params nidx) :
    ∃ slot args, Spine e (.const slot us) args := by
  cases h
  exact ⟨_,_,‹_›⟩

/-- A uniform application of a block member is at the uniform levels. -/
theorem uniform_head_levels {e block params us} (h : Uniform e block params us) :
    ∀ {slot us' args}, Spine e (.const slot us') args → IndMember slot block true → us' = us := by
  induction h with
  | uniform_plain e block params us absent =>
    intro slot us' args hs hm
    exact (occurs_head_absurd hm hs rfl absent).elim
  | uniform_target e block params us i application =>
    intro slot us' args hs hm
    obtain ⟨slot',args',spine'⟩ := indApp_spine application
    obtain ⟨hh,-⟩ := spine_det hs spine'
    injection hh with _ h2
  | uniform_app a b block params us aChild bChild ih₁ ih₂ =>
    intro slot us' args hs hm
    cases hs with
    | spine_app _ _ _ args function => exact ih₁ function hm
  | uniform_lam => intro slot us' args hs; cases hs
  | uniform_pi => intro slot us' args hs; cases hs
  | uniform_let => intro slot us' args hs; cases hs
  | uniform_proj => intro slot us' args hs; cases hs

theorem uniform_pi_body {a b block params us} (h : Uniform (.pi a b) block params us) :
    Uniform b block params us := by
  cases h with
  | uniform_plain _ _ _ _ absent => exact .uniform_plain _ _ _ _ (occurs_pi_inv absent).2
  | uniform_target _ _ _ _ i application =>
    obtain ⟨slot,args,spine⟩ := indApp_spine application
    cases spine
  | uniform_pi _ _ _ _ _ aChild bChild => exact bChild

theorem uniform_strip {block params us} {e : Expr} (h : Uniform e block params us) :
    ∀ k T, stripP k e = some T → Uniform T block params us
  | 0, T, hT => by
    simp only [stripP,Option.some.injEq] at hT
    exact hT ▸ h
  | k + 1, T, hT => by
    cases e <;> simp only [stripP] at hT <;> try contradiction
    exact uniform_strip (uniform_pi_body h) k T hT

theorem scopeClear_head {ex : Nat → Prop} {i : Nat} {us : List Level} {args : List Expr}
    {e hd : Expr} (hs : Spine e hd args) (hhd : hd = .const i us) : ScopeClear ex e → ¬ex i := by
  induction hs with
  | spine_head e head => intro sc; subst hhd; exact sc
  | spine_app f a h args function ih => intro sc; exact ih hhd sc.1

theorem scopeClear_strip {ex : Nat → Prop} {e : Expr} (h : ScopeClear ex e) :
    ∀ k T, stripP k e = some T → ScopeClear ex T
  | 0, T, hT => by
    simp only [stripP,Option.some.injEq] at hT
    exact hT ▸ h
  | k + 1, T, hT => by
    cases e <;> simp only [stripP] at hT <;> try contradiction
    exact scopeClear_strip h.2 k T hT


/-! ## Expansion keeps the Pi skeleton and recovers the head -/

theorem site_isApp {c e slot us args tail} (h : Site c e slot us args tail) : IsApp e := by
  cases h; assumption

theorem Expand.pi_inv {c : Compiler} {params : List Expr} {s : List Auxiliary} {a b e' : Expr}
    {o : List Auxiliary} (h : Expand c params s (.pi a b) e' o) :
    ∃ a' b' s₁, e' = .pi a' b' ∧ Expand c params s a a' s₁ ∧ Expand c params s₁ b b' o := by
  cases h
  · rename_i leaf; simp [occurrenceLeaf] at leaf
  · rename_i first second; exact ⟨_,_,_,rfl,first,second⟩
  · exact absurd (site_isApp ‹Site c (.pi a b) _ _ _ _›) (by simp [IsApp])
  · exact absurd (site_isApp ‹Site c (.pi a b) _ _ _ _›) (by simp [IsApp])

/-- Expansion keeps `k` leading Pi binders and expands the result in the list state reached. -/
theorem Expand.strip {c : Compiler} {params : List Expr} :
    ∀ (k : Nat) {s : List Auxiliary} {e e' : Expr} {o : List Auxiliary},
      Expand c params s e e' o → ∀ T, stripP k e = some T →
      ∃ T' s' o', stripP k e' = some T' ∧ Expand c params s' T T' o' ∧ s <+: s' ∧ s' <+: o' ∧ o' <+: o
  | 0, s, e, e', o, h, T, hT => by
    simp only [stripP,Option.some.injEq] at hT
    subst hT
    exact ⟨e',s,o,rfl,h,List.prefix_refl _,h.prefix_grows.1,List.prefix_refl _⟩
  | k + 1, s, e, e', o, h, T, hT => by
    cases e <;> simp only [stripP] at hT <;> try contradiction
    obtain ⟨a',b',s₁,rfl,first,second⟩ := h.pi_inv
    obtain ⟨T',s',o',hT',ex,p1,p2,p3⟩ := Expand.strip k second T hT
    exact ⟨T',s',o',hT',ex,first.prefix_grows.1.trans p1,p2,p3⟩

/-- The head constant of an expanded term is the shadow slot of the source head, or the shadow
former of an auxiliary in the output list. -/
theorem Expand.head_back {c : Compiler} {params : List Expr} {s : List Auxiliary} {e e' : Expr}
    {o : List Auxiliary} (h : Expand c params s e e' o) {x : Nat} (hx : headIdx e' = some x) :
    (∃ i us args, Spine e (.const i us) args ∧ c.shadowSlot i = x) ∨ ∃ a ∈ o, a.shadow.former.index = x := by
  induction h with
  | leaf seen e leaf =>
    cases e <;> simp [occurrenceLeaf,headIdx] at leaf hx
  | constant seen i us =>
    left
    exact ⟨i,us,[],.spine_head _ (fun f a h => nomatch h),by simpa [headIdx] using hx⟩
  | app s₀ s₁ s₂ a b a' b' miss first second ih₁ ih₂ =>
    have hx' : headIdx a' = some x := hx
    rcases ih₁ hx' with ⟨i,us,args,sp,hs⟩ | ⟨a0,ha0,hidx⟩
    · exact .inl ⟨i,us,args ++ [b],.spine_app _ _ _ _ sp,hs⟩
    · exact .inr ⟨a0,(second.prefix_grows.1).subset ha0,hidx⟩
  | lam => simp [headIdx] at hx
  | pi => simp [headIdx] at hx
  | letE => simp [headIdx] at hx
  | proj => simp [headIdx] at hx
  | reuse seen e recipe slot us args tail a site abstracted known sameKey =>
    right
    rw [headIdx_apps] at hx
    exact ⟨a,known,Option.some.inj hx⟩
  | discover seen copies e recipe key slot i us args tail group member a site abstracted keyShape fresh
      copied sourceAt sourceSlot copyAt copyKey =>
    right
    rw [headIdx_apps] at hx
    exact ⟨a,List.mem_append_right _ (List.mem_of_getElem? copyAt),Option.some.inj hx⟩

/-! ## One constructor of a scan -/

/-- Everything the scan records about the constructor at index `j`, with the list after it a
prefix of the final one. -/
def CtorScan (c : Compiler) (original : Bool) (done : List Auxiliary) (raw : Expr) (ctor : Constructor) : Prop :=
  ∃ (params : List Expr) (opened rewritten : Expr) (s₁ f₁ : List Auxiliary),
    params.length = c.publicBlock.numParams ∧ LocalsAfter params 0 ∧ ClosePi Abs opened params raw ∧
    (ScopeClear c.privateSlot raw ∧ ScopeClear c.privateSlot opened) ∧
    (original = true → Uniform opened c.heads params c.levels) ∧
    Expand c params s₁ opened rewritten f₁ ∧ ClosePi Abs rewritten params ctor.type ∧
    s₁ <+: f₁ ∧ f₁ <+: done

theorem ScanConstructors.at_index {c : Compiler} {original : Bool} {raws : List Expr}
    {ctors : List Constructor} {seen done : List Auxiliary}
    (h : ScanConstructors c original raws ctors seen done) :
    ∀ {j : Nat} {raw : Expr} {ctor : Constructor}, raws[j]? = some raw → ctors[j]? = some ctor →
      CtorScan c original done raw ctor := by
  induction h with
  | nil _ => intro j raw ctor rawAt; simp at rawAt
  | cons raw' opened rewritten ctor' raws ctors params seen found done count order openRaw publicSyntax
      uniform expansion closeShadow rest ih =>
    intro j raw ctor rawAt ctorAt
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at rawAt ctorAt
      subst rawAt ctorAt
      exact ⟨params,opened,rewritten,seen,found,count,order,openRaw,publicSyntax,uniform,expansion,closeShadow,
        expansion.prefix_grows.1,rest.prefix_grows.1⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at rawAt ctorAt
      exact ih rawAt ctorAt

theorem ScanOriginals.at_ctor {c : Compiler} {ms ss : List Member} {seen done : List Auxiliary}
    (h : ScanOriginals c ms ss seen done) :
    ∀ {i : Nat} {m t : Member} {j : Nat} {ctor shadowCtor : Constructor},
      ms[i]? = some m → ss[i]? = some t → m.ctors[j]? = some ctor → t.ctors[j]? = some shadowCtor →
      CtorScan c true done ctor.type shadowCtor := by
  induction h with
  | nil _ => intro i m t j ctor sc hm; simp at hm
  | cons m' t' ms ss seen found done former ctors rest ih =>
    intro i m t j ctor sc hm ht hj hk
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hm ht
      subst hm ht
      have rawAt : (m'.ctors.map (·.type))[j]? = some ctor.type := by simp [hj]
      obtain ⟨params,opened,rewritten,s₁,f₁,rest'⟩ := ctors.at_index rawAt hk
      exact ⟨params,opened,rewritten,s₁,f₁,rest'.1,rest'.2.1,rest'.2.2.1,rest'.2.2.2.1,rest'.2.2.2.2.1,
        rest'.2.2.2.2.2.1,rest'.2.2.2.2.2.2.1,rest'.2.2.2.2.2.2.2.1,
        rest'.2.2.2.2.2.2.2.2.trans rest.prefix_grows.1⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hm ht
      exact ih hm ht hj hk


/-! ## Heads with their levels, on the raw side -/

/-- Head constant with its levels of an application spine. -/
def headC : Expr → Option (Nat × List Level)
  | .app f _ => headC f
  | .const c us => some (c,us)
  | _ => none

/-- The head constant with levels of the result after `k` syntactic Pi binders. -/
def hdC (k : Nat) (e : Expr) : Option (Nat × List Level) := (stripP k e).bind headC

theorem hdC_pi (k : Nat) (a b : Expr) : hdC (k + 1) (.pi a b) = hdC k b := rfl

theorem headC_of_spine {e hd : Expr} {args : List Expr} (h : Spine e hd args) {i : Nat} {us : List Level}
    (hhd : hd = .const i us) : headC e = some (i,us) := by
  induction h with
  | spine_head e head => subst hhd; rfl
  | spine_app f a h args function ih => exact ih hhd

theorem abs_hdC {e s d j out} (h : Abs e s d j out) : ∀ k, hdC k out = hdC k e := by
  induction h with
  | abs_skip => intro k; rfl
  | abs_hit => intro k; cases k <;> rfl
  | abs_keep => intro k; cases k <;> rfl
  | abs_proj => intro k; cases k <;> rfl
  | abs_app a b a' b' s d k scope aChild bChild ih₁ ih₂ =>
    intro k'; cases k' with
    | zero => exact ih₁ 0
    | succ k' => rfl
  | abs_lam => intro k; cases k <;> rfl
  | abs_pi a b a' b' s d k scope aChild bChild ih₁ ih₂ =>
    intro k'; cases k' with
    | zero => rfl
    | succ k' => exact ih₂ k'
  | abs_let => intro k; cases k <;> rfl

theorem closePi_hdC {body params ty} (h : ClosePi Abs body params ty) :
    ∀ k, hdC (params.length + k) ty = hdC k body := by
  induction h with
  | close_pi_nil => intro k; simp
  | close_pi_snoc e ty' body' out d p bound abstracted prev src dst ih =>
    intro k
    have := ih (k + 1)
    rw [List.length_append,List.length_singleton,show p.length + 1 + k = p.length + (k + 1) by omega,this,
      hdC_pi,abs_hdC abstracted]

theorem stripP_of_count {e : Expr} {k r : Nat} (h : rawPiCount e = k + r) :
    ∃ T, stripP k e = some T ∧ rawPiCount T = r := by
  induction k generalizing e with
  | zero => exact ⟨e,rfl,by simpa using h⟩
  | succ k ih =>
    cases e <;> simp only [rawPiCount] at h <;> try omega
    rename_i a b
    obtain ⟨T,hT,hr⟩ := ih (e := b) (by omega)
    exact ⟨T,hT,hr⟩


/-! ## Block membership, renames and distinct indices -/

theorem indMember_total (xs : List Nat) (slot : Nat) :
    ∃ b, IndMember slot (xs.map fun i => Expr.const i []) b := by
  suffices ∀ (n : Nat) (xs : List Nat), xs.length = n →
      ∃ b, IndMember slot (xs.map fun i => Expr.const i []) b from this _ _ rfl
  intro n
  induction n with
  | zero =>
    intro xs hn
    cases xs with
    | nil => exact ⟨_,.ind_member_nil slot⟩
    | cons => simp at hn
  | succ n ih =>
    intro xs hn
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys,y,rfl⟩
    · simp at hn
    · obtain ⟨b,hb⟩ := ih ys (by simpa using hn)
      exact ⟨_,by simpa using IndMember.ind_member_snoc slot y [] _ b hb⟩

theorem indMember_of_mem (xs : List Nat) (slot : Nat) (h : slot ∈ xs) :
    IndMember slot (xs.map fun i => Expr.const i []) true := by
  suffices ∀ (n : Nat) (xs : List Nat), xs.length = n → slot ∈ xs →
      IndMember slot (xs.map fun i => Expr.const i []) true from this _ _ rfl h
  intro n
  induction n with
  | zero =>
    intro xs hn h
    cases xs with
    | nil => exact nomatch h
    | cons => simp at hn
  | succ n ih =>
    intro xs hn h
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys,y,rfl⟩
    · simp at hn
    · obtain ⟨b,hb⟩ := indMember_total ys slot
      have := IndMember.ind_member_snoc slot y [] _ b hb
      simp only [List.concat_eq_append,List.map_append,List.map_cons,List.map_nil] at h ⊢
      rcases List.mem_append.mp h with hy | hy
      · have bt : b = true := indMember_det hb (ih ys (by simpa using hn) hy)
        subst bt
        simpa using this
      · have e : slot = y := List.mem_singleton.mp hy
        subst e
        simpa using this


/-- The rename of a public former index is the shadow former index of the same position. -/
theorem renames_member {ms ss : List Member}
    (hnd : (ms.map (·.former.index)).Nodup) :
    ∀ {k : Nat} {mk sk : Member}, ms[k]? = some mk → ss[k]? = some sk →
      ((((ms.zip ss).map fun (m,s) => (m.former.index,s.former.index)).find? fun p => p.1 == mk.former.index).map
        Prod.snd).getD mk.former.index = sk.former.index := by
  induction ms generalizing ss with
  | nil => intro k mk sk h; simp at h
  | cons m ms ih =>
    intro k mk sk hm hs
    cases ss with
    | nil => cases k <;> simp at hs
    | cons s ss =>
      simp only [List.map_cons,List.nodup_cons] at hnd
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hm hs
        subst hm hs
        simp [List.zip_cons_cons]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hm hs
        have ne : m.former.index ≠ mk.former.index := fun e =>
          hnd.1 (e ▸ List.mem_map_of_mem (f := fun x : Member => x.former.index) (List.mem_of_getElem? hm))
        simp only [List.zip_cons_cons,List.map_cons,List.find?_cons]
        have : (m.former.index == mk.former.index) = false := by simpa using ne
        simp only [this]
        exact ih hnd.2 hm hs

theorem renames_other {ms ss : List Member} {slot : Nat}
    (h : ∀ m ∈ ms, m.former.index ≠ slot) :
    ((((ms.zip ss).map fun (m,s) => (m.former.index,s.former.index)).find? fun p => p.1 == slot).map
      Prod.snd).getD slot = slot := by
  induction ms generalizing ss with
  | nil => simp
  | cons m ms ih =>
    cases ss with
    | nil => simp
    | cons s ss =>
      have ne : (m.former.index == slot) = false := by simpa using h m (List.mem_cons_self ..)
      simp only [List.zip_cons_cons,List.map_cons,List.find?_cons,ne]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))


/-! ## Distinct indices of a certificate -/

theorem formers_index (b : Block) : b.formers.map (·.constant.index) = b.members.map (·.former.index) := by
  have h := List.zipIdx_map_fst 0 b.members
  simp only [Block.formers,List.map_map,Function.comp_def]
  calc _ = (b.members.zipIdx.map Prod.fst).map (·.former.index) := by rw [List.map_map]; rfl
    _ = _ := by rw [h]

theorem Certificate.indices_nodup {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) :
    (p.original.members.map (·.former.index)).Nodup ∧
    ((c.originalShadows ++ aux.map (·.shadow)).map (·.former.index)).Nodup := by
  have ids := cert.fresh.1
  have h1 := (List.nodup_append.mp ids).1
  have h2 := (List.nodup_append.mp ids).2.1
  rw [cert.hidden] at h2
  unfold Block.entries at h1 h2
  simp only [List.map_append] at h1 h2
  refine ⟨?_,?_⟩
  · have := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp h1).1).1).1
    rwa [formers_index] at this
  · have := (List.nodup_append.mp (List.nodup_append.mp h2).1).1
    rwa [formers_index,cert.shadowMembers] at this


theorem idx_inj {L : List Member} (nd : (L.map (·.former.index)).Nodup) :
    ∀ {a b : Nat} {x y : Member}, L[a]? = some x → L[b]? = some y →
      x.former.index = y.former.index → a = b := by
  induction L with
  | nil => intro a b x y ha; simp at ha
  | cons l L ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    intro a b x y ha hb h
    cases a <;> cases b
    · rfl
    · rename_i b
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at ha hb
      subst ha
      exact absurd (h ▸ List.mem_map_of_mem (f := fun x : Member => x.former.index) (List.mem_of_getElem? hb)) nd.1
    · rename_i a
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at ha hb
      subst hb
      exact absurd (h ▸ List.mem_map_of_mem (f := fun x : Member => x.former.index) (List.mem_of_getElem? ha)) nd.1
    · rename_i a b
      simp only [List.getElem?_cons_succ] at ha hb
      exact congrArg Nat.succ (ih nd.2 ha hb h)

theorem Certificate.shadowHead {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after)
    {i j : Nat} {m : Member} {ctor : Constructor} {t : Member} {kc : Constructor}
    (mAt : p.original.members[i]? = some m) (ctorAt : m.ctors[j]? = some ctor)
    (tAt : c.originalShadows[i]? = some t) (kAt : t.ctors[j]? = some kc) :
    hdIdx (p.original.numParams + ctor.numFields) kc.type = some t.former.index := by
  have mAt₀ : c.publicBlock.members[i]? = some m := by rwa [cert.original]
  have sAt' : shadow.members[i]? = some t := by
    have iShadow : i < c.originalShadows.length := (List.getElem?_eq_some_iff.mp tAt).1
    rw [cert.shadowMembers,List.getElem?_append,ite_eq_left iShadow,tAt]
  have li : i < layout.members.length := cert.shadowCheck.memberCount.symm ▸
    (List.getElem?_eq_some_iff.mp sAt').1
  let ml := layout.members[i]
  have mlAt : layout.members[i]? = some ml := List.getElem?_eq_getElem li
  have read := cert.shadowCheck.members i t ml sAt' mlAt
  have jL : j < ml.ctors.length := by
    have jShadow := (List.getElem?_eq_some_iff.mp kAt).1
    exact read.ctorCount.symm ▸ jShadow
  let cl := ml.ctors[j]
  have clAt : ml.ctors[j]? = some cl := List.getElem?_eq_getElem jL
  have openCtor := (read.ctors j kc cl kAt clAt).opening
  have fieldCount : kc.numFields = ctor.numFields := by
    let r : RecursorRecord := ⟨m.recursor,m.numIndices,m.ctors.map (fun d => ⟨d.index,d.numFields,d.rhs⟩)⟩
    have ip := (List.getElem?_eq_some_iff.mp mAt).1
    have recAt : p.recursors[i]? = some r := by
      rw [PublicBlock.recursors,List.getElem?_append,List.length_map,ite_eq_left ip,List.getElem?_map,mAt]
      rfl
    have keyAt : (ctorKeys p aux)[i]? = some (m.ctors.map (·.index)) := by
      rw [ctorKeys,List.getElem?_append,List.length_map,ite_eq_left ip,List.getElem?_map,mAt]
      rfl
    have itemAt : r.rules[j]? = some ⟨ctor.index,ctor.numFields,ctor.rhs⟩ := by simp [r,ctorAt]
    exact ((cert.restored i t r _ sAt' recAt keyAt).rules j kc _ kAt itemAt).2.1.symm
  have opened := rawOpens_hd openCtor.telescope
  rw [List.length_append,openCtor.fieldCount,read.former.paramCount,cert.headers.2.1,fieldCount] at opened
  rw [← linst_hd openCtor.shift,opened]
  unfold recursiveFamily
  exact headIdx_apps _ _ _


/-- The raw result of an original public constructor is headed by its own member's former, at the
block's levels. -/
theorem Certificate.originalCtor_head {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after)
    {i j : Nat} {m : Member} {ctor : Constructor}
    (mAt : p.original.members[i]? = some m) (ctorAt : m.ctors[j]? = some ctor) :
    hdC (p.original.numParams + ctor.numFields) ctor.type = some (m.former.index,c.levels) := by
  have count := cert.originalCtor_piCount mAt ctorAt
  obtain ⟨pubNd,shNd⟩ := cert.indices_nodup
  obtain ⟨seen,origScan,copyScan⟩ := cert.compiled
  have mAt₀ : c.publicBlock.members[i]? = some m := by rwa [cert.original]
  have iBound := (List.getElem?_eq_some_iff.mp mAt₀).1
  have iShadow : i < c.originalShadows.length := origScan.length_eq ▸ iBound
  let t := c.originalShadows[i]
  have tAt : c.originalShadows[i]? = some t := List.getElem?_eq_getElem iShadow
  obtain ⟨_,len,_⟩ := origScan.pairs i m t mAt₀ tAt
  have jShadow : j < t.ctors.length := len ▸ (List.getElem?_eq_some_iff.mp ctorAt).1
  let kc := t.ctors[j]
  have kAt : t.ctors[j]? = some kc := List.getElem?_eq_getElem jShadow
  obtain ⟨params,opened,rewritten,s₁,f₁,hlen,-,openRaw,⟨-,sc⟩,uni,exp,closeSh,p1,p2⟩ :=
    origScan.at_ctor mAt₀ tAt ctorAt kAt
  rw [cert.original] at hlen
  have shHead := cert.shadowHead mAt ctorAt tAt kAt
  -- the opened constructor has exactly its fields as binders
  have rawCount := closePi_piCount openRaw
  rw [count,hlen] at rawCount
  obtain ⟨T,hT,-⟩ := stripP_of_count (e := opened) (k := ctor.numFields) (r := 0) (by omega)
  obtain ⟨T',s',o',hT',ex,p3,p4,p5⟩ := exp.strip ctor.numFields T hT
  have shadowHd := closePi_hd closeSh ctor.numFields
  rw [hlen,shHead] at shadowHd
  have headT' : headIdx T' = some t.former.index := by
    have : hdIdx ctor.numFields rewritten = some t.former.index := shadowHd.symm
    simpa [hdIdx,hT'] using this
  have inAux : seen <+: aux := copyScan.prefix_grows.1
  have sAt' : shadow.members[i]? = some t := by
    rw [cert.shadowMembers,List.getElem?_append,ite_eq_left iShadow,tAt]
  have pubNd' : (c.publicBlock.members.map (·.former.index)).Nodup := cert.original ▸ pubNd
  have shNd' : (c.originalShadows.map (·.former.index) ++ (aux.map (·.shadow)).map (·.former.index)).Nodup := by
    simpa [List.map_append] using shNd
  have shNd1 : (c.originalShadows.map (·.former.index)).Nodup := (List.nodup_append.mp shNd').1
  have hiddenT : t.former.index ∈ c.hidden := by
    rw [cert.hidden]
    refine List.mem_map.mpr ⟨⟨t.former,.former i,shadow.numUniverses⟩,?_,rfl⟩
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    exact List.mem_map.mpr ⟨(t,i),List.mk_mem_zipIdx_iff_getElem?.mpr sAt',rfl⟩
  rcases ex.head_back headT' with ⟨i0,us0,args0,sp,hs⟩ | ⟨a,ha,hidx⟩
  · -- the head is a constant of the source
    have hdC_T : headC T = some (i0,us0) := headC_of_spine sp rfl
    by_cases hm : ∃ (k0 : Nat) (mk : Member), c.publicBlock.members[k0]? = some mk ∧ mk.former.index = i0
    · obtain ⟨k0,mk,hk0,rfl⟩ := hm
      have k0Sh : k0 < c.originalShadows.length := origScan.length_eq ▸ (List.getElem?_eq_some_iff.mp hk0).1
      have skAt : c.originalShadows[k0]? = some c.originalShadows[k0] := List.getElem?_eq_getElem k0Sh
      have hsl : c.shadowSlot mk.former.index = c.originalShadows[k0].former.index := by
        unfold Compiler.shadowSlot Compiler.renames
        exact renames_member pubNd' hk0 skAt
      rw [hsl] at hs
      have k0i : k0 = i := idx_inj shNd1 skAt tAt hs
      subst k0i
      obtain rfl := Option.some.inj (hk0.symm.trans mAt₀)
      have member : IndMember mk.former.index c.heads true := by
        have := indMember_of_mem (c.publicBlock.members.map (·.former.index)) mk.former.index
          (List.mem_map_of_mem (f := fun x : Member => x.former.index) (List.mem_of_getElem? hk0))
        simpa [Compiler.heads,List.map_map,Function.comp_def] using this
      have lv : us0 = c.levels := uniform_head_levels (uniform_strip (uni rfl) _ _ hT) sp member
      have := closePi_hdC openRaw ctor.numFields
      rw [hlen] at this
      rw [this]
      simp only [hdC,hT,Option.bind_some,hdC_T,lv]
    · exfalso
      have other : ∀ x ∈ c.publicBlock.members, x.former.index ≠ i0 := by
        intro x hx e
        obtain ⟨k0,hk0⟩ := List.getElem?_of_mem hx
        exact hm ⟨k0,x,hk0,e⟩
      have hsl : c.shadowSlot i0 = i0 := by
        unfold Compiler.shadowSlot Compiler.renames
        exact renames_other other
      rw [hsl] at hs
      subst hs
      exact scopeClear_head sp rfl (scopeClear_strip sc _ _ hT) (Or.inl hiddenT)
  · -- an auxiliary former cannot be the own shadow former
    have inA : a ∈ aux := (inAux.subset (p2.subset (p5.subset ha)))
    have disj := (List.nodup_append.mp shNd').2.2
    exact absurd hidx.symm (disj _ (List.mem_map_of_mem (f := fun x : Member => x.former.index)
      (List.mem_of_getElem? tAt)) _ (List.mem_map_of_mem (f := fun x : Member => x.former.index)
      (List.mem_map_of_mem (f := Auxiliary.shadow) inA)))


/-! ## The recogniser's constructor grouping -/

section Grouping
open VLean.CoreSoundness
open VLean.FamilySoundness.NestedPublicBridge (records)

theorem term_getAppFn (nm : Names) {T : Expr} {i : Nat} {us : List Level} (h : headC T = some (i,us)) :
    ConLeche.Expr.getAppFn (term nm id T) = .const (nm.constant i) (us.map (level nm)) := by
  induction T with
  | app f x ihf _ =>
    simp only [headC] at h
    simp only [term,ConLeche.Expr.getAppFn,ihf h]
  | const c us' =>
    simp only [headC,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | _ => simp [headC] at h

theorem stripPis_term (nm : Names) :
    ∀ (k : Nat) (e T : Expr), stripP k e = some T →
      ∃ bs, ConLeche.Expr.stripPis k (term nm id e) = some (bs,term nm id T)
  | 0, e, T, h => by
    simp only [stripP,Option.some.injEq] at h
    subst h
    exact ⟨[],rfl⟩
  | k + 1, e, T, h => by
    cases e <;> simp only [stripP] at h <;> try contradiction
    rename_i a b
    obtain ⟨bs,hb⟩ := stripPis_term nm k b T h
    exact ⟨term nm id a :: bs,by simp [term,ConLeche.Expr.stripPis,hb]⟩

theorem levels_translate (n : Names) (nU : Nat) :
    (universes nU 0).map (level (declarationNames n (familyFormals nU))) =
      (familyFormals nU).map ConLeche.Level.param := by
  simp only [universes,familyFormals,List.map_map]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  simp [Function.comp,level,declarationNames,List.getElem?_map,this]

theorem findIdx_member (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j) :
    ∀ (L : List Member), (L.map (·.former.index)).Nodup → ∀ (i : Nat) (m : Member), L[i]? = some m →
      (L.map fun x => n.constant x.former.index).findIdx? (· == n.constant m.former.index) = some i
  | [], _, i, m, h => by simp at h
  | l :: L, nd, i, m, h => by
    simp only [List.map_cons,List.nodup_cons] at nd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst h
      simp [List.findIdx?_cons]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have ne : (n.constant l.former.index == n.constant m.former.index) = false := by
        have : l.former.index ≠ m.former.index := fun e =>
          nd.1 (e ▸ List.mem_map_of_mem (f := fun x : Member => x.former.index) (List.mem_of_getElem? h))
        simpa using fun e => this (inj _ _ e)
      simp only [List.map_cons,List.findIdx?_cons,ne]
      simp [findIdx_member n inj L nd.2 i m h]

theorem filter_group {α β : Type} (F : α → List β) (q : β → Option Nat) :
    ∀ (L : List α) (off : Nat),
      (∀ (i : Nat) (a : α), L[i]? = some a → ∀ x ∈ F a, q x = some (off + i)) →
      ∀ (m : Nat) (a : α), L[m]? = some a →
        (L.flatMap F).filter (fun x => q x == some (off + m)) = F a
  | [], _, _, m, a, h => by simp at h
  | l :: L, off, hq, m, a, h => by
    have hl : ∀ x ∈ F l, q x = some off := fun x hx => by simpa using hq 0 l rfl x hx
    have hrest : ∀ x ∈ L.flatMap F, ∃ i, q x = some (off + 1 + i) := by
      intro x hx
      obtain ⟨a',ha',hx'⟩ := List.mem_flatMap.mp hx
      obtain ⟨i,hi⟩ := List.getElem?_of_mem ha'
      exact ⟨i,by simpa [Nat.add_assoc,Nat.add_comm 1 i] using hq (i+1) a' (by simpa using hi) x hx'⟩
    simp only [List.flatMap_cons,List.filter_append]
    cases m with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst h
      have e1 : (F l).filter (fun x => q x == some (off + 0)) = F l := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp [hl x hx]
      have e2 : (L.flatMap F).filter (fun x => q x == some (off + 0)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        obtain ⟨i,hi⟩ := hrest x hx
        simp [hi]; omega
      rw [e1,e2]; simp
    | succ m =>
      simp only [List.getElem?_cons_succ] at h
      have e1 : (F l).filter (fun x => q x == some (off + (m + 1))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp [hl x hx]
      have ih := filter_group F q L (off + 1) (fun i a' ha' x hx => by
        simpa [Nat.add_assoc,Nat.add_comm 1 i] using hq (i+1) a' (by simpa using ha') x hx) m a h
      rw [e1,List.nil_append,show off + (m + 1) = off + 1 + m by omega]
      exact ih


/-- A raw constructor with the right head is grouped to its own member by the recogniser. -/
theorem ctorMember_of_head (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (L : List Member) (nd : (L.map (·.former.index)).Nodup) (nU nP : Nat)
    {i : Nat} {m : Member} (hm : L[i]? = some m) {ctor : Constructor}
    (hd : hdC (nP + ctor.numFields) ctor.type = some (m.former.index,universes nU 0)) :
    ConLeche.ctorMember? (L.map fun x => n.constant x.former.index) (familyFormals nU) nP
      (ctor.toConstant.translate n (familyFormals nU),ctor.numFields) = some i := by
  obtain ⟨T,hT,hh⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨bs,hb⟩ := stripPis_term (declarationNames n (familyFormals nU)) _ _ _ hT
  have strip : ConLeche.Expr.stripPis (nP + ctor.numFields)
      (ctor.toConstant.translate n (familyFormals nU)).type =
      some (bs,term (declarationNames n (familyFormals nU)) id T) := hb
  unfold ConLeche.ctorMember?
  simp only [strip]
  rw [term_getAppFn _ hh]
  have lv := levels_translate n nU
  simp only [ConLeche.memberIdxAt?]
  have : (List.map (level (declarationNames n (familyFormals nU))) (universes nU 0) ==
      List.map ConLeche.Level.param (familyFormals nU)) = true := by rw [lv]; exact beq_self_eq_true _
  simp only [this,ite_true]
  exact findIdx_member n inj L nd i m hm

end Grouping

section Groups
open VLean.CoreSoundness
open VLean.FamilySoundness.NestedPublicBridge (records)

/-- **The recogniser's constructor grouping is the public block's.** For the public stream of a
certified nested block, the members of any `readBlock` reading carry exactly the translations of
their own constructors, for any injective naming of constants. -/
theorem Certificate.shape_groups {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j) {shape : ConLeche.BlockShape}
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape) :
    shape.members.map (·.ctors) = p.original.members.map fun m => m.ctors.map fun d =>
      (d.toConstant.translate n (familyFormals p.original.numUniverses),d.numFields) := by
  obtain ⟨pubNd,-⟩ := cert.indices_nodup
  obtain ⟨hnP,-,hne,-,-,-,-,cvTs,cs,rs,nIdxs,hsp,hk,hrs,hnI,-,-,hmem,hrecs⟩ :=
    ConLeche.readBlock_inv hread
  rw [VLean.FamilySoundness.NestedCheckedInstall.split_records] at hsp
  have hsp' := Option.some.inj hsp
  simp only [Prod.mk.injEq] at hsp'
  obtain ⟨hA,hB,-⟩ := hsp'
  have hlenG : (ConLeche.blockGroups shape.memberNames shape.lps shape.nP shape.k
      (cs.map fun c => (c.1,c.2.2))).length = cvTs.length := by
    rw [ConLeche.blockGroups_length]; exact hk.symm
  obtain ⟨hcv,hid,hct⟩ := ConLeche.blockMembers_proj (cvTs := cvTs) (nIdxs := nIdxs)
    (groups := ConLeche.blockGroups shape.memberNames shape.lps shape.nP shape.k
      (cs.map fun c => (c.1,c.2.2))) (hnI.trans hk.symm) hlenG
  rw [← hmem] at hcv hid hct
  rw [hct]
  -- the data of the reading
  have flat : cs.map (fun c => (c.1,c.2.2)) = p.original.members.flatMap fun m => m.ctors.map fun d =>
      (d.toConstant.translate n (familyFormals p.original.numUniverses),d.numFields) := by
    rw [← hB]; simp [List.map_flatMap,List.map_map,Function.comp_def]
  have kLen : shape.k = p.original.members.length := by
    rw [← hk,← hA]; simp
  have names : shape.memberNames = p.original.members.map fun m => n.constant m.former.index := by
    have : shape.memberNames = (shape.members.map (·.cvT)).map (·.name) := by
      simp [ConLeche.BlockShape.memberNames]
    rw [this,hcv,← hA]
    simp [Constant.translate]
  have lps : shape.lps = familyFormals p.original.numUniverses := by
    obtain ⟨ms,rest,hms⟩ : ∃ ms rest, shape.members = ms :: rest := by
      cases h : shape.members with
      | nil => exact absurd h hne
      | cons a r => exact ⟨a,r,rfl⟩
    have e := hcv
    rw [hms,← hA] at e
    cases hm : p.original.members with
    | nil => rw [hm] at e; simp at e
    | cons m0 ms0 =>
      rw [hm] at e
      simp only [List.map_cons,List.cons.injEq] at e
      simp [ConLeche.BlockShape.lps,hms,e.1,Constant.translate]
  have hq : ∀ (i : Nat) (a : Member), p.original.members[i]? = some a → ∀ x ∈ (a.ctors.map fun d =>
        (d.toConstant.translate n (familyFormals p.original.numUniverses),d.numFields)),
      ConLeche.ctorMember? shape.memberNames shape.lps shape.nP x = some (0 + i) := by
    intro i a ha x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hd
    have head := cert.originalCtor_head ha hj
    have hlev : c.levels = universes p.original.numUniverses 0 := by simp [Compiler.levels,cert.original]
    rw [hlev] at head
    rw [names,lps,hnP,Nat.zero_add]
    exact ctorMember_of_head n inj p.original.members pubNd _ _ ha head
  unfold ConLeche.blockGroups
  rw [flat,names,lps,hnP]
  split
  · next h1 =>
    have : p.original.members.length = 1 := by rw [← kLen]; simpa using h1
    obtain ⟨m1,hm1⟩ := List.length_eq_one_iff.mp this
    rw [hm1]; simp
  · next h1 =>
    apply List.ext_getElem
    · simp [kLen]
    · intro m h2 h3
      simp only [List.getElem_map,List.getElem_range]
      have h4 : m < p.original.members.length := by simpa using h3
      have hmem' : p.original.members[m]? = some p.original.members[m] := List.getElem?_eq_getElem h4
      have := filter_group (fun a : Member => a.ctors.map fun d =>
        (d.toConstant.translate n (familyFormals p.original.numUniverses),d.numFields))
        (fun x => ConLeche.ctorMember? shape.memberNames shape.lps shape.nP x) p.original.members 0 hq m _ hmem'
      rw [Nat.zero_add] at this
      rw [names,lps,hnP] at this
      exact this

end Groups

end VLean.Core.Families.Nested
