import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.QuotientHistoryExample
import Proof.TermAdmission.PublicAxiomCorollaries

/- Non-vacuity of the canonical `Quot.sound` axiom: after Eq at slots 0 to 2 and
Quot, Quot.mk, Quot.lift and Quot.ind at slots 3 to 6, the point at slot 7 admits
`Quot.sound` with its Core de Bruijn type
`∀ α r a b, r a b → Eq.{u} (Quot r) (Quot.mk r a) (Quot.mk r b)` over one universe.
The history is covered, authenticated, and has no axiom besides it. -/
set_option autoImplicit false
namespace VLean.TermAdmission.QuotientSoundWitness
open Core Core.Admission Core.Families CoreSoundness
open Core.Admission.QuotientPackage (Part template)
open Core.Families.Example (plug plugCorrect appCheck piCheck atIndex)
open Core.Recursive (baseFull)
open QuotientHistoryExample (c4 h4 c0 quotientHistory)

def lvl : Level := .param 0
def prop : Expr := .sort .zero
def sortU : Expr := .sort lvl

/-- The relation type `α → α → Prop` under a binder for `α`. -/
def relationBound : Expr := .pi (.bvar 0) (.pi (.bvar 1) prop)

def quotAt (α r : Expr) : Expr := .app (.app (.const 3 [lvl]) α) r
def mkAt (α r x : Expr) : Expr := .app (.app (.app (.const 4 [lvl]) α) r) x
def eqAt (A x y : Expr) : Expr := .app (.app (.app (.const 0 [lvl]) A) x) y
def conclusion (α r a b : Expr) : Expr := eqAt (quotAt α r) (mkAt α r a) (mkAt α r b)

/-- `Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Quot.mk r a = Quot.mk r b`
with Eq, Quot and Quot.mk at slots 0, 3 and 4. -/
def soundType : Expr :=
  .pi sortU (.pi relationBound (.pi (.bvar 1) (.pi (.bvar 2)
    (.pi (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
      (conclusion (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1))))))

def sound : Point := ⟨7,ConLeche.quotSoundName,1,soundType,.axiomDecl⟩

/-! The binders opened one at a time, with the fvar index the opening rule picks. -/

def alpha : Expr := .fvar 0 sortU
def relType : Expr := .pi alpha (.pi alpha prop)
def rel : Expr := .fvar 1 relType
def left : Expr := .fvar 2 alpha
def right : Expr := .fvar 3 alpha
def related : Expr := .app (.app rel left) right

def bodyOf : Expr → Expr
  | .pi _ b => b
  | e => e

def open1 : Expr := plug [alpha] 0 (bodyOf soundType)
def open2 : Expr := plug [rel] 0 (bodyOf open1)
def open3 : Expr := plug [left] 0 (bodyOf open2)
def open4 : Expr := plug [right] 0 (bodyOf open3)
def open5 : Expr := plug [.fvar 4 related] 0 (bodyOf open4)

private theorem eqHit : c4.1.constType 0 1 QuotientPackage.eqType 0 :=
  .inl (.inl (.inl (.inl (.inr ⟨_,.head _,rfl,rfl,rfl⟩))))
private theorem quotHit : c4.1.constType 3 1 (template 0 3 4 .former) 0 := .inl (.inl (.inl (.inr ⟨rfl,rfl,rfl⟩)))
private theorem mkHit : c4.1.constType 4 1 (template 0 3 4 .ctor) 0 := .inl (.inl (.inr ⟨rfl,rfl,rfl⟩))

private theorem eqInst : LInstS QuotientPackage.eqType [lvl] QuotientPackage.eqType := by
  shiftedLevels
private theorem quotInst : LInstS (template 0 3 4 .former) [lvl] (template 0 3 4 .former) := by shiftedLevels
private theorem mkInst : LInstS (template 0 3 4 .ctor) [lvl] (template 0 3 4 .ctor) := by shiftedLevels

private theorem constAt {i : Nat} {t : Expr} (hit : c4.1.constType i 1 t 0) (inst : LInstS t [lvl] t)
    (lc : t.lbr = 0) : Core.Check c4.1 c4.2 (.const i [lvl]) t :=
  baseFull (.check_const i 1 0 [lvl] t t rfl hit inst ⟨rfl,lc⟩)

private theorem checkSortU : Core.Check c4.1 c4.2 sortU (.sort (.succ lvl)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem checkProp : Core.Check c4.1 c4.2 prop (.sort (.succ .zero)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem checkAlpha : Core.Check c4.1 c4.2 alpha sortU := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem checkRel : Core.Check c4.1 c4.2 rel relType := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem checkLeft : Core.Check c4.1 c4.2 left alpha := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem checkRight : Core.Check c4.1 c4.2 right alpha := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem checkRelType : Core.Check c4.1 c4.2 relType (.sort (.max lvl (.succ .zero))) := by
  have inner : Core.Check c4.1 c4.2 (.pi alpha prop) (.sort (.max lvl (.succ .zero))) :=
    piCheck (Γ := c4) (A := alpha) (B := prop) (u := lvl) (v := .succ .zero) checkAlpha checkProp
      (by shiftedImax) rfl
  exact piCheck (Γ := c4) (A := alpha) (B := .pi alpha prop) (u := lvl) (v := .max lvl (.succ .zero))
    checkAlpha inner (by shiftedImax) rfl

private theorem checkQuot : Core.Check c4.1 c4.2 (quotAt alpha rel) sortU := by
  have f := appCheck (Γ := c4) (B := .pi (.pi (.bvar 0) (.pi (.bvar 1) prop)) sortU)
    (constAt quotHit quotInst rfl) checkAlpha rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := c4) (B := sortU) f checkRel rfl (by decide) ⟨rfl,rfl⟩

private theorem checkMkAt {x : Expr} (hx : Core.Check c4.1 c4.2 x alpha) (lx : x.lbr = 0) :
    Core.Check c4.1 c4.2 (mkAt alpha rel x) (quotAt alpha rel) := by
  have f := appCheck (Γ := c4) (B := .pi (.pi (.bvar 0) (.pi (.bvar 1) prop))
      (.pi (.bvar 1) (.app (.app (.const 3 [lvl]) (.bvar 2)) (.bvar 1))))
    (constAt mkHit mkInst rfl) checkAlpha rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := c4) (B := .pi alpha (.app (.app (.const 3 [lvl]) alpha) (.bvar 1)))
    f checkRel rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := c4) (B := quotAt alpha rel) g hx lx (by decide)
    ⟨by simp [Expr.lbr,alpha,rel,relType,sortU,prop,lx],rfl⟩

private theorem checkConclusion : Core.Check c4.1 c4.2 (conclusion alpha rel left right) prop := by
  have f := appCheck (Γ := c4) (B := .pi (.bvar 0) (.pi (.bvar 1) prop))
    (constAt eqHit eqInst rfl) checkQuot rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := c4) (B := .pi (quotAt alpha rel) prop) f (checkMkAt checkLeft rfl) rfl (by decide)
    ⟨by decide,rfl⟩
  exact appCheck (Γ := c4) (B := prop) g (checkMkAt checkRight rfl) rfl (by decide) ⟨by decide,rfl⟩

private theorem checkRelated : Core.Check c4.1 c4.2 related prop := by
  have f := appCheck (Γ := c4) (B := .pi alpha prop) checkRel checkLeft rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := c4) (B := prop) f checkRight rfl (by decide) ⟨rfl,rfl⟩

private theorem checkOpen4 : Core.Check c4.1 c4.2 open4 prop :=
  piCheck (Γ := c4) (A := related) (B := conclusion alpha rel left right) (u := .zero) (v := .zero)
    checkRelated checkConclusion (.limax_zero_r _) (by decide)

private theorem checkOpen3 : Core.Check c4.1 c4.2 open3 prop :=
  piCheck (Γ := c4) (A := alpha) (B := bodyOf open3) (u := lvl) (v := .zero) checkAlpha checkOpen4
    (.limax_zero_r _) (by decide)

private theorem checkOpen2 : Core.Check c4.1 c4.2 open2 prop :=
  piCheck (Γ := c4) (A := alpha) (B := bodyOf open2) (u := lvl) (v := .zero) checkAlpha checkOpen3
    (.limax_zero_r _) (by decide)

private theorem checkOpen1 : Core.Check c4.1 c4.2 open1 prop :=
  piCheck (Γ := c4) (A := relType) (B := bodyOf open1) (u := .max lvl (.succ .zero)) (v := .zero)
    checkRelType checkOpen2 (.limax_zero_r _) (by decide)

theorem checkSound : Core.Check c4.1 c4.2 soundType prop :=
  piCheck (Γ := c4) (A := sortU) (B := bodyOf soundType) (u := .succ lvl) (v := .zero)
    checkSortU checkOpen1 (.limax_zero_r _) (by decide)

/-- Only slots 0, 1 and 2 carry types after Eq. -/
private theorem freshAfterEq (i : Nat) (high : 2 < i) : Fresh c0 i := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> (subst eq; exact absurd high (by decide))

theorem authentic : Reserved.pointMatches (canonical h4) sound = true := by decide

private theorem soundStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical h4) p = true)
    c4 sound (publishPoint c4 sound) := by
  refine .admit ?_ (fun _ => authentic) ⟨rfl,rfl,by decide⟩ .zero ⟨_,checkSound,.inl rfl⟩ ?_ ?_
  · rintro n t q ((((old | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩)
    · exact freshAfterEq 7 (by decide) _ _ _ old
    all_goals cases h
  · intro v bad; cases bad
  · intro v bad; cases bad

abbrev h6 : List Declaration := .point sound :: h4
abbrev c6 : Context := publishPoint c4 sound

theorem history : Admits h6 c6 := .point quotientHistory (by unfold NewNames; decide) soundStep.dispatch

theorem covered : ∀ x ∈ h6, Covered x := by
  intro x mem
  change x ∈ [_,_,_,_,_,_] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ => by decide
  · trivial
  · trivial
  · trivial
  · trivial
  · exact .inr (.inl ⟨rfl,Core.Families.Example.Equality.member,.head _,.inl rfl⟩)

theorem standardAxiomsOnly : StandardAxiomsOnly h6 := by
  intro later p prior eq isAxiom
  have onlyHead : ∀ q, Declaration.point q ∈ h4 → False := by
    intro q mem
    change Declaration.point q ∈ [_,_,_,_,_] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with h | h | h | h | h <;> cases h
  cases later with
  | nil =>
    obtain ⟨hp,rfl⟩ := List.cons.inj eq.symm
    obtain rfl := Declaration.point.inj hp
    exact ⟨isAxiom,.inr (.inr ⟨rfl,authentic⟩)⟩
  | cons x rest =>
    obtain ⟨_,tail⟩ := List.cons.inj eq.symm
    exact (onlyHead p (by rw [← tail]; exact List.mem_append_right _ (.head _))).elim

theorem axiomHypothesis (V : Type _) [ConLeche.SetTheory V] : AxiomHypothesis V h6 :=
  standardAxiomsOnly_hypothesis V standardAxiomsOnly

/-- The history admits `Quot.sound` at slot 7 and only it. -/
theorem witness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      h.declarations = .point sound :: h4 ∧
      canonical h.declarations 7 = some ConLeche.quotSoundName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      StandardAxiomsOnly h.declarations ∧ AxiomHypothesis V h.declarations ∧
      HasSort c4 sound.type .zero :=
  ⟨c6,⟨h6,history⟩,rfl,by decide,covered,standardAxiomsOnly,axiomHypothesis V,⟨_,checkSound,.inl rfl⟩⟩

end VLean.TermAdmission.QuotientSoundWitness
