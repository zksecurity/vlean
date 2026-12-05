import Proof.TermAdmission.QuotientHistoryExample
import Proof.TermAdmission.EqualityElimination

/- Quot.lift fires after the admitted quotient package of QuotientHistoryExample.
The carrier is the proposition `Eq.{1} Prop point point`, so the lift universe is
zero and the representative condition takes its Check branch with Eq.refl. -/
set_option autoImplicit false
namespace VLean.TermAdmission.QuotientLiftExample
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (appCheck piCheck atIndex)
open CoreSoundness.IotaWitness (spine)
open QuotientHistoryExample (c4 h4 quotientHistory)
open EqualityElimination (one prop point eqE reflE ctorAt)

def carrier : Expr := eqE prop point point
def value : Expr := reflE prop point
def relation : Expr := .app (.const 0 [.zero]) carrier
def rep : Expr := .app (.app (.app (.const 4 [.zero]) carrier) relation) value
def fn : Expr := .lam carrier point
def related : Expr := .app (.app relation (.bvar 1)) (.bvar 0)
def respects : Expr := .lam carrier (.lam carrier (.lam related value))
def body : Expr := .app (.app (.app (.app (.app (.app (.const 5 [.zero,one]) carrier)
  relation) prop) fn) respects) rep

private theorem reflHit : c4.1.constType 1 1 Core.Families.Example.Equality.constructorType 0 :=
  .inl (.inl (.inl (.inl (.inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩))))

private theorem checkPoint : Core.Check c4.1 c4.2 point prop :=
  piCheck (Γ := c4) (A := prop) (B := .bvar 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.limax_zero_r _) rfl

theorem checkValue : Core.Check c4.1 c4.2 value carrier := by
  have h := appCheck (Γ := c4) (B := .pi (.bvar 0) (eqE (.bvar 1) (.bvar 0) (.bvar 0))) (ctorAt reflHit)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := c4) (A := prop) (B := eqE prop (.bvar 0) (.bvar 0)) h checkPoint rfl (by decide) ⟨rfl,rfl⟩

/-- Quot.lift fires on Quot.mk and beta discards the representative. -/
theorem reduces : Core.Red c4.1 c4.2 body point := by
  let w : QuotientRows.Row := {
    elim := 5, ctor := 4, recProvider := 0, ctorProvider := 0, first := [.zero], ctorLevels := [.zero]
    args := [carrier,relation,prop,fn,respects,rep], «prefix» := [carrier,relation,prop,fn,respects]
    tail := [], ctorArgs := [carrier,relation,value], major := rep
    constructorApp := rep, fn := fn, x := value }
  have fire : Core.Red c4.1 c4.2 body (.app fn value) := by
    apply Core.Recursive.deriveFull
    apply Core.Recursive.FullRow.lift
    apply Core.Recursive.LiftStep.red_quot_lift w .zero one
    · exact ⟨rfl,rfl,.inl (.inr ⟨rfl,rfl,rfl⟩)⟩
    · exact ⟨rfl,rfl,.inl (.inl (.inr ⟨rfl,rfl,rfl⟩))⟩
    · rfl
    · exact .inl rfl
    · exact ⟨carrier,carrier,relation,relation,atIndex rfl,atIndex rfl,fun ne => (ne rfl).elim,
        atIndex rfl,atIndex rfl,fun ne => (ne rfl).elim⟩
    · exact ⟨spine 5 [.zero,one] w.args,rfl,rfl,atIndex rfl,.inl rfl,spine 4 [.zero] w.ctorArgs,rfl,
        atIndex rfl,rfl⟩
    · exact .inr ⟨carrier,carrier,atIndex rfl,checkValue,fun ne => (ne rfl).elim⟩
    · exact ⟨rfl,rfl⟩
  exact baseFull (.red_trans _ _ _ fire (Core.Recursive.beta rfl (by decide) ⟨rfl,rfl⟩) ⟨rfl,rfl⟩)

theorem witness (V : Type _) [ConLeche.SetTheory V] :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let carrier : Expr := .app (.app (.app (.const 0 [one]) prop) point) point
    let value : Expr := .app (.app (.const 1 [one]) prop) point
    let relation : Expr := .app (.const 0 [.zero]) carrier
    let rep : Expr := .app (.app (.app (.const 4 [.zero]) carrier) relation) value
    let fn : Expr := .lam carrier point
    let related : Expr := .app (.app relation (.bvar 1)) (.bvar 0)
    let respects : Expr := .lam carrier (.lam carrier (.lam related value))
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 5 [.zero,one]) carrier)
      relation) prop) fn) respects) rep
    let decl (i : Nat) (k : QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,3,4⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations =
        [.quotient (decl 6 .ind),.quotient (decl 5 .lift),.quotient (decl 4 .ctor),
          .quotient (decl 3 .former),.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 5 = some ConLeche.quotLiftName ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Check Γ.1 Γ.2 value carrier ∧
      Core.Red Γ.1 Γ.2 body point := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  let h : Admitted c4 := ⟨h4,quotientHistory⟩
  have covers : ∀ x ∈ h.declarations, Covered x := by
    intro x mem
    change x ∈ [_,_,_,_,_] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · trivial
    · exact .inr (.inl ⟨rfl,Core.Families.Example.Equality.member,.head _,.inl rfl⟩)
  exact ⟨c4,h,_,rfl,by decide,by decide,covers,trivial,checkValue,reduces⟩

end VLean.TermAdmission.QuotientLiftExample
