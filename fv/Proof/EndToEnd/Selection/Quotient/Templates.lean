import Batteries.Tactic.OpenPrivate
import Proof.TermAdmission.QuotientTyping

/-! The four quotient types check in every context that types Eq, Quot and
Quot.mk, at any slots. The derivations use no other fact of the context. In
particular they do not read a type of a literal, so they hold in a selected
history that omits Nat or String. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Templates
open Core Core.Admission CoreSoundness
open Core.Admission.QuotientPackage (Part template eqType)
open private replace fragment piCheck appCheck from Proof.TermAdmission.QuotientTyping

variable {E : Environment} {e f m : Nat}

/-- The carrier, the relation, and the types of the terms bound after them. -/
private abbrev carrier : Expr := .fvar 0 (.sort (.param 0))
private abbrev relationType : Expr := .pi carrier (.pi carrier (.sort .zero))
private abbrev relation : Expr := .fvar 1 relationType
private abbrev quotient (f : Nat) : Expr := .app (.app (.const f [.param 0]) carrier) relation

private theorem sortCheck (u : Level) : CoreSoundness.Check E (.sort u) (.sort (.succ u)) :=
  .check_sort _ ⟨rfl, rfl⟩

private theorem carrierCheck : CoreSoundness.Check E carrier (.sort (.param 0)) :=
  .check_fvar _ _ ⟨rfl, rfl⟩

private theorem relationTypeCheck :
    CoreSoundness.Check E relationType (.sort (.max (.param 0) (.succ .zero))) :=
  piCheck (b := .pi carrier (.sort .zero)) carrierCheck
    (piCheck (b := .sort .zero) carrierCheck (sortCheck .zero) (by imaxFact) rfl rfl)
    (by imaxFact) rfl rfl

private theorem relationCheck : CoreSoundness.Check E relation relationType :=
  .check_fvar _ _ ⟨rfl, rfl⟩

private theorem formerLevels : LInstS (template e f m .former) [.param 0] (template e f m .former) := by
  qLevels

private theorem ctorLevels : LInstS (template e f m .ctor) [.param 0] (template e f m .ctor) := by
  qLevels

private theorem eqLevels : LInstS eqType [.param 1]
    (.pi (.sort (.param 1)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))) := by
  apply LInstS.linsts_pi
  · rfl
  · exact .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
  · exact .linsts_skip _ _ rfl rfl

private theorem quotientCheck {q : Nat} (typed : E.constType f 1 (template e f m .former) q) :
    CoreSoundness.Check E (quotient f) (.sort (.param 0)) := by
  have head : CoreSoundness.Check E (.const f [.param 0]) (template e f m .former) :=
    .check_const _ _ q _ _ _ rfl typed formerLevels ⟨rfl, rfl⟩
  have partial_ : CoreSoundness.Check E (.app (.const f [.param 0]) carrier)
      (.pi relationType (.sort (.param 0))) :=
    appCheck (b := .pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) (.sort (.param 0)))
      head carrierCheck rfl (by decide) rfl ⟨rfl, rfl⟩
  exact appCheck (b := .sort (.param 0)) partial_ relationCheck rfl (by decide) rfl ⟨rfl, rfl⟩

theorem former : ∃ t, CoreSoundness.Check E (template e f m .former) t :=
  ⟨_, piCheck (sortCheck _) (piCheck (a := relationType) (b := .sort (.param 0)) relationTypeCheck
    (sortCheck _) (w := .max (.max (.param 0) (.succ .zero)) (.succ (.param 0))) (by imaxFact) rfl rfl)
    (w := .max (.max (.param 0) (.succ .zero)) (.succ (.param 0))) (by imaxFact) rfl rfl⟩

theorem ctor {q : Nat} (typed : E.constType f 1 (template e f m .former) q) :
    ∃ t, CoreSoundness.Check E (template e f m .ctor) t := by
  have body : CoreSoundness.Check E (.pi carrier (quotient f)) (.sort (.param 0)) :=
    piCheck (b := quotient f) carrierCheck (quotientCheck typed) (by imaxFact) rfl rfl
  exact ⟨_, piCheck (sortCheck _) (piCheck (a := relationType)
    (b := .pi carrier (.app (.app (.const f [.param 0]) carrier) (.bvar 1))) relationTypeCheck body
    (w := .imax (.max (.param 0) (.succ .zero)) (.param 0)) (by imaxFact) rfl rfl)
    (w := .imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.param 0)))
    (by imaxFact) rfl rfl⟩

/-- The motive of the eliminator and the function that it extends. -/
private abbrev target : Expr := .fvar 2 (.sort (.param 1))
private abbrev function : Expr := .fvar 3 (.pi carrier target)
private abbrev left : Expr := .fvar 4 carrier
private abbrev right : Expr := .fvar 5 carrier

private theorem targetCheck : CoreSoundness.Check E target (.sort (.param 1)) :=
  .check_fvar _ _ ⟨rfl, rfl⟩

private theorem related {x y : Expr} (hx : CoreSoundness.Check E x carrier)
    (hy : CoreSoundness.Check E y carrier) (cx : x.lbr = 0) (cy : y.lbr = 0) :
    CoreSoundness.Check E (.app (.app relation x) y) (.sort .zero) := by
  have one : CoreSoundness.Check E (.app relation x) (.pi carrier (.sort .zero)) :=
    appCheck (b := .pi carrier (.sort .zero)) relationCheck hx rfl (by decide) cx
      ⟨by change max 0 x.lbr = 0; rw [cx]; rfl, rfl⟩
  exact appCheck (b := .sort .zero) one hy rfl (by decide) cy
    ⟨by change max (max 0 x.lbr) y.lbr = 0; rw [cx, cy]; rfl, rfl⟩

private theorem applied {x : Expr} (hx : CoreSoundness.Check E x carrier) (cx : x.lbr = 0) :
    CoreSoundness.Check E (.app function x) target :=
  appCheck (a := carrier) (b := target) (.check_fvar _ _ ⟨rfl, rfl⟩) hx rfl (by decide) cx
    ⟨by change max 0 x.lbr = 0; rw [cx]; rfl, rfl⟩

/-- The former of Eq at the universe of the motive. -/
private theorem equalCheck {q : Nat} (typed : E.constType e 1 eqType q) :
    CoreSoundness.Check E (.app (.app (.app (.const e [.param 1]) target) (.app function left))
      (.app function right)) (.sort .zero) := by
  have head : CoreSoundness.Check E (.const e [.param 1])
      (.pi (.sort (.param 1)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))) :=
    .check_const _ _ q _ _ _ rfl typed eqLevels ⟨rfl, rfl⟩
  have one : CoreSoundness.Check E (.app (.const e [.param 1]) target)
      (.pi target (.pi target (.sort .zero))) :=
    appCheck (b := .pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) head targetCheck rfl (by decide) rfl ⟨rfl, rfl⟩
  have two : CoreSoundness.Check E (.app (.app (.const e [.param 1]) target) (.app function left))
      (.pi target (.sort .zero)) :=
    appCheck (b := .pi target (.sort .zero)) one (applied (.check_fvar _ _ ⟨rfl, rfl⟩) rfl)
      rfl (by decide) rfl ⟨rfl, rfl⟩
  exact appCheck (b := .sort .zero) two (applied (.check_fvar _ _ ⟨rfl, rfl⟩) rfl)
    rfl (by decide) rfl ⟨rfl, rfl⟩

/-- Related representatives have equal images. -/
private abbrev respectful (e : Nat) : Expr :=
  .pi carrier (.pi carrier (.pi (.app (.app relation (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.const e [.param 1]) target) (.app function (.bvar 2))) (.app function (.bvar 1)))))

private theorem respectfulCheck {q : Nat} (typed : E.constType e 1 eqType q) :
    CoreSoundness.Check E (respectful e) (.sort .zero) := by
  have step : CoreSoundness.Check E (.pi (.app (.app relation left) right)
      (.app (.app (.app (.const e [.param 1]) target) (.app function left)) (.app function right)))
      (.sort .zero) :=
    piCheck (b := .app (.app (.app (.const e [.param 1]) target) (.app function left)) (.app function right))
      (related (.check_fvar _ _ ⟨rfl, rfl⟩) (.check_fvar _ _ ⟨rfl, rfl⟩) rfl rfl) (equalCheck typed)
      (by imaxFact) rfl rfl
  exact piCheck carrierCheck (piCheck (a := carrier)
    (b := .pi (.app (.app relation left) (.bvar 0))
      (.app (.app (.app (.const e [.param 1]) target) (.app function left)) (.app function (.bvar 1))))
    carrierCheck step (w := .zero) (by imaxFact) rfl rfl) (w := .zero) (by imaxFact) rfl rfl

private abbrev image : Level := .imax (.param 0) (.param 1)

theorem lift {q q' : Nat} (equal : E.constType e 1 eqType q)
    (typed : E.constType f 1 (template e f m .former) q') :
    ∃ t, CoreSoundness.Check E (template e f m .lift) t := by
  have last : CoreSoundness.Check E (.pi (quotient f) target) (.sort image) :=
    piCheck (b := target) (quotientCheck typed) targetCheck (by imaxFact) rfl rfl
  have proof : CoreSoundness.Check E (.pi (respectful e) (.pi (quotient f) target)) (.sort image) :=
    piCheck (b := .pi (quotient f) target) (respectfulCheck equal) last (by imaxFact) rfl rfl
  have map : CoreSoundness.Check E (.pi carrier target) (.sort image) :=
    piCheck (b := target) carrierCheck targetCheck (by imaxFact) rfl rfl
  have body : CoreSoundness.Check E (.pi (.pi carrier target)
      (.pi (.pi carrier (.pi carrier (.pi (.app (.app relation (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.const e [.param 1]) target) (.app (.bvar 3) (.bvar 2)))
          (.app (.bvar 3) (.bvar 1)))))) (.pi (quotient f) target))) (.sort image) :=
    piCheck map proof (by imaxFact) rfl rfl
  have motive : CoreSoundness.Check E (.pi (.sort (.param 1)) (.pi (.pi carrier (.bvar 1))
      (.pi (.pi carrier (.pi carrier (.pi (.app (.app relation (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.const e [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
          (.app (.bvar 3) (.bvar 1)))))) (.pi (quotient f) (.bvar 3)))))
      (.sort (.imax (.succ (.param 1)) image)) :=
    piCheck (sortCheck _) body (by imaxFact) rfl rfl
  exact ⟨_, piCheck (sortCheck _) (piCheck (a := relationType) relationTypeCheck motive
    (w := .imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) image)) (by imaxFact) rfl rfl)
    (w := .imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero))
      (.imax (.succ (.param 1)) image))) (by imaxFact) rfl rfl⟩

/-- The predicate of the induction principle. -/
private abbrev predicate (f : Nat) : Expr := .fvar 2 (.pi (quotient f) (.sort .zero))

private theorem holds {x : Expr} (hx : CoreSoundness.Check E x (quotient f)) (cx : x.lbr = 0) :
    CoreSoundness.Check E (.app (predicate f) x) (.sort .zero) :=
  appCheck (a := quotient f) (b := .sort .zero) (.check_fvar _ _ ⟨rfl, rfl⟩) hx rfl (by decide) cx
    ⟨by change max 0 x.lbr = 0; rw [cx]; rfl, rfl⟩

private abbrev point : Expr := .fvar 3 carrier

private theorem pointCheck {q : Nat} (typed : E.constType m 1 (template e f m .ctor) q) :
    CoreSoundness.Check E (.app (.app (.app (.const m [.param 0]) carrier) relation) point) (quotient f) := by
  have head : CoreSoundness.Check E (.const m [.param 0]) (template e f m .ctor) :=
    .check_const _ _ q _ _ _ rfl typed ctorLevels ⟨rfl, rfl⟩
  have one : CoreSoundness.Check E (.app (.const m [.param 0]) carrier)
      (.pi relationType (.pi carrier (.app (.app (.const f [.param 0]) carrier) (.bvar 1)))) :=
    appCheck (b := .pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))
      (.pi (.bvar 1) (.app (.app (.const f [.param 0]) (.bvar 2)) (.bvar 1))))
      head carrierCheck rfl (Nat.le_of_ble_eq_true rfl) rfl ⟨rfl, rfl⟩
  have two : CoreSoundness.Check E (.app (.app (.const m [.param 0]) carrier) relation)
      (.pi carrier (quotient f)) :=
    appCheck (b := .pi carrier (.app (.app (.const f [.param 0]) carrier) (.bvar 1)))
      one relationCheck rfl (Nat.le_of_ble_eq_true rfl) rfl ⟨rfl, rfl⟩
  exact appCheck (b := quotient f) two (.check_fvar _ _ ⟨rfl, rfl⟩) rfl (Nat.le_of_ble_eq_true rfl) rfl ⟨rfl, rfl⟩

theorem ind {q q' : Nat} (typed : E.constType f 1 (template e f m .former) q)
    (made : E.constType m 1 (template e f m .ctor) q') :
    ∃ t, CoreSoundness.Check E (template e f m .ind) t := by
  have quot := quotientCheck typed
  have minor : CoreSoundness.Check E (.pi carrier (.app (predicate f)
      (.app (.app (.app (.const m [.param 0]) carrier) relation) (.bvar 0)))) (.sort .zero) :=
    piCheck carrierCheck (holds (pointCheck made) rfl) (by imaxFact) rfl rfl
  have major : CoreSoundness.Check E (.pi (quotient f) (.app (predicate f) (.bvar 0))) (.sort .zero) :=
    piCheck quot (holds (x := .fvar 3 (quotient f)) (.check_fvar _ _ ⟨rfl, rfl⟩) rfl) (by imaxFact) rfl rfl
  have body : CoreSoundness.Check E (.pi (.pi carrier (.app (predicate f)
      (.app (.app (.app (.const m [.param 0]) carrier) relation) (.bvar 0))))
      (.pi (quotient f) (.app (predicate f) (.bvar 0)))) (.sort .zero) :=
    piCheck (b := .pi (quotient f) (.app (predicate f) (.bvar 0))) minor major (by imaxFact) rfl rfl
  have motive : CoreSoundness.Check E (.pi (quotient f) (.sort .zero))
      (.sort (.max (.param 0) (.succ .zero))) :=
    piCheck (b := .sort .zero) quot (sortCheck .zero) (by imaxFact) rfl rfl
  have all : CoreSoundness.Check E (.pi (.pi (quotient f) (.sort .zero))
      (.pi (.pi carrier (.app (.bvar 1)
        (.app (.app (.app (.const m [.param 0]) carrier) relation) (.bvar 0))))
        (.pi (quotient f) (.app (.bvar 2) (.bvar 0))))) (.sort .zero) :=
    piCheck motive body (by imaxFact) rfl rfl
  exact ⟨_, piCheck (sortCheck _) (piCheck (a := relationType) relationTypeCheck all
    (w := .zero) (by imaxFact) rfl rfl) (w := .zero) (by imaxFact) rfl rfl⟩

/-- Every template checks where its own references have their types. -/
theorem checked {ds : RecursorRows.Declarations} {part : Part}
    (equal : part = .lift → ∃ q, E.constType e 1 eqType q)
    (quot : part ≠ .former → ∃ q, E.constType f 1 (template e f m .former) q)
    (made : part = .ind → ∃ q, E.constType m 1 (template e f m .ctor) q) :
    ∃ t, Core.Check E ds (template e f m part) t := by
  obtain ⟨t, h⟩ : ∃ t, CoreSoundness.Check E (template e f m part) t := by
    cases part with
    | former => exact former
    | ctor => exact ctor (quot (by decide)).choose_spec
    | lift => exact lift (equal rfl).choose_spec (quot (by decide)).choose_spec
    | ind => exact ind (quot (by decide)).choose_spec (made rfl).choose_spec
  exact ⟨t, Core.Recursive.fullLegacy (f := .check _ _) h⟩

end VLean.EndToEnd.Selection.Templates
