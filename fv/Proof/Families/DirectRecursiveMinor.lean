import Proof.Families.DirectRuleBody
import Proof.Families.DirectRecursiveCarrier

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem directRecursiveMinorValue (b : Block) (m : Member) (c : Constructor)
    (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (xs : List V) (j : Nat) (bound : j < xs.length) :
    let ns := declarationNames n b.recFormals
    let T := directRecursiveMinor (directMajor b m) (.const c.index (universes b.numUniverses b.large.toNat)) j
    let vs := (familyFormals b.numUniverses).map φ
    eval M φ ConLeche.σ₀ (pushList (xs.take (j+1)) ConLeche.ρ₀) (term ns id T) =
      piV (M (n.constant m.former.index) vs) fun x =>
        piV (app (xs.getD 0 empty) x) fun _ =>
          app (xs.getD 0 empty) (app (M (n.constant c.index) vs) x) := by
  let ns := declarationNames n b.recFormals
  let ρ := pushList (xs.take (j+1)) ConLeche.ρ₀
  have motive : ρ j = xs.getD 0 empty := readPushedMotive xs ConLeche.ρ₀ j bound
  dsimp only [directRecursiveMinor,directMajor,term]
  rw [selectedFormals b n]
  simp only [eval_forallE,eval_app,eval_const,eval_bvar,ConLeche.push,List.map_map,Function.comp_def,ConLeche.Level.eval]
  change piV _ (fun x => piV (app (ρ j) x) (fun _ => app (ρ j) _)) = _
  rw [motive]
  rfl

theorem directRecursiveFieldMember (b : Block) (m : Member) (c : Constructor)
    (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (count : c.numFields = 1)
    (raw : let head := Expr.const m.former.index (universes b.numUniverses 0)
      c.type = .pi head head) {fs : List V}
    (fit : FitsS (teleS M φ c.numFields (c.toConstant.translate n (familyFormals b.numUniverses)).type) fs) :
    ∃ x, fs = [x] ∧ x ∈ˢ M (n.constant m.former.index) ((familyFormals b.numUniverses).map φ) := by
  let T := ConLeche.Expr.const (n.constant m.former.index)
    ((familyFormals b.numUniverses).map .param)
  have h : (c.toConstant.translate n (familyFormals b.numUniverses)).type = .forallE T T := by
    change term _ id c.type = _
    rw [raw]
    have form : (universes b.numUniverses 0).map (level (declarationNames n (familyFormals b.numUniverses))) =
        (familyFormals b.numUniverses).map .param := by
      exact rawLevels n b.numUniverses
    simp only [term,form,T]
    rfl
  rw [h,count] at fit
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp fit.length_eq
  have mem := (FitsS_cons.mp fit).1
  refine ⟨x,rfl,?_⟩
  simpa only [T,evalS,eval_const,List.map_map,Function.comp_def,ConLeche.Level.eval] using mem

theorem directRecursiveBranch (b : Block) (m : Member) (c : Constructor)
    (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (xs fs hs : List V) (j : Nat) (bound : j < xs.length)
    (count : c.numFields = 1)
    (raw : let head := Expr.const m.former.index (universes b.numUniverses 0)
      c.type = .pi head head)
    (fit : FitsS (teleS M φ c.numFields (c.toConstant.translate n (familyFormals b.numUniverses)).type) fs)
    (one : hs.length = 1)
    (ih : hs.getD 0 empty ∈ˢ app (xs.getD 0 empty) (fs.getD 0 empty))
    (minor : xs.getD (j+1) empty ∈ˢ eval M φ ConLeche.σ₀ (pushList (xs.take (j+1)) ConLeche.ρ₀)
      (term (declarationNames n b.recFormals) id (directRecursiveMinor (directMajor b m)
        (.const c.index (universes b.numUniverses b.large.toNat)) j))) :
    appList (xs.getD (1+j) empty) (fs ++ hs) ∈ˢ
      app (xs.getD 0 empty) (appList (M (n.constant c.index) ((familyFormals b.numUniverses).map φ)) fs) := by
  obtain ⟨x,rfl,xin⟩ := directRecursiveFieldMember b m c n M φ count raw fit
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp one
  rw [directRecursiveMinorValue b m c n M φ xs j bound] at minor
  have first := app_mem_piV (B := fun x => piV (app (xs.getD 0 empty) x) fun _ =>
    app (xs.getD 0 empty) (app (M (n.constant c.index) ((familyFormals b.numUniverses).map φ)) x)) minor xin
  have branch := app_mem_piV (B := fun _ => app (xs.getD 0 empty)
    (app (M (n.constant c.index) ((familyFormals b.numUniverses).map φ)) x)) first ih
  rw [Nat.add_comm 1 j]
  exact branch

end VLean.Core.Families
