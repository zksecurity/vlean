import Proof.Families.IndexedMotive
import Proof.Families.IndexedCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel

theorem OpensWith.rawInstPis {ann Γ p t xs ds z} (op : Opens ann Γ true p t xs ds z) (n : Names) :
    ConLeche.instPisWith (xs.map (term n id)) (term n id t) = some (term n id z) := by
  induction op with
  | nil => rfl
  | @pi t A X B body z d shared xs ds head _ _ _ _ _ _ inst tail ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · change ConLeche.instPisWith (xs.map (term n id))
        ((term n id B).instantiate1 (term n id (.fvar d X))) = _
      rw [← instOne inst n id]
      exact ih
    · contradiction

theorem IndexedConstructor.resultValues {ann F R b m c ps pre mot minor l flag}
    (_ : IndexedConstructor ann F R b m c ps pre mot minor l flag)
    {shifted : Expr} {fields pds domains indices : List Expr}
    (opening : IndexedConstructorOpening ann F b m c ps fields pre pds domains indices shifted)
    (n : Names) (frame : OrderedBinders (ps ++ fields))
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat) (σ : Nat → V)
    {binders raw : List ConLeche.Expr}
    (stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis (ps.length+c.numFields) = some
      (binders,ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields ps.length ++ raw))) :
    (indices.map (term (declarationNames n b.recFormals) id)).map (eval M φ σ ConLeche.ρ₀) =
      raw.map (eval M φ σ (pushList (argumentValues σ (ps ++ fields)) ConLeche.ρ₀)) := by
  let ns := declarationNames n b.recFormals
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let xs := (ps ++ fields).map (term ns id)
  let target := apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (ps ++ indices)
  let E := term ns id target
  have normalized : term ns id shifted = T := translatedShift b n id opening.shift
  have inst : ConLeche.instPisWith xs T = some E := by
    have h := opening.telescope.rawInstPis ns
    rwa [normalized] at h
  have len : xs.length = ps.length+c.numFields := by simp [xs,opening.fieldCount]
  have strip : (T.stripPis (xs.length + 0)).isSome = true := by rw [Nat.add_zero,len,stored]; rfl
  have fvars : ∀ a ∈ xs, a.looseBVarsBounded 0 = true := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    rw [frame.locals x hx]; rfl
  have head : (piBody (xs.length+0) T).getAppFn =
      .const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param) := by
    rw [Nat.add_zero,len,← stripPis_snd_eq_piBody _ stored,ConLeche.Expr.getAppFn_mkAppN]; rfl
  have read := getAppArgs_instPisWithO (M := M) (φ := φ) (σ := σ) xs 0 ConLeche.ρ₀ [] fvars strip inst rfl head
  simp only [piBody,Nat.add_zero,pushList] at read
  have args : E.getAppArgs = (ps ++ indices).map (term ns id) := by
    unfold E target apps
    rw [RecursorProof.translateApps,ConLeche.Expr.getAppArgs_mkAppN]
    rfl
  rw [args,len,← stripPis_snd_eq_piBody _ stored,ConLeche.Expr.getAppArgs_mkAppN,
    argumentsEval ns σ ConLeche.ρ₀ _ frame] at read
  simp only [ConLeche.Expr.getAppArgs,List.nil_append,List.map_append] at read
  have tails := congrArg (List.drop ps.length) read
  rw [List.drop_left' (by simp),List.drop_left' (by simp [ConLeche.structPsAt])] at tails
  exact tails

end VLean.Core.Families
