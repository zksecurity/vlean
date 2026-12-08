import Proof.Families.MutualStoredCrest
import Proof.Families.RecursiveRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Constructor `j` of member `c` in the model containing every former.
The fields are those of `RecursiveConstructorAt`, at an arbitrary member. -/
structure MutualConstructorAt (p : ConLeche.BlockShape) (c j : Nat) (E : ConLeche.Env)
    (M M' : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    extends RecursiveStoredCrest p c j where
  noVar : (blkCtor p c j).1.type.hasFvar = false
  levels : (blkCtor p c j).1.type.allLevelParamsDefined p.lps = true
  lbr : (blkCtor p c j).1.type.looseBVarsBounded 0 = true
  refs : (blkCtor p c j).1.type.constsResolve E = true
  typed : ∀ φ, WellDenotedTy M' φ ConLeche.σ₀ ConLeche.ρ₀ (blkCtor p c j).1.type
  params : ∀ φ, TeleEq (teleS M' φ p.nP (blkCtor p c j).1.type) ((BlockData.ofRun M p isorts).params φ)

/-- `RecursiveConstructorAt` is the member-0 instance. -/
def RecursiveConstructorAt.toMutual {p : ConLeche.BlockShape} {j : Nat} {E : ConLeche.Env}
    {M M' : ConLeche.Name → List Nat → V} {isorts : List (List ConLeche.Level)}
    (r : RecursiveConstructorAt p j E M M' isorts) : MutualConstructorAt p 0 j E M M' isorts :=
  ⟨r.toRecursiveStoredCrest,r.noVar,r.levels,r.lbr,r.refs,r.typed,r.params⟩

/-- Build the constructor row of member `i` from its opening. The common
parameter telescope (e.g. `MutualFamily.fixedPointFields`) is a premise. -/
theorem MutualOpening.constructorAt {b L i member c cl G n} (o : MutualOpening b L i member c cl G n)
    (injective : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
    (closed : Closed b.numUniverses c.type) (formed : ∃ u, HasSort G c.type u)
    {E : ConLeche.Env} (M : ConLeche.Name → List Nat → V) (mF : EnvModel V E)
    (staged : CoreSoundness.Agreements G.1 G.2 n E) (isorts : List (List ConLeche.Level))
    (params : ∀ φ, TeleEq (teleS mF.M φ b.numParams (c.toConstant.translate n (familyFormals b.numUniverses)).type)
      ((BlockData.ofRun M (mutualBlock b n normalized result) isorts).params φ)) :
    Nonempty (MutualConstructorAt (mutualBlock b n normalized result) i j E M mF.M isorts) := by
  let p := mutualBlock b n normalized result
  let ps := familyFormals b.numUniverses
  let ns := declarationNames n ps
  let T := (c.toConstant.translate n ps).type
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have lps : p.lps = ps := mutualBlock_lps b n normalized result (by omega)
  have hit := o.ctorHit normalized result j atCtor
  have eqT : (blkCtor p i j).1.type = T := congrArg (·.1.type) hit
  obtain ⟨crest⟩ := o.storedCrest injective distinct numParams normalized result j atCtor
  have arity : ps.length = b.numUniverses := by simp [ps,familyFormals]
  have sg := agreementsAtFormals (Γ := G) staged ps
  obtain ⟨u,sort⟩ := formed
  have resolved : T.constsResolve E = true := closedCheckResolves mF sg.environment sort.choose_spec.1 closed.1
  have noVar : T.hasFvar = false := by
    suffices ∀ e : Expr, e.fvb = 0 → (term ns id e).hasFvar = false from this c.type closed.1
    intro e; induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
  refine ⟨⟨crest,eqT ▸ noVar,?_,?_,eqT ▸ resolved,?_,?_⟩⟩
  · rw [eqT,lps]; exact templateLevels n ps _ (arity ▸ closed.2.2)
  · rw [eqT]; apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    change (term ns id c.type).bvarBound ≤ 0
    rw [boundedTerm,closed.2.1]; exact Nat.le_refl _
  · rw [eqT]; exact sort.closedDenotation mF sg (arity ▸ closed)
  · intro φ
    rw [eqT]
    exact params φ

end VLean.Core.Families
