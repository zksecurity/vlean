import Proof.TermAdmission.PointModel
import Proof.TermAdmission.Ownership
import Proof.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model ConLeche.Sem

open ConLeche.SetTheory

-- This uniform valuation remains available to the auxiliary-model proofs.
def Realizers (V : Type _) [ConLeche.SetTheory V] (ds : List Declaration) (a : Nat → List Nat → V) : Prop :=
  ∀ later p prior, ds = later ++ Declaration.point p :: prior → p.value = .axiomDecl →
    ∀ (n : Names) (E : ConLeche.Env) (m : EnvModel V E), Interprets V prior n E m a →
    ∀ ps vs, ps.Nodup → ps.length = p.universes → vs.length = p.universes →
      a p.index vs ∈ˢ evaluate V m.M n ps vs p.type

/-- The selected value belongs to the axiom type in this prefix model. -/
abbrev AxiomMembership {V : Type _} [ConLeche.SetTheory V]
    (M : ConLeche.Name → List Nat → V) (n : Names) (d : Point) (v : List Nat → V) : Prop :=
  ∀ ps vs, List.Nodup ps → ps.length = d.universes → vs.length = d.universes →
    v vs ∈ˢ evaluate V M n ps vs d.type

/-- All universe binders in stored records are interpreted in their own
formal parameters. Rebinding the external parameters preserves the agreements. -/
theorem bindParameters {Γ : Families.Context} {n : Names} {E : ConLeche.Env}
    (a : CoreSoundness.Agreements Γ.1 Γ.2 n E) (ps : List ConLeche.Name) :
    CoreSoundness.Agreements Γ.1 Γ.2 (declarationNames n ps) E :=
  ⟨⟨a.environment.primitiveLookup,a.environment.boolCtorLookup,a.environment.natCtorLookup,
    a.environment.stringLookup,a.environment.stringHead,a.environment.natLookup,
    a.environment.typeLookup,a.environment.definitionLookup⟩,
   ⟨a.projection.tableLookup⟩,a.projectionBodies,⟨a.structureEta.etaFlag⟩,
   ⟨a.recursor.recLookup,a.recursor.ctorLookup,a.recursor.familyLookup,a.recursor.itemLookup⟩,
   ⟨a.recursorDomain.domain⟩,a.recursorK,⟨a.quotientLift.liftLookup,a.quotientLift.mkLookup⟩,
   ⟨a.quotientInd.indLookup⟩⟩

private abbrev binaryNames := (List.range 14).map (fun i => primitiveName (i+1))

theorem pointAgreements {xs : List Declaration} {Γ : Families.Context} {d : Point} {n : Names}
    {E : ConLeche.Env} (earlier : Admits xs Γ) (fresh : Fresh Γ d.index)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    (typeHit : ∃ ci, E.find? (n.constant d.index) = some ci ∧ ci.toConstantVal.levelParams.length = d.universes ∧
      ci.toConstantVal.levelParams.Nodup ∧ ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id d.type)
    (bodyHit : ∀ v, d.value.published? = some v → ∃ cv hint,
      E.find? (n.constant d.index) = some (.defnInfo cv (term (declarationNames n cv.levelParams) id v) hint)) :
    let next := publishPoint Γ d
    CoreSoundness.Agreements next.1 next.2 n E := by
  obtain ⟨owners,pins⟩ := owned earlier
  obtain ⟨hn,hc,hb⟩ := pins _ fresh
  apply publishAgreements ag owners fresh hn hc hb
  refine ⟨typeHit, bodyHit, ?_, ?_, fun _ h => nomatch h⟩
  · let k := ((binaryNames.idxOf? d.name).map (· + 1)).getD 0
    change 0 < k → k ≤ 14 → n.constant d.index = primitiveName k
    dsimp only [k]
    cases h : binaryNames.idxOf? d.name with
    | none => exact fun no => (Nat.not_lt_zero _ no).elim
    | some j =>
      obtain ⟨bound,hit,_⟩ := List.idxOf?_eq_some_iff.mp h
      have inside := List.getElem_mem (l := binaryNames) bound
      rw [hit] at inside
      intro _ _
      exact (name (List.mem_append_left _ inside)).trans (by simpa [binaryNames] using hit.symm)
  · intro tag hit
    by_cases h : d.name = ConLeche.stringOfListName
    · simp [h] at hit; subst tag; exact (name (h ▸ (by decide))).trans h
    · by_cases k : d.name = ConLeche.charOfNatName
      · simp only [ite_eq_right h,ite_eq_left k,Option.some.injEq] at hit; subst tag; exact (name (k ▸ (by decide))).trans k
      · simp [h,k] at hit

/-- A canonical transparent definition already present as an auxiliary is
reused in exactly the same model. Its body law supplies its interpretation. -/
theorem reuseDefinition {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth}
    (earlier : Admits xs Γ) (step : PointStep auth Γ d after) {n : Names} {E : ConLeche.Env}
    (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    {v : Expr} (body : d.value = .definition v)
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    {cv : ConLeche.ConstantVal} {hint : ConLeche.ReducibilityHint}
    (hit : E.find? (n.constant d.index) = some (.defnInfo cv (term (declarationNames n cv.levelParams) id v) hint))
    (ty : cv.type = term (declarationNames n cv.levelParams) id d.type)
    (len : cv.levelParams.length = d.universes) (distinct : cv.levelParams.Nodup) :
    CoreSoundness.Agreements after.1 after.2 n E ∧
    ∀ vs, m.M (n.constant d.index) vs = evaluate V m.M n cv.levelParams vs v := by
  cases step with
  | admit fresh _ _ _ _ _ _ =>
    refine ⟨pointAgreements earlier fresh ag name ⟨_,hit,len,distinct,ty⟩ ?_,
      fun vs => (m.defn _ _ _ _ hit vs).1⟩
    intro w h
    have eq : v = w := Option.some.inj (by simpa only [body,PointValue.published?] using h)
    exact ⟨cv,hint,eq ▸ hit⟩

/-- Install a fresh point in any reachable prefix, including prefixes that
already publish inductives or quotient operations. Each existing agreement
continues to hold at the enlarged environment. -/
theorem extendAdmittedPoint {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth}
    (earlier : Admits xs Γ) (step : PointStep auth Γ d after) {n : Names} {E : ConLeche.Env}
    (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (fresh : E.find? (n.constant d.index) = none) (install : PointInstallName (n.constant d.index))
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    (off : OffBase E m.M) (cover : LfpCover m []) (a : Nat → List Nat → V)
    (real : d.value = .axiomDecl → AxiomMembership m.M n d (a d.index))
    (ps : List ConLeche.Name) (distinct : ps.Nodup) (len : ps.length = d.universes) :
    let tr := term (declarationNames n ps) id
    let cv : ConLeche.ConstantVal := ⟨n.constant d.index,ps,tr d.type⟩
    let b := d.value.body?.getD (.sort .zero)
    let E' := E.consC (pointInfo d.value cv (tr b))
    ∃ m' : EnvModel V E', AgreeOn E m.M m'.M ∧ OffBase E' m'.M ∧ LfpCover m' [] ∧
      m'.lfpBlocks = m.lfpBlocks ∧ CoreSoundness.Agreements after.1 after.2 n E' ∧
      ∀ vs, m'.M (n.constant d.index) vs =
        if d.value.body?.isSome then valueLeaf m'.M ps (tr b) vs else a d.index vs := by
  let tr := term (declarationNames n ps) id
  let cv : ConLeche.ConstantVal := ⟨n.constant d.index,ps,tr d.type⟩
  let b := d.value.body?.getD (.sort .zero)
  let c := pointInfo d.value cv (tr b)
  have hc : c.toConstantVal = cv := by cases h : d.value <;> simp [c,pointInfo,h,ConLeche.ConstantInfo.toConstantVal]
  have cn : c.name = n.constant d.index := congrArg ConLeche.ConstantVal.name hc
  obtain ⟨m',agree,off',cover',blocks,val⟩ := installPoint step n ps len install m (bindParameters ag ps)
    fresh off cover (a d.index) (fun ax vs hv => real ax ps vs distinct len (hv.trans len))
  refine ⟨m',agree,off',cover',blocks,?_,val⟩
  have found : (E.consC c).find? (n.constant d.index) = some c := cn ▸ E.find?_cons_self c
  have old := transportCons ag (owned earlier).1 (cn ▸ fresh)
  cases step with
  | admit untyped _ _ _ _ _ _ =>
    refine pointAgreements earlier untyped old name ⟨c,found,?_,?_,?_⟩ ?_
    · rw [hc]; exact len
    · rw [hc]; exact distinct
    · rw [hc]
    · intro v hv
      cases h : d.value <;> simp [h,PointValue.published?] at hv
      subst v
      exact ⟨cv,.abbrev,by simpa [c,h,pointInfo,b,PointValue.body?,cv,tr] using found⟩

end VLean.TermAdmission
