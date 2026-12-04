import Spec.AdmissionSoundness.QuotientExtension
import Proof.AdmissionSoundness.EqualityPrefix
import Proof.AdmissionSoundness.PreserveAgreements

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness

private theorem prefixLookup {E : ConLeche.Env} (ks : List Part) (n : ConLeche.Name)
    (apart : ∀ k ∈ ks, n ≠ (pin k).name) : (prefixEnv E ks).find? n = E.find? n := by
  induction ks generalizing E with
  | nil => rfl
  | cons k ks ih =>
    change (prefixEnv (E.consC (pin k)) ks).find? n = E.find? n
    rw [ih (fun a h => apart a (List.mem_cons_of_mem k h))]
    exact ConLeche.Model.find?_consC_ne (apart k List.mem_cons_self).symm

private theorem prefixTables (E : ConLeche.Env) (ks : List Part) : (prefixEnv E ks).tables = E.tables := by
  induction ks generalizing E with
  | nil => rfl
  | cons k ks ih => exact ih (E.consC (pin k))

private theorem memberId {slot : Part → Cell} {c : Nat} {k : Part} (h : memberAt slot c = some k) :
    (slot k).val = c :=
  beq_iff_eq.mp (List.find?_some (p := fun part => (slot part).val == c) h)

private theorem atMember {s : Store} {slot : Part → Cell} (kinds : ∀ k, (s.slot (slot k)).kind = kind k)
    (k : Part) : memberAt slot (slot k).val = some k := by
  cases h : memberAt slot (slot k).val with
  | none =>
    have missing := List.find?_eq_none.mp h k (by cases k <;> simp)
    simp at missing
  | some l =>
    have eq : (slot l).val = (slot k).val := memberId h
    have same := (kinds l).symm.trans ((congrArg (fun i => (s.slot i).kind) (Fin.ext eq)).trans (kinds k))
    cases k <;> cases l <;> first | rfl | exact False.elim (of_decide_eq_false rfl same)

section
variable {V : Type _} [ConLeche.SetTheory V] {b : ModelledPrefix V}
  {s : Store} {j : Inputs s} {eq : Cell} {slot : Part → Cell} {order : List Part} {reserved buses}

private theorem away (tr : CheckedPackage s j eq slot b.names b.env order reserved buses)
    (c : Nat) (old : (b.env.find? (b.names.constant c)).isSome) : memberAt slot c = none := by
  apply List.find?_eq_none.mpr
  intro k _ h
  have hc : (slot k).val = c := beq_iff_eq.mp h
  rw [← hc,tr.maps,tr.fresh] at old
  contradiction

private theorem keptLookup (tr : CheckedPackage s j eq slot b.names b.env order reserved buses)
    (c : Nat) (old : (b.env.find? (b.names.constant c)).isSome) :
    (prefixEnv b.env order).find? (b.names.constant c) = b.env.find? (b.names.constant c) :=
  prefixLookup order _ fun k _ h => by rw [h,tr.fresh] at old; contradiction

private def MemberLookups (s : Store) (slot : Part → Cell) (n : Names) (E : ConLeche.Env) : Prop :=
  ∀ k, E.find? (n.constant (slot k).val) = some (pin k) ∧
    (s.slot (slot k)).u.val = (pin k).toConstantVal.levelParams.length ∧
    decoded s n (slot k) k = (pin k).toConstantVal.type

private theorem enlargedScope (tr : CheckedPackage s j eq slot b.names b.env order reserved buses)
    (pins : MemberLookups s slot b.names (prefixEnv b.env order)) :
    PublicationScope (extendSource b.source s slot) (extendTables b.declarations s slot)
      fun c => ((prefixEnv b.env order).find? (b.names.constant c)).isSome = true := by
  have lift (c) (old : (b.env.find? (b.names.constant c)).isSome) := (keptLookup tr c old).symm ▸ old
  refine ⟨?_,fun c v r h => lift c (b.scope.constValue c v r h),
    fun c p i r h => lift c (b.scope.recData c p i r h),?_,
    fun c p i n f h => lift c (b.scope.indData c p i n f h),
    fun c p n r h => lift c (b.scope.ctorData c p n r h),
    fun c n r h => lift c (b.scope.recK c n r h),?_⟩
  · rintro c u t r (h | ⟨k,rfl,_,_,_⟩)
    · exact lift c (b.scope.constType c u t r h)
    · rw [(pins k).1]; rfl
  · intro k c j h
    exact (b.scope.ctorOf k c j h).imp (lift k) (lift c)
  · intro r j n k rhs h
    exact (b.scope.recItem r j n k rhs h).imp (lift r) (lift k)

private theorem extendedAgreements (tr : CheckedPackage s j eq slot b.names b.env order reserved buses)
    (pins : MemberLookups s slot b.names (prefixEnv b.env order)) :
    Recursive.Agreements (extendSource b.source s slot) (extendTables b.declarations s slot) b.names
      (prefixEnv b.env order) := by
  have old := preserveAgreements b.agreements b.scope (keptLookup tr) (fun c found => by
    simp only [ConLeche.Env.findTable?,keptLookup tr c found,prefixTables])
  have atNew := atMember tr.kinds
  have typedOld (c u t r) (outside : memberAt slot c = none)
      (h : (extendSource b.source s slot).constType c u t r) : b.source.constType c u t r := by
    rcases h with old | ⟨k,rfl,_,_,_⟩
    · exact old
    · rw [atNew] at outside; contradiction
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_⟩,old.projectionBodies,⟨old.structureEta.etaFlag⟩,
    ⟨?_,?_,old.recursor.familyLookup,old.recursor.itemLookup⟩,
    ⟨old.recursorDomain.domain⟩,old.recursorK,⟨?_,?_⟩,⟨?_⟩⟩
  · intro c r t k cls gt le read
    cases h : memberAt slot c with
    | none => exact old.environment.primitiveLookup c r t k (by simpa [extendSource,h] using cls) gt le (typedOld _ _ _ _ h read)
    | some q => simp [extendSource,h] at cls; omega
  · intro c r t flag addr read
    cases h : memberAt slot c <;> simp [extendSource,h] at addr
    exact old.environment.boolCtorLookup c r t flag addr (typedOld _ _ _ _ h read)
  · intro c r t flag addr read
    cases h : memberAt slot c <;> simp [extendSource,h] at addr
    exact old.environment.natCtorLookup c r t flag addr (typedOld _ _ _ _ h read)
  · intro c r t addr read
    cases h : memberAt slot c <;> simp [extendSource,h] at addr
    exact old.environment.stringLookup c r t addr (typedOld _ _ _ _ h read)
  · rintro c u r tag ⟨addr,read⟩
    cases h : memberAt slot c <;> simp [extendSource,h] at addr
    exact old.environment.stringHead c u r tag ⟨addr,typedOld _ _ _ _ h (by simpa [extendSource,h] using read)⟩
  · intro c r t addr read
    cases h : memberAt slot c <;> simp [extendSource,h] at addr
    exact old.environment.natLookup c r t addr (typedOld _ _ _ _ h read)
  · rintro c u r t (prev | ⟨k,rfl,rfl,rfl,rfl⟩)
    · exact old.environment.typeLookup _ _ _ _ prev
    · exact ⟨pin k,(pins k).1,(pins k).2.1.symm,by cases k <;> decide,(pins k).2.2.symm⟩
  · intro c u r t v read body eligible
    have h := away tr c (b.scope.constValue _ _ _ body)
    exact old.environment.definitionLookup c u r t v (typedOld _ _ _ _ h read) body (by simpa [extendSource,h] using eligible)
  · intro c k p f q flag data link ctor
    have h := away tr c (b.scope.indData _ _ _ _ _ data)
    simpa [extendTables,h] using old.projection.tableLookup c k p f q flag data link ctor
  · intro r p i q role data
    have h := away tr r (b.scope.recData _ _ _ _ data)
    exact old.recursor.recLookup r p i q (by simpa [extendSource,h] using role) data
  · intro k c j p f q role link data
    have h := away tr k (b.scope.ctorData _ _ _ _ data)
    exact old.recursor.ctorLookup k c j p f q (by simpa [extendSource,h] using role) link data
  · rintro c r ⟨role,addr,read⟩
    cases h : memberAt slot c with
    | none =>
      apply old.quotientLift.liftLookup c r
      exact ⟨by simpa [extendSource,h] using role,by simpa [extendSource,h] using addr,
        typedOld _ _ _ _ h (by simpa [extendSource,h] using read)⟩
    | some k =>
      have hc : (slot k).val = c := memberId h
      cases k <;> simp [memberPin,extendSource,h] at addr
      exact hc ▸ tr.maps .lift
  · rintro c r ⟨role,addr,read⟩
    cases h : memberAt slot c with
    | none =>
      apply old.quotientLift.mkLookup c r
      exact ⟨by simpa [extendSource,h] using role,by simpa [extendSource,h] using addr,
        typedOld _ _ _ _ h (by simpa [extendSource,h] using read)⟩
    | some k =>
      have hc : (slot k).val = c := memberId h
      cases k <;> simp [memberPin,extendSource,h] at addr
      exact hc ▸ tr.maps .ctor
  · intro c r role addr read
    cases h : memberAt slot c with
    | none =>
      exact old.quotientInd.indLookup c r (by simpa [extendSource,h] using role)
        (by simpa [extendSource,h] using addr) (typedOld _ _ _ _ h (by simpa [extendSource,h] using read))
    | some k =>
      have hc : (slot k).val = c := memberId h
      cases k <;> simp [memberPin,extendSource,h] at addr
      exact hc ▸ tr.maps .ind

end

theorem installPrefix (V : Type _) [ConLeche.SetTheory V] (before : ModelledPrefix V)
    (s : Store) (j : Inputs s) (eq : Cell) (slot : Part → Cell) (order : List Part)
    (reserved : ConLeche.Name → Option Value) (buses : StoreBuses)
    (trace : CheckedPackage s j eq slot before.names before.env order reserved buses) :
    ∃ after : ModelledPrefix V, after.env = prefixEnv before.env order ∧
      after.source = extendSource before.source s slot ∧
      after.declarations = extendTables before.declarations s slot ∧ after.names = before.names ∧
      ConLeche.Sem.AgreeOn before.env before.model.M after.model.M ∧
      after.model.lfpBlocks = before.model.lfpBlocks ∧
      (∃ ci, after.env.find? (after.names.constant eq.val) = some ci ∧ ci.toConstantVal.levelParams.Nodup ∧
        ci.toConstantVal.levelParams.length = 1 ∧ ci.toConstantVal.type =
          term (declarationNames after.names ci.toConstantVal.levelParams) id (s.term (s.slot eq).ty)) ∧
      ∀ k, after.env.find? (after.names.constant (slot k).val) = some (pin k) ∧
        (s.slot (slot k)).u.val = (pin k).toConstantVal.levelParams.length ∧
        decoded s after.names (slot k) k = (pin k).toConstantVal.type ∧
        ∀ c u t r, (observed s j).constType c u t r → (s.slot (Fin.ofNat _ c)).kind = kind k →
          c = (slot k).val ∧ u = (s.slot (slot k)).u.val ∧ t = s.term (s.slot (slot k)).ty ∧
          r = (s.slot (slot k)).rank.val := by
  obtain ⟨m,ag,blocks,cover,lookups⟩ := rankedModel before.model before.cover (installerInputs trace)
  let after : ModelledPrefix V := ⟨extendSource before.source s slot,extendTables before.declarations s slot,
    before.names,prefixEnv before.env order,m,cover,extendedAgreements trace lookups,enlargedScope trace lookups⟩
  refine ⟨after,rfl,rfl,rfl,rfl,ag,blocks,?_,?_⟩
  · obtain ⟨ci,hit,props⟩ := eqPrefixType trace before.model
    exact ⟨ci,(keptLookup trace eq.val (Option.isSome_iff_exists.mpr ⟨ci,hit⟩)).trans hit,props⟩
  · intro k
    exact ⟨(lookups k).1,(lookups k).2.1,(lookups k).2.2,sourceProviders trace k⟩

end VLean.AdmissionSoundness.QuotientPackage
