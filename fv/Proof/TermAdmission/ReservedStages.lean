import Proof.Families.StageAgreements

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

private abbrev atIndex (entries : List Entry) (c : Nat) :=
  entries.find? fun e => e.constant.index == c

private theorem findAt (entries : List Entry) (c : Nat) :
    (entries.find? fun e => e.constant.index == c) = atIndex entries c := rfl

/-- Staging a pinned family introduces no binary primitive columns.
Each literal-support column identifies its basis name. -/
structure StagePin (name : ConLeche.Name) (r : ReservedRole) : Prop where
  stringPin : ∀ pin, r.stringAddress = some pin → name = stringName pin
  noBinary : r.natOpClass = 0 ∨ r.natOpClass = 15
  natFormer : r.natAddress = true → name = ConLeche.natName
  natCtor : ∀ v, r.natCtorAddress = some v →
    name = if v then ConLeche.natSuccName else ConLeche.natZeroName
  boolCtor : ∀ v, r.boolCtorAddress = some v →
    name = if v then ConLeche.boolTrueName else ConLeche.boolFalseName

def StageRole (n : Names) (e : Entry) (role : Option ReservedRole) : Prop :=
  ∀ r, role = some r → StagePin (n.constant e.constant.index) r

-- During formation only the listed types have been added. Earlier
-- constructor, recursor and eta data still belong to earlier typed names.
theorem stagedAgreementsWithPins {Γ : Context} {b : Block} {roles : Roles} {es : List Entry}
    {n : Names} {env : ConLeche.Env} (prior : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    (owners : OwnersTyped Γ) (inside : ∀ e ∈ es, e ∈ b.entries)
    (fresh : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (allowed : ∀ e ∈ b.entries, StageRole n e (roles b e.position))
    (stored : ∀ e ∈ es, ∃ ci, env.find? (n.constant e.constant.index) = some ci ∧
      ci.toConstantVal.levelParams.length = e.universes ∧ ci.toConstantVal.levelParams.Nodup ∧
      ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id e.constant.type) :
    let G := withTypes Γ b roles es
    CoreSoundness.Agreements G.1 G.2 n env := by
  intro G
  have absent {c} (old : HasType Γ c) : atIndex b.entries c = none := by
    obtain ⟨a,t,q,h⟩ := old
    refine List.find?_eq_none.mpr (fun e he eq => ?_)
    exact fresh e he _ _ _ ((beq_iff_eq.mp eq).symm ▸ h)
  have oldType {c a t q} (miss : atIndex b.entries c = none) (h : G.1.constType c a t q) : Γ.1.constType c a t q := by
    rcases h with old | ⟨e,he,rfl,rfl,rfl⟩
    · exact old
    · exact False.elim ((List.find?_eq_none.mp miss e (inside e he)) (by simp))
  have role {c e r} (hit : atIndex b.entries c = some e) (hr : roles b e.position = some r) :
      StagePin (n.constant c) r := by
    have idx : e.constant.index = c := beq_iff_eq.mp (List.find?_some (p := fun v : Entry => v.constant.index == c) (a := e) hit)
    exact idx ▸ allowed e (List.mem_of_find?_eq_some hit) r hr
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_⟩,prior.projectionBodies,⟨prior.structureEta.etaFlag⟩,
    ⟨?_,?_,prior.recursor.familyLookup,prior.recursor.itemLookup⟩,⟨prior.recursorDomain.domain⟩,
    prior.recursorK,⟨?_,?_⟩,⟨?_⟩⟩
  · intro c q t k cls pos hi ht
    cases hit : atIndex b.entries c with
    | none => exact prior.environment.primitiveLookup _ _ _ _ (by simpa [G,withTypes,withColumns,findAt,hit] using cls) pos hi (oldType hit ht)
    | some e =>
      cases hr : roles b e.position with
      | none => simp [G,withTypes,withColumns,findAt,hit,hr] at cls; omega
      | some r =>
        simp [G,withTypes,withColumns,findAt,hit,hr] at cls
        rcases (role hit hr).noBinary with h | h <;> omega
  · intro c q t v pin ht
    cases hit : atIndex b.entries c with
    | none => exact prior.environment.boolCtorLookup _ _ _ _ (by simpa [G,withTypes,withColumns,findAt,hit] using pin) (oldType hit ht)
    | some e =>
      cases hr : roles b e.position with
      | none => simp [G,withTypes,withColumns,findAt,hit,hr] at pin
      | some r => exact (role hit hr).boolCtor _ (by simpa [G,withTypes,withColumns,findAt,hit,hr] using pin)
  · intro c q t v pin ht
    cases hit : atIndex b.entries c with
    | none => exact prior.environment.natCtorLookup _ _ _ _ (by simpa [G,withTypes,withColumns,findAt,hit] using pin) (oldType hit ht)
    | some e =>
      cases hr : roles b e.position with
      | none => simp [G,withTypes,withColumns,findAt,hit,hr] at pin
      | some r => exact (role hit hr).natCtor _ (by simpa [G,withTypes,withColumns,findAt,hit,hr] using pin)
  · intro c q t pin ht
    cases hit : atIndex b.entries c with
    | none => exact prior.environment.stringLookup _ _ _ (by simpa [G,withTypes,withColumns,findAt,hit] using pin) (oldType hit ht)
    | some e =>
      cases hr : roles b e.position with
      | none => simp [G,withTypes,withColumns,findAt,hit,hr] at pin
      | some r =>
        exact (role hit hr).stringPin .stringType
          (by simpa [G,withTypes,withColumns,findAt,hit,hr] using pin)
  · rintro c u q tag ⟨pin,ht⟩
    cases hit : atIndex b.entries c with
    | none => exact prior.environment.stringHead _ _ _ _ ⟨by simpa [G,withTypes,withColumns,findAt,hit] using pin,
                by simpa [G,withTypes,withColumns,findAt,hit] using oldType hit ht⟩
    | some e =>
      cases hr : roles b e.position with
      | none => simp [G,withTypes,withColumns,findAt,hit,hr] at pin
      | some r =>
        exact (role hit hr).stringPin tag
          (by simpa [G,withTypes,withColumns,findAt,hit,hr] using pin)
  · intro c q t pin ht
    cases hit : atIndex b.entries c with
    | none => exact prior.environment.natLookup _ _ _ (by simpa [G,withTypes,withColumns,findAt,hit] using pin) (oldType hit ht)
    | some e =>
      cases hr : roles b e.position with
      | none => simp [G,withTypes,withColumns,findAt,hit,hr] at pin
      | some r => exact (role hit hr).natFormer (by simpa [G,withTypes,withColumns,findAt,hit,hr] using pin)
  · rintro c a q t (old | ⟨e,he,rfl,rfl,rfl⟩)
    · exact prior.environment.typeLookup _ _ _ _ old
    · exact stored e he
  · intro c a q t v ht hv flag
    have miss := absent (owners.constValue _ _ _ hv)
    exact prior.environment.definitionLookup _ _ _ _ _ (oldType miss ht) hv (by simpa [G,withTypes,withColumns,findAt,miss] using flag)
  · intro c k p f q rf ind link ctor
    have miss := absent (owners.indData _ _ _ _ _ ind)
    simpa [G,withTypes,withColumns,findAt,miss] using prior.projection.tableLookup c k p f q rf ind link ctor
  · intro r p i q role data
    have miss := absent (owners.recData _ _ _ _ data)
    exact prior.recursor.recLookup _ _ _ _ (by simpa [G,withTypes,withColumns,findAt,miss] using role) data
  · intro k c j p f q role link data
    have miss := absent (owners.ctorData _ _ _ _ data)
    exact prior.recursor.ctorLookup _ _ _ _ _ _ (by simpa [G,withTypes,withColumns,findAt,miss] using role) link data
  · rintro c q ⟨role,pin,ht⟩
    cases hit : atIndex b.entries c with
    | none => exact prior.quotientLift.liftLookup _ _ ⟨by simpa [G,withTypes,withColumns,findAt,hit] using role,
                by simpa [G,withTypes,withColumns,findAt,hit] using pin,by simpa [G,withTypes,withColumns,findAt,hit] using oldType hit ht⟩
    | some e => simp [G,withTypes,withColumns,findAt,hit] at pin
  · rintro c q ⟨role,pin,ht⟩
    cases hit : atIndex b.entries c with
    | none => exact prior.quotientLift.mkLookup _ _ ⟨by simpa [G,withTypes,withColumns,findAt,hit] using role,
                by simpa [G,withTypes,withColumns,findAt,hit] using pin,by simpa [G,withTypes,withColumns,findAt,hit] using oldType hit ht⟩
    | some e => simp [G,withTypes,withColumns,findAt,hit] at pin
  · intro c q role pin ht
    cases hit : atIndex b.entries c with
    | none => exact prior.quotientInd.indLookup _ _ (by simpa [G,withTypes,withColumns,findAt,hit] using role)
                (by simpa [G,withTypes,withColumns,findAt,hit] using pin) (by simpa [G,withTypes,withColumns,findAt,hit] using oldType hit ht)
    | some e => simp [G,withTypes,withColumns,findAt,hit] at pin

end VLean.Core.Families
