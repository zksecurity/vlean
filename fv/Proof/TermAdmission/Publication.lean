import Spec.TermAdmission.PointDeclarations
import Proof.TermAdmission.AgreementTransport
import ConLeche.Model.BasisCons

set_option autoImplicit false

namespace VLean.Core.Admission
/-- The core interfaces accept every provider argument for a published term. -/
def publish (Γ : Context) (i n : Nat) (type : Expr) (value : Option Expr) (kind : SlotKind)
    (primitive : Nat) (eager elim : Bool) (stringPin : Option StringPin) (quotPin : Option QuotPin) : Context :=
  let update {α : Type} (x : α) (old : Nat → α) := fun c => if c = i then x else old c
  ({ Γ.1 with
    kind := update kind Γ.1.kind
    natOpClass := update primitive Γ.1.natOpClass
    eagerReduce := update eager Γ.1.eagerReduce
    eliminator := update elim Γ.1.eliminator
    stringAddress := update stringPin Γ.1.stringAddress
    quotAddress := update quotPin Γ.1.quotAddress
    slotType := update type Γ.1.slotType
    constType := fun c ar t p => Γ.1.constType c ar t p ∨ (c = i ∧ ar = n ∧ t = type)
    constValue := fun c v p => Γ.1.constValue c v p ∨ (c = i ∧ value = some v) },
   { Γ.2 with universeCount := update n Γ.2.universeCount })

theorem publishPoint_eq (Γ : Context) (p : Point) :
    publishPoint Γ p =
      publish Γ p.index p.universes p.type p.value.published? p.value.kind
        0 (p.name == ConLeche.eagerReduceName) false none none := rfl

end VLean.Core.Admission

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

abbrev HasType (Γ : Context) (c : Nat) := ∃ u t q, Γ.1.constType c u t q

/-- On an admitted prefix the declarations which own family facts also publish
their types. In particular a fresh point or quotient index owns no old fact. -/
abbrev OwnersTyped (Γ : Context) := PublicationScope Γ.1 Γ.2 (HasType Γ)

theorem publishOwners {Γ : Context} (old : OwnersTyped Γ)
    (i ar : Nat) (t : Expr) (value : Option Expr) (k : SlotKind)
    (op : Nat) (eager elim : Bool) (sp : Option StringPin) (qp : Option QuotPin) :
    OwnersTyped (publish Γ i ar t value k op eager elim sp qp) := by
  let next := publish Γ i ar t value k op eager elim sp qp
  have lift {c} (h : HasType Γ c) : HasType next c := by
    obtain ⟨u,b,q,r⟩ := h; exact ⟨u,b,q,.inl r⟩
  have newType : HasType next i := ⟨ar,t,0,.inr ⟨rfl,rfl,rfl⟩⟩
  refine ⟨fun _ a b q ht => ⟨a,b,q,ht⟩,?_,fun _ _ _ _ h => lift (old.recData _ _ _ _ h),
    fun _ _ _ h => (old.ctorOf _ _ _ h).imp lift lift,
    fun _ _ _ _ _ h => lift (old.indData _ _ _ _ _ h),
    fun _ _ _ _ h => lift (old.ctorData _ _ _ _ h), fun _ _ _ h => lift (old.recK _ _ _ h),
    fun _ _ _ _ _ h => (old.recItem _ _ _ _ _ h).imp lift lift⟩
  rintro c b q (prev | ⟨rfl,_⟩)
  · exact lift (old.constValue _ _ _ prev)
  · exact newType

theorem transportCons {Γ : Context} {n : Names} {E : ConLeche.Env} {ci : ConLeche.ConstantInfo}
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (fresh : E.find? ci.name = none) : CoreSoundness.Agreements Γ.1 Γ.2 n (E.consC ci) := by
  have stored {c} (ht : HasType Γ c) : (E.find? (n.constant c)).isSome = true := by
    obtain ⟨u,t,q,h⟩ := ht
    obtain ⟨_,hit,_⟩ := old.environment.typeLookup _ _ _ _ h
    exact Option.isSome_iff_exists.mpr ⟨_,hit⟩
  have scope : PublicationScope Γ.1 Γ.2 fun c => (E.find? (n.constant c)).isSome = true :=
    ⟨fun _ _ _ _ h => stored (owners.constType _ _ _ _ h),fun _ _ _ h => stored (owners.constValue _ _ _ h),
     fun _ _ _ _ h => stored (owners.recData _ _ _ _ h),fun _ _ _ h => (owners.ctorOf _ _ _ h).imp stored stored,
     fun _ _ _ _ _ h => stored (owners.indData _ _ _ _ _ h),fun _ _ _ _ h => stored (owners.ctorData _ _ _ _ h),
     fun _ _ _ h => stored (owners.recK _ _ _ h),fun _ _ _ _ _ h => (owners.recItem _ _ _ _ _ h).imp stored stored⟩
  have same (c) (hit : (E.find? (n.constant c)).isSome = true) :
      (E.consC ci).find? (n.constant c) = E.find? (n.constant c) := by
    apply ConLeche.Model.find?_consC_ne
    intro eq; rw [← eq,fresh] at hit; contradiction
  exact preserveAgreements old scope same (fun c hit => by
    simp only [ConLeche.Env.findTable?,same c hit])

/-- Facts about the entry being published, in the environment where earlier
records have already been transported. -/
structure EntryLookups (n : Names) (E : ConLeche.Env) (i ar : Nat) (t : Expr)
    (value : Option Expr) (primitive : Nat) (sp : Option StringPin) (qp : Option QuotPin) : Prop where
  typeHit : ∃ ci, E.find? (n.constant i) = some ci ∧ ci.toConstantVal.levelParams.length = ar ∧
    ci.toConstantVal.levelParams.Nodup ∧ ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id t
  bodyHit : ∀ v, value = some v → ∃ cv h, E.find? (n.constant i) = some (.defnInfo cv (term (declarationNames n cv.levelParams) id v) h)
  primitiveName : 0 < primitive → primitive ≤ 14 → n.constant i = Core.primitiveName primitive
  stringName : ∀ pin, sp = some pin → n.constant i = Core.stringName pin
  quotientName : ∀ pin, qp = some pin → n.constant i =
    match pin with | .mk => ConLeche.quotMkName | .lift => ConLeche.quotLiftName | .ind => ConLeche.quotIndName

theorem publishAgreements {Γ : Context} {n : Names} {E : ConLeche.Env}
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    {i ar primitive : Nat} {t : Expr} {value : Option Expr} {kind : SlotKind} {eager elim : Bool}
    {sp : Option StringPin} {qp : Option QuotPin}
    (fresh : Fresh Γ i)
    (nat : Γ.1.natAddress i = false) (nc : Γ.1.natCtorAddress i = none) (bc : Γ.1.boolCtorAddress i = none)
    (entry : EntryLookups n E i ar t value primitive sp qp) :
    let next := publish Γ i ar t value kind primitive eager elim sp qp
    CoreSoundness.Agreements next.1 next.2 n E := by
  let next := publish Γ i ar t value kind primitive eager elim sp qp
  have away {c : Nat} (h : HasType Γ c) : c ≠ i := by
    rintro rfl; obtain ⟨a,b,q,ht⟩ := h; exact fresh _ _ _ ht
  have prior {c a b q} (h : c ≠ i) (ht : next.1.constType c a b q) : Γ.1.constType c a b q := by
    rcases ht with prev | ⟨hit,_⟩
    · exact prev
    · exact (h hit).elim
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_⟩,old.projectionBodies,⟨old.structureEta.etaFlag⟩,
    ⟨?_,?_,old.recursor.familyLookup,old.recursor.itemLookup⟩,⟨old.recursorDomain.domain⟩,
    old.recursorK,⟨?_,?_⟩,⟨?_⟩⟩
  · intro c q b k cls pos bound ht
    by_cases h : c = i
    · subst c; simp [publish] at cls; subst k; exact entry.primitiveName pos bound
    · exact old.environment.primitiveLookup _ _ _ _ (by simpa [publish,h] using cls) pos bound (prior h ht)
  · intro c q b flag pin ht
    by_cases h : c = i
    · subst c; change Γ.1.boolCtorAddress i = some flag at pin; simp [bc] at pin
    · exact old.environment.boolCtorLookup _ _ _ _ pin (prior h ht)
  · intro c q b flag pin ht
    by_cases h : c = i
    · subst c; change Γ.1.natCtorAddress i = some flag at pin; simp [nc] at pin
    · exact old.environment.natCtorLookup _ _ _ _ pin (prior h ht)
  · intro c q b pin ht
    by_cases h : c = i
    · subst c; exact entry.stringName .stringType (by simpa [publish] using pin)
    · exact old.environment.stringLookup _ _ _ (by simpa [publish,h] using pin) (prior h ht)
  · rintro c u q tag ⟨pin,ht⟩
    by_cases h : c = i
    · subst c; exact entry.stringName tag (by simpa [publish] using pin)
    · exact old.environment.stringHead _ _ _ _ ⟨by simpa [publish,h] using pin,
        by simpa [next,publish,h] using prior h ht⟩
  · intro c q b pin ht
    by_cases h : c = i
    · subst c; change Γ.1.natAddress i = true at pin; simp [nat] at pin
    · exact old.environment.natLookup _ _ _ pin (prior h ht)
  · rintro c a q b (prev | ⟨rfl,rfl,rfl⟩)
    · exact old.environment.typeLookup _ _ _ _ prev
    · exact entry.typeHit
  · rintro c a q b v ht (prev | ⟨rfl,hv⟩) eligible
    · have h := away (owners.constValue _ _ _ prev)
      exact old.environment.definitionLookup _ _ _ _ _ (prior h ht) prev (by simpa [publish,h] using eligible)
    · exact entry.bodyHit _ hv
  · intro c k p f q rf ind link ctor
    have h := away (owners.indData _ _ _ _ _ ind)
    simpa [publish,h] using old.projection.tableLookup c k p f q rf ind link ctor
  · intro r p ix q role data
    have h := away (owners.recData _ _ _ _ data)
    exact old.recursor.recLookup _ _ _ _ (by simpa [publish,h] using role) data
  · intro k c j p f q role link data
    have h := away (owners.ctorData _ _ _ _ data)
    exact old.recursor.ctorLookup _ _ _ _ _ _ (by simpa [publish,h] using role) link data
  · rintro c q ⟨role,pin,ht⟩
    by_cases h : c = i
    · subst c; exact entry.quotientName .lift (by simpa [publish] using pin)
    · exact old.quotientLift.liftLookup c q ⟨by simpa [publish,h] using role,by simpa [publish,h] using pin,
        by simpa [next,publish,h] using prior h ht⟩
  · rintro c q ⟨role,pin,ht⟩
    by_cases h : c = i
    · subst c; exact entry.quotientName .mk (by simpa [publish] using pin)
    · exact old.quotientLift.mkLookup c q ⟨by simpa [publish,h] using role,by simpa [publish,h] using pin,
        by simpa [next,publish,h] using prior h ht⟩
  · intro c q role pin ht
    by_cases h : c = i
    · subst c; exact entry.quotientName .ind (by simpa [publish] using pin)
    · exact old.quotientInd.indLookup _ _ (by simpa [publish,h] using role) (by simpa [publish,h] using pin)
        (by simpa [next,publish,h] using prior h ht)

end VLean.TermAdmission
