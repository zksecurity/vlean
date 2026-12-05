import Proof.Families.StageContexts
import Proof.Families.GeneratedRecursor
import Proof.Families.PrefixReferences
import Proof.Families.SingleEntries

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model

private theorem typePresent {Γ : Context} {n : Names} {E : ConLeche.Env}
    (ag : EnvironmentAgreement Γ.1 n E) (i : Nat) (type : HasType Γ i) :
    (E.find? (n.constant i)).isSome = true := by
  obtain ⟨u,T,q,hit⟩ := type
  obtain ⟨ci,found,_⟩ := ag.typeLookup _ _ _ _ hit
  exact Option.isSome_iff_exists.mpr ⟨ci,found⟩

theorem replayFormerOpening {ann : Nat → Option Nat} {Γ : Context} {b : Block} {member : Member} {roles : Roles}
    (fixed : withColumns Γ b roles = Γ) (closed : Closed b.numUniverses member.former.type)
    (formation : ∃ u, HasSort Γ member.former.type u)
    {V : Type _} [ConLeche.SetTheory V] {n E} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    {shifted terminal : Expr} {xs ds : List Expr} {u : Level}
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann (withTypes Γ b roles b.formers) false 0 shifted xs ds terminal)
    (sort : Reduces (withTypes Γ b roles b.formers) terminal (.sort u)) :
    Opens ann Γ false 0 shifted xs ds terminal ∧ Reduces Γ terminal (.sort u) ∧
    (∀ a ∈ ds, ∀ l, HasSort (withTypes Γ b roles b.formers) a l → HasSort Γ a l) := by
  let K := fun i => (E.find? (n.constant i)).isSome = true
  let G := withTypes Γ b roles b.formers
  have inside (e) (mem : e ∈ b.formers) : e ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_left _ mem)
  have hidden (e) (mem : e ∈ b.formers) : ¬K e.constant.index := by
    change ¬(E.find? (n.constant e.constant.index)).isSome = true
    simp [fresh e (inside e mem)]
  have formed : Locality.Closed G.1 G.2 K :=
    stageClosed owners scope (typePresent ag.environment) (fun _ => id)
      (fun e mem k => (hidden e mem k).elim) ordinary inside
  have restrict : (source G.1 K,tables G.2 K) = Γ := by
    rw [restrictStage owners (typePresent ag.environment) (visible := [])
      (fun e => by simp only [List.not_mem_nil,false_iff,not_and]; exact hidden e),columnsFixed fixed]
  have refs : Kept K member.former.type := by
    obtain ⟨u,T,check,_⟩ := formation
    exact resolvedNames n _ id (closedCheckResolves m ag.environment check closed.1)
  have keptShifted := plainKept shift refs
  obtain ⟨opened,kept⟩ := opening.replayFresh formed keptShifted
  rw [restrict] at opened
  have replayReduces {a b : Expr} (keep : Kept K a) (red : Reduces G a b) : Reduces Γ a b := by
    rcases red with h | h
    · exact .inl h
    · have red := (replayFull true formed (A := K) (fun _ => id) h keep).2
      change Core.Red (source G.1 K) (tables G.2 K) a b at red
      exact .inr ((congrArg Prod.fst restrict) ▸ (congrArg Prod.snd restrict) ▸ red)
  refine ⟨opened,replayReduces kept sort,?_⟩
  intro a mem l hs
  obtain ⟨T,ht,hr⟩ := hs
  have dom := (opening.references formed keptShifted (by simp)).2.1 a mem
  obtain ⟨keep,ck⟩ := replayFull true formed (A := K) (fun _ => id) ht dom
  change Core.Check (source G.1 K) (tables G.2 K) a T at ck
  exact ⟨T,(congrArg Prod.fst restrict) ▸ (congrArg Prod.snd restrict) ▸ ck,replayReduces keep hr⟩

theorem PlainMember.replayFormer {ann Γ b member roles} (family : PlainMember roles ann Γ b member)
    (fixed : withColumns Γ b roles = Γ) (closed : Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none) : FormerReplay ann Γ b member roles := by
  intro shifted terminal params domains u shift _stage opening result
  obtain ⟨op,sort,_⟩ := replayFormerOpening fixed closed family.formed m ag owners scope fresh ordinary
    shift opening result
  exact ⟨op,sort⟩

theorem replayRecursorTyping {Γ : Context} {b : Block} {member : Member} {roles : Roles}
    (one : b.members = [member])
    (fixed : withColumns Γ b roles = Γ)
    {V : Type _} [ConLeche.SetTheory V] {n E F} (m : EnvModel V F)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (preserve : ∀ k ci, E.find? k = some ci → F.find? k = some ci)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (recVacant : F.find? (n.constant member.recursor.index) = none)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n F)
    (references : ∀ {K : Nat → Prop}, Kept K member.former.type → K member.former.index →
      (∀ c ∈ member.ctors, Kept K c.type ∧ K c.index) → Locality.Closed Γ.1 Γ.2 K →
      (let G := withTypes Γ b roles b.formers; Locality.Closed G.1 G.2 K) → Kept K member.recursor.type)
    (typed : ∃ u, let G := withTypes Γ b roles b.entries; Core.Check G.1 G.2 member.recursor.type (.sort u)) :
    let G := withTypes Γ b roles (b.formers ++ b.constructors)
    ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u) := by
  intro G
  let K := fun i => (F.find? (n.constant i)).isSome = true
  let baseKeeps := fun i => (E.find? (n.constant i)).isSome = true
  have older (c) (hit : baseKeeps c) : K c := by
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
    exact Option.isSome_iff_exists.mpr ⟨ci,preserve _ _ found⟩
  have prior := typePresent ag.environment
  have ty (e : Entry) (mem : e ∈ b.formers ++ b.constructors) :
      K e.constant.index ∧ Kept K e.constant.type := by
    obtain ⟨ci,found,_,_,ht⟩ := ctors.environment.typeLookup _ _ 0 _
      (.inr ⟨e,mem,rfl,rfl,rfl⟩)
    exact ⟨Option.isSome_iff_exists.mpr ⟨ci,found⟩,resolvedNames (declarationNames n ci.toConstantVal.levelParams)
      _ id (ht ▸ (m.wf.consts _ (ConLeche.Env.find?_mem found)).2.2.1)⟩
  have fe : (⟨member.former,.former 0,b.numUniverses⟩ : Entry) ∈ b.formers := by
    simp [Block.formers,one]
  have ctorRefs (c) (mem : c ∈ member.ctors) : Kept K c.type ∧ K c.index := by
    obtain ⟨j,hj⟩ := List.getElem?_of_mem mem
    let e : Entry := ⟨c.toConstant,.ctor 0 j,b.numUniverses⟩
    exact (ty e (List.mem_append_right _ (ctorEntryAt one hj))).symm
  have visibleExactly (e : Entry) :
      e ∈ b.formers ++ b.constructors ↔ e ∈ b.entries ∧ K e.constant.index := by
    refine ⟨fun mem => ⟨List.mem_append_left _ mem,(ty e mem).1⟩,?_⟩
    rintro ⟨mem,keep⟩
    rcases List.mem_append.mp mem with old | new
    · exact old
    · have eq : e = ⟨member.recursor,.recursor 0,b.numUniverses+b.large.toNat⟩ := by
        simpa [Block.recursors,one] using new
      subst e
      change (F.find? (n.constant member.recursor.index)).isSome = true at keep
      simp [recVacant] at keep
  have G₀ : Locality.Closed Γ.1 Γ.2 K := by
    rw [← columnsFixed fixed]
    exact stageClosed owners scope prior older (by simp) ordinary (by simp)
  have GF : let G := withTypes Γ b roles b.formers; Locality.Closed G.1 G.2 K :=
    stageClosed owners scope prior older (fun e he _ => (ty e (List.mem_append_left _ he)).2)
      ordinary (fun e he => List.mem_append_left _ (List.mem_append_left _ he))
  let R := withTypes Γ b roles b.entries
  have GR : Locality.Closed R.1 R.2 K :=
    stageClosed owners scope prior older (fun e he keep => (ty e ((visibleExactly e).mpr ⟨he,keep⟩)).2)
      ordinary (fun _ => id)
  have refs := references (ty _ (List.mem_append_left _ fe)).2
    (ty _ (List.mem_append_left _ fe)).1 ctorRefs G₀ GF
  obtain ⟨u,ck⟩ := typed
  have checked := (replayFull true GR (A := K) (fun _ => id) ck refs).2
  have restrict : (source R.1 K,tables R.2 K) = G :=
    restrictStage owners (fun c hit => older _ (prior c hit)) visibleExactly
  exact ⟨u,(congrArg Prod.fst restrict) ▸ (congrArg Prod.snd restrict) ▸ checked⟩

theorem RecursorOpening.Checked.replayType {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (one : b.members = [member])
    (fixed : withColumns Γ b roles = Γ)
    {V : Type _} [ConLeche.SetTheory V] {n E F} (m : EnvModel V F)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (preserve : ∀ k ci, E.find? k = some ci → F.find? k = some ci)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (recVacant : F.find? (n.constant member.recursor.index) = none)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n F) :
    let G := withTypes Γ b roles (b.formers ++ b.constructors)
    ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u) :=
  replayRecursorTyping one fixed m ag owners scope preserve ordinary recVacant ctors
    (fun {_} => h.typeReferences) h.typed

end VLean.Core.Families
