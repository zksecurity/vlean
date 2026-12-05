import Proof.Families.MutualTypeReferences
import Proof.Families.MutualEntries
import Proof.Families.StageReplays

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model

/-- Replay every mutual recursor's type before any recursor is installed.
Its references consist of the earlier declarations and all block formers
and constructors; equation calls are handled at the simultaneous stage. -/
theorem MutualFamily.replayType {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    {V : Type _} [ConLeche.SetTheory V] {n E F} (model : EnvModel V F)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (preserve : ∀ k ci, E.find? k = some ci → F.find? k = some ci)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (recVacant : ∀ m ∈ b.members, F.find? (n.constant m.recursor.index) = none)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n F)
    (i : Fin b.members.length) :
    let G := withTypes Γ b roles (b.formers ++ b.constructors)
    ∃ u, Core.Check G.1 G.2 b.members[i].recursor.type (.sort u) := by
  intro G
  let K := fun c => (F.find? (n.constant c)).isSome = true
  let A := fun c => (E.find? (n.constant c)).isSome = true
  have older (c) (hit : A c) : K c := by
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
    exact Option.isSome_iff_exists.mpr ⟨ci,preserve _ _ found⟩
  have prior (c) (typed : HasType Γ c) : A c := by
    obtain ⟨u,t,q,h⟩ := typed
    obtain ⟨ci,found,_⟩ := ag.environment.typeLookup _ _ _ _ h
    exact Option.isSome_iff_exists.mpr ⟨ci,found⟩
  have ty (e : Entry) (mem : e ∈ b.formers ++ b.constructors) :
      K e.constant.index ∧ Kept K e.constant.type := by
    obtain ⟨ci,found,_,_,ht⟩ := ctors.environment.typeLookup _ _ 0 _ (.inr ⟨e,mem,rfl,rfl,rfl⟩)
    exact ⟨Option.isSome_iff_exists.mpr ⟨ci,found⟩,resolvedNames (declarationNames n ci.toConstantVal.levelParams)
      _ id (ht ▸ (model.wf.consts _ (ConLeche.Env.find?_mem found)).2.2.1)⟩
  have formers (m) (mem : m ∈ b.members) : Kept K m.former.type ∧ K m.former.index := by
    obtain ⟨j,hj⟩ := List.getElem?_of_mem mem
    let e : Entry := ⟨m.former,.former j,b.numUniverses⟩
    have he : e ∈ b.formers := List.mem_map.mpr ⟨(m,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,rfl⟩
    exact (ty e (List.mem_append_left _ he)).symm
  have constructors (m) (mem : m ∈ b.members) (c) (atCtor : c ∈ m.ctors) : Kept K c.type ∧ K c.index := by
    obtain ⟨j,hj⟩ := List.getElem?_of_mem mem
    obtain ⟨k,hk⟩ := List.getElem?_of_mem atCtor
    let e : Entry := ⟨c.toConstant,.ctor j k,b.numUniverses⟩
    have he : e ∈ b.constructors := List.mem_flatMap.mpr ⟨(m,j),
      List.mk_mem_zipIdx_iff_getElem?.mpr hj,List.mem_map.mpr
        ⟨(c,k),List.mk_mem_zipIdx_iff_getElem?.mpr hk,rfl⟩⟩
    exact (ty e (List.mem_append_right _ he)).symm
  have visibleExactly (e : Entry) :
      e ∈ b.formers ++ b.constructors ↔ e ∈ b.entries ∧ K e.constant.index := by
    refine ⟨fun mem => ⟨List.mem_append_left _ mem,(ty e mem).1⟩,?_⟩
    rintro ⟨mem,keep⟩
    rcases List.mem_append.mp mem with old | new
    · exact old
    · obtain ⟨⟨m,j⟩,hm,rfl⟩ := List.mem_map.mp new
      have present := recVacant m (List.fst_mem_of_mem_zipIdx hm)
      change (F.find? (n.constant m.recursor.index)).isSome = true at keep
      simp [present] at keep
  have G₀ : Locality.Closed Γ.1 Γ.2 K := by
    rw [← columnsFixed fixed]
    exact stageClosed owners scope prior older (by simp) ordinary (by simp)
  have GF : let H := withTypes Γ b roles b.formers; Locality.Closed H.1 H.2 K :=
    stageClosed owners scope prior older (fun e he _ => (ty e (List.mem_append_left _ he)).2)
      ordinary (fun e he => List.mem_append_left _ (List.mem_append_left _ he))
  let R := withTypes Γ b roles b.entries
  have GR : Locality.Closed R.1 R.2 K :=
    stageClosed owners scope prior older (fun e he keep => (ty e ((visibleExactly e).mpr ⟨he,keep⟩)).2)
      ordinary (fun _ => id)
  have refs := family.typeReferences formers constructors GF i
  obtain ⟨u,ck⟩ := (family.memberAt i).recursor.formed
  have checked := (replayFull true GR (A := K) (fun _ => id) ck refs).2
  have restrict : (source R.1 K,tables R.2 K) = G :=
    restrictStage owners (fun c hit => older _ (prior c hit)) visibleExactly
  exact ⟨u,(congrArg Prod.fst restrict) ▸ (congrArg Prod.snd restrict) ▸ checked⟩

end VLean.Core.Families
