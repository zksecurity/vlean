import Proof.Families.NestedCheckedInstall
import Proof.TermAdmission.PublicHistoryFold

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche (BlockShape ConstantInfo Env)
open ConLeche.Model ConLeche.Sem
open VLean.FamilySoundness.NestedPublicBridge (records)
open VLean.FamilySoundness.NestedCheckedInstall (ParsedNested nestedCompletion)

theorem nestedRecordNames (p : PublicBlock) (n : Names) :
    (records p n).map (·.name) = p.constants.map (fun d => n.constant d.index) := by
  have mapFst {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
      (xs.zipIdx i).map (fun x => f x.1) = xs.map f := by
    change (xs.zipIdx i).map (f ∘ Prod.fst) = xs.map f
    rw [← List.map_map,List.zipIdx_map_fst]
  have flatMapFst {α β : Type} (f : α → List β) (xs : List α) (i : Nat) :
      (xs.zipIdx i).flatMap (fun x => f x.1) = xs.flatMap f := by
    induction xs generalizing i with
    | nil => rfl
    | cons _ _ ih => simp only [List.zipIdx_cons,List.flatMap_cons,ih]
  simp only [records,PublicBlock.constants,Block.entries,Block.formers,Block.constructors,
    Block.recursors,PublicBlock.recursors,List.map_append,List.map_map,Function.comp_def,
    ConLeche.ConstantInfo.name,ConLeche.ConstantInfo.toConstantVal,Constant.translate]
  simp only [List.map_flatMap,List.map_map,Function.comp_def,List.append_assoc]
  have f := mapFst (fun m : Member => n.constant m.former.index) p.original.members 0
  have r := mapFst (fun m : Member => n.constant m.recursor.index) p.original.members 0
  have c := flatMapFst (fun m : Member => m.ctors.zipIdx.map (fun x => n.constant x.1.index))
    p.original.members 0
  have c' (m : Member) := mapFst (fun k : Constructor => n.constant k.index) m.ctors 0
  rw [f,r,c]
  simp only [c']

private theorem findDeltaOutside {E : Env} {L : List ConstantInfo} {key : ConLeche.Name}
    (outside : key ∉ L.map (·.name)) (Q : List ConLeche.ProjTable) :
    (E.pushDelta L Q).find? key = E.find? key := by
  change (L.reverse ++ E.consts).find? (fun c => c.name == key) = _
  rw [List.find?_append]
  have none : L.reverse.find? (fun c => c.name == key) = none := by
    rw [List.find?_eq_none]
    intro c hc
    simp only [beq_iff_eq]
    exact fun eq => outside (eq ▸ List.mem_map_of_mem (List.mem_reverse.mp hc))
  simp [none,ConLeche.Env.find?]

private theorem nestedUnpublished {prior Γ after p n} {E F : Env} {shape : BlockShape}
    (prev : Admits prior Γ) (step : Admits (.nested p :: prior) after)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (pushes : F = E.pushDelta (ConLeche.blockConstants shape)
      ((ConLeche.blockTables shape shape.members).getD [])) :
    ∀ i, Fresh after i → Fresh Γ i ∧ F.find? (n.constant i) = E.find? (n.constant i) := by
  intro i fresh
  have old : Fresh Γ i := by
    intro u t q typed
    obtain ⟨nm,mem⟩ := (typeInHistory prev i).mp ⟨u,t,q,typed⟩
    obtain ⟨v,A,r,has⟩ := (typeInHistory step i).mpr
      ⟨nm,List.mem_append_right _ mem⟩
    exact fresh v A r has
  refine ⟨old,?_⟩
  rw [pushes]
  apply findDeltaOutside
  intro found
  obtain ⟨c,hc,cn⟩ := blockConstants_names_mem hread _ found
  have named := List.mem_map.mpr ⟨c,hc,cn⟩
  rw [nestedRecordNames] at named
  obtain ⟨d,hd,dn⟩ := List.mem_map.mp named
  have ix := inj _ _ dn
  have de : (d.index,d.name) ∈ (Declaration.nested p).constants := List.mem_map_of_mem hd
  obtain ⟨v,A,r,has⟩ := (typeInHistory step i).mpr
    ⟨d.name,List.mem_append_left _ (ix ▸ de)⟩
  exact fresh v A r has

/-- Extend the complete history invariant once the accepted installation's
agreements have been supplied. This part is independent of how those
agreements, and the checker's successful run, are derived. -/
theorem HistoryModel.nestedExtensionOfAccepted {V : Type _} [ConLeche.SetTheory V]
    {prior Γ after p n a base shape E}
    (s : HistoryModel V prior Γ n a base)
    (prev : Admits prior Γ) (step : Admits (.nested p :: prior) after)
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (parsed : ParsedNested p n shape)
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (records p n) p.original.numParams) = .ok E)
    (nat : NatFacts s.env)
    (unreserved : ∀ c ∈ records p n, ConLeche.reservedBasisNames.contains c.name = false)
    (ag : Agreements after.1 after.2 n E) (pinned : PinnedNames (.nested p :: prior) n) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested n ex.after.env p ∧ NestedIotaReads ex.after.model.normalize n p := by
  have pushes := ConLeche.Cached.checkDecl_pushes accepted
  simp only [ConLeche.declConstants,ConLeche.declTables,hread] at pushes
  have outside := nestedUnpublished prev step s.interprets.2.1 hread pushes
  obtain ⟨_,keep,stored,reads,_,m,agree,_,cover,_⟩ :=
    nestedCompletion V accepted hread parsed s.model s.cover nat unreserved
  have old := keep.interprets agree s.references s.interprets
  refine ⟨⟨⟨E,m,cover,ag,⟨pinned,old.2.1,?_,?_,?_⟩,?_,?_⟩,keep,agree⟩,
    stored,reads m.normalize⟩
  · intro b h; exact old.2.2.1 b ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro q h; exact old.2.2.2.1 q ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro d h; exact old.2.2.2.2 d ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro d h v hv ps
    exact keep.references (s.references d ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction)) v hv ps)
  · intro i fresh
    obtain ⟨vacant,eq⟩ := outside i fresh
    exact eq.trans (s.scope i vacant)

theorem SmallBasis.natFactsOfKeeps {E : Env} (keeps : Keeps SmallBasis.env E) : NatFacts E := by
  exact ⟨fun _ => by
    rw [keeps _ _ (show SmallBasis.env.find? ConLeche.natName = some ConLeche.natI from rfl),
      keeps _ _ (show SmallBasis.env.find? ConLeche.natZeroName = some ConLeche.natZeroA from rfl),
      keeps _ _ (show SmallBasis.env.find? ConLeche.natSuccName = some ConLeche.natSuccA from rfl)]
    decide⟩

theorem nestedRecordsUnreserved {xs final p} (hist : Admits xs final)
    (seen : Declaration.nested p ∈ xs) (aux : List ConLeche.Name) :
    ∀ c ∈ records p (historyNames xs aux), ConLeche.reservedBasisNames.contains c.name = false := by
  intro c hc
  have nm := List.mem_map_of_mem (f := ConstantInfo.name) hc
  rw [nestedRecordNames] at nm
  obtain ⟨d,hd,dn⟩ := List.mem_map.mp nm
  rw [← dn]
  exact historyNamesNestedUnreserved hist seen (List.mem_map_of_mem hd) aux

/-- At the small basis the prefix supplies all three Nat records, and the
common scoped allocator supplies the unreserved and pinned name facts. -/
theorem SmallBasis.nestedExtensionOfAccepted {V : Type _} [ConLeche.SetTheory V]
    {xs final prior Γ after p a shape E}
    (hist : Admits xs final) (suffix : (.nested p :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (basisNames xs) a SmallBasis.env)
    (prev : Admits prior Γ) (step : Admits (.nested p :: prior) after)
    (basis : Keeps SmallBasis.env s.env)
    (hread : ConLeche.readBlock p.original.numParams
      (VLean.FamilySoundness.NestedPublicBridge.records p (basisNames xs)) = .ok shape)
    (parsed : ParsedNested p (basisNames xs) shape)
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (VLean.FamilySoundness.NestedPublicBridge.records p (basisNames xs)) p.original.numParams) = .ok E)
    (ag : Agreements after.1 after.2 (basisNames xs) E) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested (basisNames xs) ex.after.env p ∧ NestedIotaReads ex.after.model.normalize (basisNames xs) p :=
  s.nestedExtensionOfAccepted prev step hread parsed accepted (natFactsOfKeeps basis)
    (nestedRecordsUnreserved hist (suffix.subset (.head _)) _) ag
    (fun _ _ found protectedName =>
      historyNamesOnPrefix hist suffix _ found (List.mem_append_left _ protectedName))

end VLean.TermAdmission
