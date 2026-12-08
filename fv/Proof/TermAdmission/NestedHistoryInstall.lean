import Proof.Families.NestedCheckedInstall
import Proof.TermAdmission.PublicHistoryFold
import Proof.TermAdmission.NestedInstalledAgreements
import Proof.TermAdmission.NestedInstalledFires
import Proof.Families.NestedSyntacticReadings

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche (BlockShape ConstantInfo Env)
open ConLeche.Model ConLeche.Sem
open VLean.FamilySoundness.NestedPublicBridge (records)
open VLean.FamilySoundness.NestedCheckedInstall (ParsedNested nestedCompletion)

/-- **A pushed record keeps the tables of every existing name**: its tables are at its own names,
which are fresh. -/
theorem keepsTables_pushDelta {env : Env} {d : ConLeche.Declaration}
    (fresh : ∀ c ∈ ConLeche.declConstants d, env.find? c.name = none)
    (names : ∀ t ∈ ConLeche.declTables d, t.structName ∈ (ConLeche.declConstants d).map (·.toConstantVal.name)) :
    KeepsTables env (env.pushDelta (ConLeche.declConstants d) (ConLeche.declTables d)) := by
  intro k hk
  have hk' := hk
  obtain ⟨ci, hit⟩ := Option.isSome_iff_exists.mp hk
  have constsNone : (ConLeche.declConstants d).reverse.find? (fun c => c.name == k) = none := by
    rw [List.find?_eq_none]
    intro c hc eq
    have hck : c.name = k := beq_iff_eq.mp eq
    have := fresh c (List.mem_reverse.mp hc)
    rw [hck, hit] at this
    cases this
  have hnew : (env.pushDelta (ConLeche.declConstants d) (ConLeche.declTables d)).find? k = some ci := by
    unfold ConLeche.Env.find? at hit ⊢
    simp only [ConLeche.Env.pushDelta, List.find?_append, constsNone, hit, Option.none_or]
  have none : (ConLeche.declTables d).reverse.find? (fun t => t.structName == k) = none := by
    rw [List.find?_eq_none]
    intro t ht eq
    have mem := names t (List.mem_reverse.mp ht)
    have eqk : t.structName = k := beq_iff_eq.mp eq
    obtain ⟨c, hc, hn⟩ := List.mem_map.mp mem
    have := fresh c hc
    have hck : c.name = k := by rw [ConLeche.ConstantInfo.name]; exact hn.trans eqk
    rw [hck, hit] at this
    cases this
  simp only [ConLeche.Env.findTable?, hk', hnew, Option.isSome_some, ite_true]
  simp only [ConLeche.Env.pushDelta, List.find?_append, none, Option.none_or]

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

private theorem nestedUnpublished {roles before hidden after p n} {E F : Env} {shape : BlockShape}
    (pub : NestedAgreements.NestedPublication roles before hidden p after)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (pushes : F = E.pushDelta (ConLeche.blockConstants shape)
      ((ConLeche.blockTables shape shape.members).getD [])) :
    ∀ i, Fresh after i → Fresh before i ∧ F.find? (n.constant i) = E.find? (n.constant i) := by
  intro i fresh
  have look := FamilySoundness.NestedPublicLookups.published_constType p (markPrivate before hidden) roles i
  have old : Fresh before i := by
    intro u t q typed
    apply fresh u t q
    rw [pub.publication]
    exact (look u t q).mpr (.inl typed)
  refine ⟨old,?_⟩
  rw [pushes]
  apply findDeltaOutside
  intro found
  obtain ⟨c,hc,cn⟩ := blockConstants_names_mem hread _ found
  have named := List.mem_map.mpr ⟨c,hc,cn⟩
  rw [nestedRecordNames] at named
  obtain ⟨d,hd,dn⟩ := List.mem_map.mp named
  have ix := inj _ _ dn
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    subst ix
    apply fresh e.universes e.constant.type 0
    rw [pub.publication]
    exact (look _ _ 0).mpr (.inr (.inl ⟨e,he,rfl,rfl,rfl⟩))
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    subst ix
    apply fresh _ a.constant.type 0
    rw [pub.publication]
    exact (look _ _ 0).mpr (.inr (.inr ⟨a,ha,rfl,rfl,rfl⟩))

/-- A nested block with no protected names has no reserved roles. -/
theorem rolesNone_of_unprotected {h : Reserved.History} {p : PublicBlock}
    (unprotected : ∀ v ∈ p.constants, v.name ∉ Reserved.protectedNames) :
    ∀ e ∈ p.original.entries, Reserved.roles h p.original e.position = none :=
  fun _ _ => noReservedRoles (fun e' he' => unprotected e'.constant
    (List.mem_append_left _ (List.mem_map_of_mem he'))) _

theorem formers_nodup {roles before hidden p after}
    (pub : NestedAgreements.NestedPublication roles before hidden p after) :
    (p.original.members.map (·.former.index)).Nodup := by
  have h1 := (List.nodup_append.mp pub.indices).1
  unfold Block.entries at h1
  simp only [List.map_append] at h1
  have := (List.nodup_append.mp (List.nodup_append.mp h1).1).1
  rwa [VLean.Core.Families.Nested.formers_index] at this

/-- Extend the complete history invariant by an accepted nested installation: its agreements are
derived from the old agreements, the public facts of the publication, the installation, the public
syntax readings of the block's metadata and majors, and the absence of reserved roles. -/
theorem HistoryModel.nestedExtensionOfPublication {V : Type _} [ConLeche.SetTheory V]
    {prior after p n a base shape E roles before hidden}
    (s : HistoryModel V prior before n a base)
    (owners : OwnersTyped before) (arity : NestedAgreements.CtorArity before)
    (pub : NestedAgreements.NestedPublication roles before hidden p after)
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (parsed : ParsedNested p n shape)
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (records p n) p.original.numParams) = .ok E)
    (nat : NatFacts s.env)
    (unreserved : ∀ c ∈ records p n, ConLeche.reservedBasisNames.contains c.name = false)
    (readings : PublicReadings p) (majors : PublicMajors p)
    (rolesNone : ∀ e ∈ p.original.entries, roles p.original e.position = none)
    (pinned : PinnedNames (.nested p :: prior) n) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested n ex.after.env p ∧ NestedIotaReads ex.after.model.normalize n p := by
  have pushes := ConLeche.Cached.checkDecl_pushes accepted
  have fresh := ConLeche.Cached.checkDecl_fresh accepted
  have tablesKeep : KeepsTables s.env E := by
    rw [pushes]
    exact keepsTables_pushDelta fresh.2 (fun t ht => ConLeche.Driver.declTables_names ht)
  simp only [ConLeche.declConstants,ConLeche.declTables,hread] at pushes fresh
  have outside := nestedUnpublished pub s.interprets.2.1 hread pushes
  obtain ⟨run,keep,stored,reads,fires,m,agree,_,cover,_⟩ :=
    nestedCompletion V accepted hread parsed s.model s.cover nat unreserved
  have tables := NestedAgreements.blockRun_tables (ConLeche.readBlock_declared hread) run
  have inst : NestedAgreements.Installed n s.env E p shape :=
    ⟨hread,VLean.FamilySoundness.NestedCheckedInstall.aligned hread parsed,pushes,tables,
      s.interprets.2.1,formers_nodup pub,
      VLean.FamilySoundness.NestedSyntacticReadings.parsed_nIdx hread readings,
      VLean.FamilySoundness.NestedSyntacticReadings.parsed_recursive hread parsed s.interprets.2.1 readings,
      fresh.1,
      ConLeche.Semantics.blockRun_envWF s.model.wf run,run,fires,
      VLean.FamilySoundness.NestedFireComparands.recReads_of_accepted accepted hread⟩
  have ag : Agreements after.1 after.2 n E :=
    NestedAgreements.nested_agreements pub rolesNone s.agreements owners arity keep stored inst
      pub.ruleKeys (NestedFires.fire_levels inst keep)
      (NestedFires.domain_agreement pub s.agreements owners keep inst
        (NestedFires.plain_of_majors pub inst majors))
  have old := keep.interprets agree s.references s.interprets
  refine ⟨⟨⟨E,m,cover,ag,⟨pinned,old.2.1,?_,?_,?_⟩,?_,?_,?_⟩,keep,tablesKeep,agree⟩,
    stored,reads m.normalize⟩
  · intro b h; exact old.2.2.1 b ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro q h; exact old.2.2.2.1 q ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro d h; exact old.2.2.2.2 d ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro d h v hv ps
    exact keep.references (s.references d ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction)) v hv ps)
  · intro i fresh
    obtain ⟨vacant,eq⟩ := outside i fresh
    exact eq.trans (s.scope i vacant)
  · intro d h k
    obtain ⟨cv,hit⟩ := s.pointKinds d ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction)) k
    exact ⟨cv,keep _ _ hit⟩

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
theorem SmallBasis.nestedExtensionOfPublication {V : Type _} [ConLeche.SetTheory V]
    {xs final prior after p a shape E roles before hidden}
    (hist : Admits xs final) (suffix : (.nested p :: prior) <:+ xs)
    (s : HistoryModel V prior before (basisNames xs) a SmallBasis.env)
    (owners : OwnersTyped before) (arity : NestedAgreements.CtorArity before)
    (pub : NestedAgreements.NestedPublication roles before hidden p after)
    (basis : Keeps SmallBasis.env s.env)
    (hread : ConLeche.readBlock p.original.numParams
      (VLean.FamilySoundness.NestedPublicBridge.records p (basisNames xs)) = .ok shape)
    (parsed : ParsedNested p (basisNames xs) shape)
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (VLean.FamilySoundness.NestedPublicBridge.records p (basisNames xs)) p.original.numParams) = .ok E)
    (readings : PublicReadings p) (majors : PublicMajors p)
    (rolesNone : ∀ e ∈ p.original.entries, roles p.original e.position = none) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested (basisNames xs) ex.after.env p ∧ NestedIotaReads ex.after.model.normalize (basisNames xs) p :=
  s.nestedExtensionOfPublication owners arity pub hread parsed accepted (natFactsOfKeeps basis)
    (nestedRecordsUnreserved hist (suffix.subset (.head _)) _) readings majors rolesNone
    (fun _ _ found protectedName =>
      historyNamesOnPrefix hist suffix _ found (List.mem_append_left _ protectedName))

end VLean.TermAdmission
