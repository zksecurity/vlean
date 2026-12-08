/- The family records and their projection tables are checked at the exact
auxiliary environment. The authenticated source supplies all entry indices
and the derived recursor and computation rules. -/
import Proof.TermAdmission.CertificateSingletonShape

set_option autoImplicit false
namespace VLean.TermAdmission.CertificateSingleton
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.Model
open SmallBasis StructuralShape

theorem Pin.checked (p : Pin) :
    CertificatePrelude.environment.find? p.key = some p.formerInfo ∧
    CertificatePrelude.environment.find? p.ctor = some p.ctorInfo ∧
    CertificatePrelude.environment.find? (p.key.str "rec") = some p.recInfo := by
  cases p <;> exact ⟨by decide,by decide,by decide⟩

private def Pin.checkedTable (p : Pin) : ProjTable :=
  (CertificatePrelude.environment.findTable? p.key).getD default

theorem Pin.table (p : Pin) :
    let t := p.checkedTable
    CertificatePrelude.environment.findTable? p.key = some t ∧
      t.structName = p.key ∧ t.ctor = p.ctor ∧ t.numParams = p.params ∧
      t.numFields = p.fields ∧ t.levelParams = familyFormals p.arity ∧
      structProjBodies t.structName t.numParams t.numFields p.ctorType = some t.bodies := by
  cases p <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,by decide⟩

private theorem Pin.reads (p : Pin) {E : Env} (keeps : Keeps CertificatePrelude.environment E) :
    RecReads E.find? p.recInfo := by
  unfold Pin.recInfo
  apply recReads_of_rules
  intro j r atRule
  cases j with
  | zero =>
    have eq : p.rule = r := Option.some.inj atRule
    subst r
    have read := keeps _ _ p.checked.2.1
    cases p <;> exact ruleReadsB_of_firstReads read (by decide)
  | succ k => contradiction

private theorem stepRecName {roles ann Γ b Δ} (step : FamilyStep roles ann Γ b Δ)
    {m : Member} (mem : m ∈ b.members) : m.recursor.name = m.former.name.str "rec" := by
  have atSingle {m' : Member} (one : b.members = [m'])
      (rec : m'.recursor.name = m'.former.name.str "rec") : m.recursor.name = m.former.name.str "rec" :=
    (List.mem_singleton.mp (one ▸ mem)) ▸ rec
  cases step with
  | nonrecursive _ shape _ _ rn => exact atSingle shape.single rn
  | recursive _ shape _ _ rn => exact atSingle shape.single rn
  | empty _ shape _ _ rn => exact atSingle shape.single rn
  | direct _ shape _ _ rn => exact atSingle shape.single rn
  | directRecursive _ shape _ _ rn => exact atSingle shape.single rn
  | «mutual» _ _ _ _ rn => exact rn _ mem

private theorem Pin.annotations {p : Pin} {prior : List Core.Admission.Declaration} {n : Names}
    (names : PinnedNames prior n) {i j : Nat} (eq : n.constant i = p.rawNames.constant j) :
    Reserved.annotations (canonical prior) i = none := by
  unfold Reserved.annotations
  cases hit : canonical prior i with
  | none => rfl
  | some k =>
    have off (mem : k ∈ ["optParam","autoParam","outParam","semiOutParam"].map (.str .anonymous ·)) :
        False := by
      have pk : k ∈ Reserved.protectedNames := by
        simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> decide
      have same := (names i k hit pk).symm.trans eq
      exact p.locals j (same ▸ mem)
    change (if k = .str .anonymous "optParam" ∨ k = .str .anonymous "autoParam" then some 2
      else if k = .str .anonymous "outParam" ∨ k = .str .anonymous "semiOutParam" then some 1
      else none) = none
    split
    · rename_i h
      rcases h with rfl | rfl <;> exact (off (by decide)).elim
    · split
      · rename_i h
        rcases h with rfl | rfl <;> exact (off (by decide)).elim
      · rfl

theorem replayAt {V : Type _} [SetTheory V] {xs prior final Γ Δ b a m} {p : Pin} {base : Env}
    (copies : Keeps CertificatePrelude.environment base)
    (copiedTables : KeepsTables CertificatePrelude.environment base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (one : b.members = [m]) (key : m.former.name = p.key)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (keeps : Keeps base s.env)
    (keptTables : KeepsTables base s.env) :
    ∃ ex : s.Extension (.family b :: prior) Δ,
      FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs base) b := by
  let n := auxiliaryNames xs base
  have presentBase {k : Name} (hit : (CertificatePrelude.environment.find? k).isSome = true) :
      (base.find? k).isSome = true := by
    obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp hit
    exact Option.isSome_iff_exists.mpr ⟨ci,copies k ci loc⟩
  have keep : Keeps CertificatePrelude.environment s.env := fun k ci hit => keeps k ci (copies k ci hit)
  have tablesKeep : KeepsTables CertificatePrelude.environment s.env := fun k hit =>
    (keptTables k (presentBase hit)).trans (copiedTables k hit)
  have smem : m ∈ b.members := by simp [one]
  have rName : m.recursor.name = p.key.str "rec" := (stepRecName step smem).trans (congrArg (·.str "rec") key)
  obtain ⟨c₀,cs₀,cn₀⟩ := Pin.ctorNames (p := p) one key matched
  have present (e : Entry) (mem : e ∈ b.entries) : (base.find? e.constant.name).isSome = true := by
    apply presentBase
    rcases singleEntries one mem with rfl | ⟨j,rfl⟩ | rfl
    · change (CertificatePrelude.environment.find? m.former.name).isSome = true
      rw [key,p.checked.1]; rfl
    · have eq : m.ctors[j] = c₀ := by simp [cs₀]
      change (CertificatePrelude.environment.find? m.ctors[j].name).isSome = true
      rw [eq,cn₀,p.checked.2.1]; rfl
    · change (CertificatePrelude.environment.find? m.recursor.name).isSome = true
      rw [rName,p.checked.2.2]; rfl
  have named := reservedFamilyNames hist suffix step matched base present
  have fk := (named _ (formerEntry one)).trans key
  have rr := (named _ (recEntry one)).trans rName
  have earlier : prior <:+ xs := (List.suffix_cons _ _).trans suffix
  obtain ⟨c,src⟩ := p.source one key matched fk (fun _ _ h live => historyNamesAtStored hist earlier base h (presentBase live))
  have cMem : c ∈ m.ctors := by simp [src.ctors]
  obtain ⟨j,cAt⟩ := List.mem_iff_getElem?.mp cMem
  have inEntries := List.mem_append_left b.recursors
    (List.mem_append_right b.formers (ctorEntryAt one cAt))
  have ck := (named _ inEntries).trans src.ctorName
  have pinned : PinnedNames prior n := fun _ _ h mem => historyNamesOnPrefix hist earlier _ h (List.mem_append_left _ mem)
  have pn : PinnedNames (.family b :: prior) n := fun _ _ h mem =>
    historyNamesOnPrefix hist suffix _ h (List.mem_append_left _ mem)
  have inj : Function.Injective n.constant := fun _ _ h =>
    historyNamesInjective hist (base.consts.map ConstantInfo.name) h
  obtain ⟨shape,majors⟩ := src.shapeOfStep step one fk ck inj
    (fun _ _ eq => p.annotations pinned eq)
  obtain ⟨rf,rc,rt⟩ := src.records shape one fk ck rr
  have reads : FamilyReads b m n s.env := by
    constructor
    · rw [fk,rf]; exact keep _ _ p.checked.1
    · intro j
      have eq : m.ctors[j] = c := by simp [src.ctors]
      rw [eq,ck,rc]; exact keep _ _ p.checked.2.1
    · rw [rr,rt]; exact keep _ _ p.checked.2.2
  have ty := congrArg (·.toConstantVal.type) rc
  change (c.translate n (familyFormals b.numUniverses)).type = p.ctorType at ty
  have tables : HasStructureTable n s.env b m := by
    intro d ds
    have eq := List.singleton_inj.mp (src.ctors.symm.trans ds)
    subst d
    obtain ⟨stored,fn,cn,np,nf,us,body⟩ := p.table
    refine ⟨p.checkedTable,?_,fn.trans fk.symm,cn.trans ck.symm,np.trans src.params.symm,
      nf.trans shape.fields.symm,us.trans (congrArg familyFormals src.arity).symm,?_⟩
    · have live : (CertificatePrelude.environment.find? p.key).isSome = true := by change _; rw [p.checked.1]; rfl
      rw [fk,tablesKeep _ live]
      exact stored
    · rw [ty]
      exact body
  have spines : ∀ j : Fin m.ctors.length, ((m.ctors[j].translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams + m.ctors[j].numFields)).isSome = true := by
    intro j
    have eq : m.ctors[j] = c := by simp [src.ctors]
    rw [eq,ty,src.params,shape.fields]
    cases p <;> rfl
  apply finishStructureReplay s history fresh new step ordinary one shape.indices reads tables spines majors pn
  intro F hF
  rw [rt]
  exact p.reads (fun k ci hit => hF k ci (keep _ _ hit))

theorem replay {V : Type _} [SetTheory V] {xs prior final Γ Δ b a m} {p : Pin}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs CertificatePrelude.environment) a CertificatePrelude.environment)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (one : b.members = [m]) (key : m.former.name = p.key)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (keep : Keeps CertificatePrelude.environment s.env)
    (tablesKeep : KeepsTables CertificatePrelude.environment s.env) :
    ∃ ex : s.Extension (.family b :: prior) Δ,
      FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs CertificatePrelude.environment) b :=
  replayAt (fun _ _ h => h) (fun _ _ => rfl) hist suffix s history fresh new step ordinary one
    key matched keep tablesKeep

end VLean.TermAdmission.CertificateSingleton
