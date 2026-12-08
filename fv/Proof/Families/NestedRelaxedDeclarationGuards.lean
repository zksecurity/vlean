import Proof.Families.NestedRelaxedStagedTypes
import Proof.Families.NestedRelaxedConstantGuards
import Proof.TermAdmission.NestedHistoryInstall

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedRelaxedDeclarationGuards
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.TermAdmission VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedPublicShape
open VLean.FamilySoundness.NestedStagedTypes
open VLean.FamilySoundness.NestedRelaxedStagedTypes
open VLean.FamilySoundness.NestedPublicBridge
open VLean.FamilySoundness.NestedGeneratorRename
open VLean.FamilySoundness.NestedPublicRowsRename
open VLean.FamilySoundness.NestedLiteralRename
open VLean.FamilySoundness.NestedInferredStages
open VLean.FamilySoundness.NestedRelaxedConstantGuards

theorem piSortTeleLen_of_piBinders : ∀ (e : ConLeche.Expr) (ds : List ConLeche.Expr)
    (u : ConLeche.Level), e.piBinders = (ds, .sort u) → e.piSortTeleLen? = some ds.length
  | .forallE A B, ds, u, h => by
    cases hb : B.piBinders with
    | mk bs tail =>
      simp only [ConLeche.Expr.piBinders, hb, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [ConLeche.Expr.piSortTeleLen?, piSortTeleLen_of_piBinders B bs u hb,
        Option.map_some, List.length_cons]
  | .sort v, ds, u, h => by
    simp only [ConLeche.Expr.piBinders, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rfl
  | .bvar _, _, _, h | .fvar _ _, _, _, h | .const _ _, _, _, h
  | .app _ _, _, _, h | .lam _ _, _, _, h | .letE _ _ _, _, _, h
  | .lit _, _, _, h | .proj _ _ _, _, _, h => by
    simp [ConLeche.Expr.piBinders] at h

theorem basisNamesOk_of_unreserved {block : List ConLeche.ConstantInfo} (np : Nat)
    (h : ∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false) :
    ConLeche.basisNamesOk (.indDecl block np) = true := by
  have all : (block.map (·.name)).all (fun n => !ConLeche.reservedBasisNames.contains n) = true := by
    simp only [List.all_map, List.all_eq_true]
    intro c hc
    change (!ConLeche.reservedBasisNames.contains c.name) = true
    rw [h c hc]; rfl
  have none : ConLeche.basisNameHit block = none := by
    cases hit : ConLeche.basisNameHit block with
    | none => rfl
    | some k =>
      change [ConLeche.BasisKind.eqK, .natK, .emptyK, .falseK].find?
        (fun k => k.decls.map (·.name) == block.map (·.name)) = some k at hit
      have mem := List.mem_of_find?_eq_some hit
      have test : (k.decls.map (·.name) == block.map (·.name)) = true :=
        List.find?_some (p := fun kind : ConLeche.BasisKind => kind.decls.map (·.name) == block.map (·.name)) hit
      have eq := beq_iff_eq.mp test
      have bad : (k.decls.map (·.name)).all (fun n => !ConLeche.reservedBasisNames.contains n) = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> decide
      rw [eq, all] at bad
      contradiction
  simpa only [ConLeche.basisNamesOk, none, List.all_map, Function.comp_def] using all

theorem bools_of_roots (p : ConLeche.BlockShape)
    (roots : ∀ m ∈ p.members, rootNumber m.cvT.name ≠ 0) :
    ConLeche.boolTrueName ∉ p.memberNames ∧ ConLeche.boolFalseName ∉ p.memberNames := by
  constructor
  · intro h
    obtain ⟨m, hm, eq⟩ := List.mem_map.mp h
    have hr := roots m hm
    rw [eq] at hr
    exact hr (by decide)
  · intro h
    obtain ⟨m, hm, eq⟩ := List.mem_map.mp h
    have hr := roots m hm
    rw [eq] at hr
    exact hr (by decide)

theorem nested_basisNamesOk {xs : List VLean.Core.Admission.Declaration} {final : Context}
    {p : PublicBlock} (hist : VLean.Core.Admission.Admits xs final)
    (seen : VLean.Core.Admission.Declaration.nested p ∈ xs) (aux : List ConLeche.Name) :
    ConLeche.basisNamesOk (.indDecl (records p (historyNames xs aux)) p.original.numParams) = true :=
  basisNamesOk_of_unreserved _ (nestedRecordsUnreserved hist seen aux)

section Certificate
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)

include cert in
theorem relaxed_indParamsOk (n : Names) :
    ConLeche.indParamsOk p.original.numParams (records p n) = true := by
  simp only [ConLeche.indParamsOk, records, List.all_append, List.all_map, List.all_flatMap,
    Function.comp_def, beq_self_eq_true]
  simp only [List.all_eq_true, Bool.and_eq_true, beq_self_eq_true, implies_true, and_true]
  intro m hm
  obtain ⟨ds, u, spine, len⟩ := cert.formerTelescopes m hm
  have hb := piBinders_term (declarationNames n (familyFormals p.original.numUniverses))
    m.former.type ds (.sort u) spine
  have hp := piSortTeleLen_of_piBinders _ _ _ hb
  simp only [Constant.translate, hp, List.length_map, len]
  simp

include cert in
theorem relaxed_shape_nodup (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j) :
    ((shapeAt n p w.sort).allCtors.map (·.1.name)).Nodup ∧
      (shapeAt n p w.sort).memberNames.Nodup := by
  have nd := (relaxed_names_nodup_prefix cert n inj).1
  simp only [List.map_append] at nd
  have fn := (List.nodup_append.mp nd).1
  have cn := (List.nodup_append.mp nd).2.1
  constructor
  · simpa only [shapeAt, ConLeche.BlockShape.allCtors, ConLeche.BlockShape.memberCtors,
      CCV, Cc, ctors_const, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def,
      List.flatMap_def, List.map_flatten]
      using cn
  · simpa only [shapeAt, ConLeche.BlockShape.memberNames, FCV, Fc, formers_const,
      List.map_map, Function.comp_def] using fn

theorem relaxed_shape_bools (n : Names)
    (root : ∀ c ∈ p.constants, rootNumber (n.constant c.index) ≠ 0) :
    ConLeche.boolTrueName ∉ (shapeAt n p w.sort).memberNames ∧
      ConLeche.boolFalseName ∉ (shapeAt n p w.sort).memberNames := by
  apply bools_of_roots
  intro m hm
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
  have hfc : m0.former ∈ Fc p := by
    rw [Fc, formers_const]
    exact List.mem_map_of_mem hm0
  exact root _ (Fc_mem hfc)

include cert in
theorem relaxed_indices_renamed {r : ConLeche.Name → ConLeche.Name} {target : ConLeche.Env}
    {Ty : Typing}
    (typed : ∀ d e ty, (PublicCheck.formerBundle roles src p).infer before.1 d e ty →
      Ty target d (renameExpr r id e) (renameExpr r id ty)) :
    ∀ m ∈ (renameBlockShape r (PublicCheck.shape p w.sort)).members, ∃ fvs rest,
      ConLeche.openPisAtFvars ((PublicCheck.shape p w.sort).nP + m.nIdx) m.cvT.type 0 = some (fvs, rest) ∧
      IndicesTyped Ty target (PublicCheck.shape p w.sort).nP fvs := by
  intro m hmem
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨fvs, rest, opened, hfields⟩ := cert.indices m0 hm0
  refine ⟨fvs.map (renameExpr r id), renameExpr r id rest, ?_, ?_⟩
  · change ConLeche.openPisAtFvars ((PublicCheck.shape p w.sort).nP + m0.nIdx)
      (renameExpr r id m0.cvT.type) 0 = _
    rw [← renameExpr_openPisAtFvars, opened]; rfl
  · intro j fv hf
    rw [← List.map_drop, List.getElem?_map, Option.map_eq_some_iff] at hf
    obtain ⟨fv0, hf, rfl⟩ := hf
    obtain ⟨u, hu⟩ := hfields j fv0 hf
    refine ⟨u, ?_⟩
    have ht := typed _ _ _ hu
    simpa only [renameExpr_fvarTypeD, renameExpr, renameLevel_id] using ht

end Certificate
end VLean.FamilySoundness.NestedRelaxedDeclarationGuards
