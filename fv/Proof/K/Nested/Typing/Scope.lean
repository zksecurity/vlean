import Proof.K.Nested.Typing.Bundle
import Proof.Families.NestedOccurrenceBounds

/-! The entries of a certificate view: distinct names, distinct universe
parameters, and types whose universe parameters are declared. The View
providers return the encoded type of an entry. Instantiating it needs the
bound on the raw term, which is recovered here from the encoding. -/

set_option autoImplicit false
namespace VLean.K.Nested.Typing
open Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (term level declarationNames)
open ConLeche (ConstantInfo)

/-! ### Reading the parameter bound from an encoded term -/

private theorem level_bounded {ps : List ConLeche.Name} (named : .anonymous ∉ ps) {u : Level}
    (defined : (level (declarationNames indexNames ps) u).allParamsDefined ps = true) :
    lpb u ≤ ps.length := by
  induction u with
  | param i =>
    by_contra out
    have none : ps[i]? = none := List.getElem?_eq_none (by simp only [lpb] at out; omega)
    simp [level, declarationNames, ConLeche.Level.allParamsDefined, none, named] at defined
  | _ => simp_all [level, lpb, ConLeche.Level.allParamsDefined, Nat.max_le]

private theorem levels_bounded {ps : List ConLeche.Name} (named : .anonymous ∉ ps) {us : List Level}
    (defined : ∀ u ∈ us, (level (declarationNames indexNames ps) u).allParamsDefined ps = true) :
    us.foldr (fun u b => max (lpb u) b) 0 ≤ ps.length := by
  induction us with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    exact Nat.max_le.mpr ⟨level_bounded named (defined u (by simp)),
      ih fun x mem => defined x (List.mem_cons_of_mem _ mem)⟩

/-- An encoding whose parameters are declared has a raw term within the
declaration's universe arity. -/
theorem bounded_of_defined {ps : List ConLeche.Name} (named : .anonymous ∉ ps) {e : Expr}
    (defined : (encode ps e).allLevelParamsDefined ps = true) : exprLpb e ≤ ps.length := by
  unfold encode at defined
  induction e with
  | sort u => exact level_bounded named defined
  | const c us =>
    refine levels_bounded named fun u mem => ?_
    simp only [term, ConLeche.Expr.allLevelParamsDefined, List.all_map, List.all_eq_true] at defined
    exact defined u mem
  | _ => simp_all [term, exprLpb, ConLeche.Expr.allLevelParamsDefined, Nat.max_le]

/-! ### Entries -/

/-- The parameters of an entry are distinct and named, and cover its type. -/
structure Declared (ci : ConstantInfo) : Prop where
  distinct : ci.toConstantVal.levelParams.Nodup
  named : .anonymous ∉ ci.toConstantVal.levelParams
  covered : ci.toConstantVal.type.allLevelParamsDefined ci.toConstantVal.levelParams = true

theorem formals_nodup (n : Nat) : (formals n).Nodup :=
  List.nodup_range.map fun _ _ h => (ConLeche.Name.num.inj h).2

theorem formals_named (n : Nat) : ConLeche.Name.anonymous ∉ formals n := by simp [formals]

theorem formals_length (n : Nat) : (formals n).length = n := by simp [formals]

theorem recursorFormals_nodup (b : Block) : (recursorFormals b).Nodup := by
  unfold recursorFormals
  split
  · exact List.nodup_cons.mpr ⟨by simp [formals, motiveName], formals_nodup _⟩
  · exact formals_nodup _

theorem recursorFormals_named (b : Block) : ConLeche.Name.anonymous ∉ recursorFormals b := by
  unfold recursorFormals
  split <;> simp [formals, motiveName]

/-- What the certificate states about its block independently of any typing
judgment, as far as the views use it. -/
structure BlockScope (before : Context) (p : PublicBlock) : Prop where
  distinct : (p.constants.map (·.index)).Nodup
  fresh : ∀ c ∈ p.constants, ∀ u t q, ¬before.1.constType c.index u t q
  bounds : ∀ e ∈ p.original.formers ++ p.original.constructors,
    Syntax p.original.numUniverses e.constant.type

/-- The generated recursor types mention only the recursors' parameters. Only
the last view, which holds these types, reads this. -/
def GeneratedScope (p : PublicBlock) (w : RelaxedWitness) : Prop :=
  ∀ t ∈ w.gtys, t.allLevelParamsDefined (recursorFormals p.original) = true

variable {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {p : PublicBlock} {w : RelaxedWitness}

theorem sourceEntry_declared {ci : ConstantInfo} (mem : ci ∈ src.environment.consts) : Declared ci := by
  obtain ⟨e, among, rfl⟩ := List.mem_map.mp mem
  have value : e.record.toConstantVal = e.value := by cases e <;> rfl
  have bound := (src.valid e among).2.1.2.2
  refine ⟨?_, ?_, ?_⟩ <;> rw [value]
  · exact formals_nodup _
  · exact formals_named _
  · exact encodeLevelsDefined _ _ (bound.trans_eq (formals_length _).symm)

private theorem typedEntry_declared {n : Nat} {c : Constant} (bound : Syntax n c.type) :
    Declared (typedEntry (formals n) c) :=
  ⟨formals_nodup _, formals_named _, encodeLevelsDefined _ _ (bound.2.2.trans_eq (formals_length _).symm)⟩

private theorem shape_formals {s : ConLeche.Level} {r : ConLeche.RecShape} (mem : r ∈ (shape p s).recs) :
    r.cvR.levelParams = recursorFormals p.original := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  rfl

/-- Every entry of a view has distinct parameters, which cover its type. The
generated types enter only at the last view. -/
theorem view_declared (scope : BlockScope before p) {s : Nat}
    (generated : 3 ≤ s → GeneratedScope p w) {ci : ConstantInfo}
    (mem : ci ∈ (View.introView src p w s).consts) : Declared ci := by
  have ctorView_declared : ∀ ci ∈ (ctorView src p).consts, Declared ci := by
    intro ci mem
    rcases List.mem_append.mp mem with mem | mem
    · exact sourceEntry_declared mem
    · obtain ⟨c, listed, rfl⟩ := List.mem_map.mp mem
      obtain ⟨e, among, rfl⟩ := List.mem_map.mp listed
      exact typedEntry_declared (scope.bounds e among)
  match s, generated, mem with
  | 0, _, mem => exact sourceEntry_declared mem
  | 1, _, mem =>
    rcases List.mem_append.mp mem with mem | mem
    · exact sourceEntry_declared mem
    · obtain ⟨c, listed, rfl⟩ := List.mem_map.mp mem
      obtain ⟨e, among, rfl⟩ := List.mem_map.mp listed
      exact typedEntry_declared (scope.bounds e (List.mem_append_left _ among))
  | 2, _, mem => exact ctorView_declared ci mem
  | s+3, generated, mem =>
    rcases List.mem_append.mp mem with mem | mem
    · exact ctorView_declared ci mem
    · obtain ⟨cv, listed, rfl⟩ := List.mem_map.mp mem
      obtain ⟨⟨r, t⟩, among, rfl⟩ := List.mem_map.mp listed
      have names := shape_formals (List.of_mem_zip among).1
      refine ⟨?_, ?_, ?_⟩ <;> simp only [ConstantInfo.toConstantVal, names]
      · exact recursorFormals_nodup _
      · exact recursorFormals_named _
      · exact generated (by omega) t (List.of_mem_zip among).2

/-! ### Distinct names -/

private theorem zip_names (ps : List ConLeche.RecShape) (ts : List ConLeche.Expr) :
    ((generatedConsts ps ts).map (·.name)).Sublist (ps.map (·.cvR.name)) := by
  induction ps generalizing ts with
  | nil => simp [generatedConsts]
  | cons r ps ih =>
    cases ts with
    | nil => simp [generatedConsts]
    | cons t ts => simpa [generatedConsts] using ih ts

private theorem map_zipIdx {α β : Type} (f : α → β) (l : List α) :
    l.zipIdx.map (fun x => f x.1) = l.map f := by
  exact List.map_map.symm.trans (congrArg (List.map f) (List.zipIdx_map_fst 0 l))

private theorem shape_names (s : ConLeche.Level) :
    (shape p s).recs.map (·.cvR.name) = p.recursors.map fun r => indexNames.constant r.constant.index := by
  simp only [shape, encodeConstant, List.map_map, Function.comp_def]
  exact map_zipIdx (fun r : RecursorRecord => indexNames.constant r.constant.index) _

private theorem recursor_constants :
    p.constants.map (·.index) =
      (p.original.formers ++ p.original.constructors).map (·.constant.index) ++
        p.recursors.map (·.constant.index) := by
  have member : p.original.recursors.map (fun e => e.constant.index) =
      p.original.members.map (·.recursor.index) := by
    simp only [Block.recursors, List.map_map, Function.comp_def]
    exact map_zipIdx (fun m : Member => m.recursor.index) _
  simp only [PublicBlock.constants, PublicBlock.recursors, Block.entries, List.map_append, List.map_map,
    Function.comp_def, List.append_assoc, member]

/-- The names of every view are distinct: the source entries have an earlier
type, and the block's slots are fresh and distinct. -/
theorem view_names_nodup (scope : BlockScope before p) (s : Nat) :
    ((View.introView src p w s).consts.map (·.name)).Nodup := by
  have all : ((src.entries.map (·.index) ++ p.constants.map (·.index)).map indexNames.constant).Nodup := by
    refine List.Nodup.map (fun _ _ h => (ConLeche.Name.num.inj h).2) (List.nodup_append.mpr
      ⟨src.distinct, scope.distinct, ?_⟩)
    intro i source j listed same
    obtain ⟨e, among, rfl⟩ := List.mem_map.mp source
    obtain ⟨x, new, rfl⟩ := List.mem_map.mp listed
    obtain ⟨q, typed⟩ := (src.valid e among).1
    exact scope.fresh x new _ _ _ (same ▸ typed)
  refine List.Nodup.sublist ?_ all
  have sources : src.environment.consts.map (·.name) =
      (src.entries.map (·.index)).map indexNames.constant := by
    have name (e : SourceEntry) : e.record.name = indexNames.constant e.index := by cases e <;> rfl
    simp only [Sources.environment, List.map_map, Function.comp_def, name]
  have entries (es : List Families.Entry) (ps : List ConLeche.Name) :
      ((es.map (·.constant)).map (typedEntry ps)).map (·.name) =
        (es.map (·.constant.index)).map indexNames.constant := by
    simp only [List.map_map]
    rfl
  rw [recursor_constants, List.map_append]
  match s with
  | 0 =>
    change (src.environment.consts.map _).Sublist _
    rw [sources]
    exact List.sublist_append_left _ _
  | 1 =>
    change ((src.environment.consts ++ _).map _).Sublist _
    rw [List.map_append, sources, entries]
    refine (List.Sublist.refl _).append ?_
    simp only [List.map_append, List.append_assoc]
    exact List.sublist_append_left _ _
  | 2 =>
    change ((src.environment.consts ++ _).map _).Sublist _
    rw [List.map_append, sources, entries]
    simp only [List.map_append, List.append_assoc]
    exact (List.Sublist.refl _).append ((List.Sublist.refl _).append (List.sublist_append_left _ _))
  | s+3 =>
    change (((src.environment.consts ++ _) ++ _).map _).Sublist _
    rw [List.map_append, List.map_append, sources, entries]
    simp only [List.map_append, List.append_assoc]
    refine (List.Sublist.refl _).append ((List.Sublist.refl _).append ((List.Sublist.refl _).append ?_))
    have names := zip_names (shape p w.sort).recs w.gtys
    rw [shape_names] at names
    simpa only [List.map_map, Function.comp_def, ConstantInfo.name, ConstantInfo.toConstantVal] using names

/-! ### The certificate has these scopes -/

theorem BlockScope.of_certificate {after : Context} {roles : Roles} {annotations : Nat → Option Nat}
    (cert : RelaxedCertificate roles annotations groups before p src w after) : BlockScope before p :=
  ⟨cert.fresh.1, fun c mem => (cert.fresh.2 c mem).2, cert.bounds.1⟩

theorem GeneratedScope.of_certificate {after : Context} {roles : Roles} {annotations : Nat → Option Nat}
    (cert : RelaxedCertificate roles annotations groups before p src w after) : GeneratedScope p w := by
  intro t mem
  obtain ⟨r, small, rfl⟩ := List.mem_iff_getElem.mp mem
  have recs : r < (shape p w.sort).recs.length := cert.generatedLengths.1 ▸ small
  have classes : r < w.read.recCls.length := cert.records ▸ recs
  have fields := cert.generatedTypes r _ _ _ (List.getElem?_eq_getElem recs)
    (List.getElem?_eq_getElem classes) (List.getElem?_eq_getElem small)
  rw [← shape_formals (List.getElem_mem recs)]
  exact fields.2.2.2.2.1

end VLean.K.Nested.Typing
