import Proof.K.Nested.View.Source
import Proof.Families.NestedPublicLookups
import Spec.Rules.Families.NestedPublicRelaxedCertificate

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)
open FamilySoundness.NestedPublicLookups (find?_nodup_at)
open FamilySoundness.NestedSourceEnv (ctor_constructors)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- At the certificate key, the header and the three entry tables are read
against the existing public block and generated-type witness. Only the
columns used by View are interpreted here. -/
structure BlockTables (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  header : ∀ {q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec},
    ((222, [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec]), (1 : F)) ∈ events →
    p.original.numUniverses = nu.val ∧ p.original.numParams = np.val ∧ p.original.large.toNat = l.val
  members : MemberReads events d traces b first p
  constructors : ∀ {i j id nf ty typer},
    ((227, [b, first, i, j, id, nf, ty, typer]), (1 : F)) ∈ events →
    ∃ m ctor, p.original.members[i.val]? = some m ∧ m.ctors[j.val]? = some ctor ∧
      ctor.index = d.slot id ∧ ctor.numFields = nf.val ∧ ctor.type = readExpr d traces ty
  recursors : ∀ {i id ni tgt nr ty cls gty},
    ((228, [b, first, i, id, ni, tgt, nr, ty, cls, gty]), (1 : F)) ∈ events →
    ∃ rec, (shape p w.sort).recs[i.val]? = some rec ∧
      rec.cvR.name = indexNames.constant (d.slot id) ∧ rec.cvR.levelParams = recursorFormals p.original ∧
      w.gtys[i.val]? = some (encode (recursorFormals p.original) (readExpr d traces gty))

def introView {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) (w : RelaxedWitness) (level : Nat) : ConLeche.Env :=
  match level with
  | 0 => src.environment
  | 1 => formerView src p
  | 2 => ctorView src p
  | _ => generatedView (ctorView src p) (generatedConsts (shape p w.sort).recs w.gtys)

private theorem introView_step {before : Context} {groups : List SourceGroup}
    (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) {s : Nat}
    (small : s < 3) :
    ∃ tail, (introView src p w (s+1)).consts = (introView src p w s).consts ++ tail := by
  have cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact ⟨_, rfl⟩
  · refine ⟨(p.original.constructors.map (·.constant)).map (typedEntry (formals p.original.numUniverses)), ?_⟩
    simp only [introView, formerView, ctorView, extendView, List.map_append, List.append_assoc]
  · exact ⟨_, rfl⟩

/-- Extending the certificate view appends entries. The exact record for
an already visible slot, including source constructor and definition
records, is preserved at every later view level. -/
theorem view_lookup_later {before : Context} {groups : List SourceGroup}
    (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness)
    {s later : Nat} {name : ConLeche.Name} {ci : ConLeche.ConstantInfo}
    (le : s ≤ later) (bound : later < 4)
    (lookup : (introView src p w s).find? name = some ci) :
    (introView src p w later).find? name = some ci := by
  induction later with
  | zero =>
    have same : s = 0 := by omega
    rwa [same] at lookup
  | succ later ih =>
    by_cases same : s = later+1
    · rwa [same] at lookup
    have old := ih (by omega) (by omega)
    obtain ⟨tail, extend⟩ := introView_step src p w (s := later) (by omega)
    unfold ConLeche.Env.find? at old ⊢
    rw [extend, List.find?_append, old]
    rfl

/-- The type and formal parameters of a view result, with the type payload
decoded under the actual formal names of the entry. -/
def ViewType (env : ConLeche.Env) (i arity : Nat) (raw : VLean.Expr) : Prop :=
  ∃ ci, env.find? (indexNames.constant i) = some ci ∧
    ci.toConstantVal.levelParams.length = arity ∧ ci.toConstantVal.type = encode ci.toConstantVal.levelParams raw

theorem find_viewRecord {env : ConLeche.Env} (unique : (env.consts.map (·.name)).Nodup)
    {ci : ConLeche.ConstantInfo} (mem : ci ∈ env.consts) :
    env.find? ci.name = some ci := by
  obtain ⟨_, hit⟩ := List.getElem?_of_mem mem
  exact find?_nodup_at ConLeche.ConstantInfo.name _ unique hit

theorem source_names_nodup {before : Context} {groups : List SourceGroup} (src : Sources before groups) :
    (src.environment.consts.map (·.name)).Nodup := by
  have name (x : SourceEntry) : x.record.name = indexNames.constant x.index := by
    cases x <;> rfl
  have inj : Function.Injective indexNames.constant := by intro i j h; exact (ConLeche.Name.num.inj h).2
  simpa only [Sources.environment, List.map_map, Function.comp_def, name] using src.distinct.map inj

theorem find_sourceRecord {before : Context} {groups : List SourceGroup} {src : Sources before groups}
    {e : SourceEntry} (mem : e ∈ src.entries) :
    src.environment.find? (indexNames.constant e.index) = some e.record := by
  have name : e.record.name = indexNames.constant e.index := by cases e <;> rfl
  rw [← name]
  exact find_viewRecord (source_names_nodup src) (List.mem_map_of_mem mem)

theorem StageLayout.of_certificate {before after : Context} {groups : List SourceGroup}
    {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness} {roles : Roles}
    {annotations : Nat → Option Nat}
    (cert : RelaxedCertificate roles annotations groups before p src w after) :
    StageLayout before p := by
  have nd : (p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index)).Nodup := by
    simpa only [PublicBlock.constants, List.map_append, List.map_map, Function.comp_def] using cert.fresh.1
  obtain ⟨original, _, apart⟩ := List.nodup_append.mp nd
  exact ⟨fun x mem => (cert.fresh.2 x mem).2, original, fun a ha e he same =>
    apart _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem ha) same.symm⟩

theorem sourceRecord_type {before : Context} {groups : List SourceGroup} {src : Sources before groups}
    {e : SourceEntry} (mem : e ∈ src.entries) :
    ViewType src.environment e.index e.arity e.type := by
  refine ⟨e.record, find_sourceRecord mem, ?_, ?_⟩
  · cases e <;> simp [SourceEntry.record, SourceEntry.value, SourceEntry.arity, formals,
      ConLeche.ConstantInfo.toConstantVal]
  · cases e <;> rfl

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {r : Frame}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}

private theorem typedView {env : ConLeche.Env} {x : Constant} {n : Nat}
    (unique : (env.consts.map (·.name)).Nodup)
    (mem : typedEntry (formals n) x ∈ env.consts) : ViewType env x.index n x.type := by
  exact ⟨_, find_viewRecord unique mem, by simp [typedEntry, formals, ConLeche.ConstantInfo.toConstantVal], rfl⟩

theorem blkFormer_of_live (live : Active params events blkFormer r)
    (tables : BlockTables events d traces (cell r.cur 83) (cell r.cur 90) p w)
    (unique : ((formerView src p).consts.map (·.name)).Nodup) :
    ViewType (formerView src p) (d.slot (cell r.cur 144)) (cell r.cur 132).val
      (readExpr d traces (cell r.cur 178)) := by
  have hdr := tables.header (live.request (bus := 222)
    (message := [c 83, c 90, c 135, c 132, c 117, c 99, c 96, c 120, c 102, c 126, c 105, c 114, c 123,
      c 129, c 138, c 168, c 93, c 141]) (by decide))
  obtain ⟨m, hm, slot, _, _, ty⟩ := tables.members (live.request (bus := 226)
    (message := [c 83, c 90, c 175, c 144, c 111, c 108, c 178, c 187]) (by decide))
  simp only [total] at hdr hm slot ty
  rw [← hdr.1, ← slot, ← ty]
  apply typedView unique
  unfold formerView extendView
  apply List.mem_append_right
  apply List.mem_map_of_mem
  simp only [List.mem_map, Block.formers]
  exact ⟨⟨m.former, .former (cell r.cur 175).val, p.original.numUniverses⟩,
    ⟨(m, _), List.mk_mem_zipIdx_iff_getElem?.mpr hm, rfl⟩, rfl⟩

private theorem blkCtorHeader {m : LevelNorm.Member}
    (hdr : m.selector = 78) (same : m.reads = blkCtor.reads) (live : Active params events m r)
    (tables : BlockTables events d traces (cell r.cur 83) (cell r.cur 90) p w) :
    p.original.numUniverses = (cell r.cur 132).val ∧ p.original.numParams = (cell r.cur 117).val ∧
    ∃ m ctor, p.original.members[(cell r.cur 175).val]? = some m ∧
      m.ctors[(cell r.cur 96).val]? = some ctor ∧ ctor.index = d.slot (cell r.cur 144) ∧
      ctor.numFields = (cell r.cur 111).val ∧ ctor.type = readExpr d traces (cell r.cur 178) := by
  have header := tables.header (live.request (bus := 222)
    (message := [c 83, c 90, c 135, c 132, c 117, c 102, c 99, c 120, c 105, c 126, c 108, c 114, c 123,
      c 129, c 138, c 168, c 93, c 141]) (by rw [hdr, same]; decide))
  have ctor := tables.constructors (live.request (bus := 227)
    (message := [c 83, c 90, c 175, c 96, c 144, c 111, c 178, c 187]) (by rw [hdr, same]; decide))
  exact ⟨header.1, header.2.1, ctor⟩

theorem blkCtor_of_live (live : Active params events blkCtor r)
    (tables : BlockTables events d traces (cell r.cur 83) (cell r.cur 90) p w)
    (unique : ((ctorView src p).consts.map (·.name)).Nodup) :
    ViewType (ctorView src p) (d.slot (cell r.cur 144)) (cell r.cur 132).val
      (readExpr d traces (cell r.cur 178)) := by
  obtain ⟨arity, _, m, ctor, hm, hc, slot, _, ty⟩ := blkCtorHeader rfl rfl live tables
  rw [← arity, ← slot, ← ty]
  apply typedView unique
  unfold ctorView extendView
  apply List.mem_append_right
  apply List.mem_map_of_mem
  rw [List.map_append]
  exact List.mem_append_right _ (List.mem_map_of_mem (ctor_constructors hm hc))

private theorem recursorFormals_length (b : Block) :
    (recursorFormals b).length = b.numUniverses + b.large.toNat := by
  cases h : b.large <;> simp [recursorFormals, h, formals]

theorem genRec_of_live (live : Active params events genRec r)
    (tables : BlockTables events d traces (cell r.cur 83) (cell r.cur 93) p w)
    (unique : ((introView src p w 3).consts.map (·.name)).Nodup) :
    ViewType (introView src p w 3) (d.slot (cell r.cur 159))
      (cell r.cur 111 + cell r.cur 144).val (readExpr d traces (cell r.cur 96)) := by
  have hdr := tables.header (live.request (bus := 222)
    (message := [c 83, c 93, c 147, c 144, c 126, c 111, c 108, c 129, c 114, c 138, c 117, c 123,
      c 135, c 141, c 153, c 183, c 105, c 156]) (by decide))
  obtain ⟨rec, hr, name, ps, gty⟩ := tables.recursors (live.request (bus := 228)
    (message := [c 83, c 93, c 150, c 159, c 120, c 190, c 132, c 193, c 90, c 96]) (by decide))
  simp only [total] at hdr hr name gty
  let cv := { rec.cvR with type := encode (recursorFormals p.original) (readExpr d traces (cell r.cur 96)) }
  have inZip : ((shape p w.sort).recs.zip w.gtys)[(cell r.cur 150).val]? =
      some (rec, encode (recursorFormals p.original) (readExpr d traces (cell r.cur 96))) := by
    exact List.getElem?_zip_eq_some.mpr ⟨hr, gty⟩
  have mem : ConLeche.ConstantInfo.thmInfo cv ∈ (introView src p w 3).consts := by
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? inZip))
  have hit := find_viewRecord unique mem
  change (introView src p w 3).find? rec.cvR.name = _ at hit
  rw [name] at hit
  have nu := live.natBound (col := 144) (by decide)
  have large := live.natBound (col := 111) (by decide)
  have sum : (cell r.cur 111 + cell r.cur 144).val =
      p.original.numUniverses + p.original.large.toNat := by
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : (cell r.cur 111).val + (cell r.cur 144).val < 2013265921)]
    omega
  exact ⟨_, hit, by simpa [cv, ConLeche.ConstantInfo.toConstantVal, ps, recursorFormals_length] using sum.symm,
    by simp [cv, ConLeche.ConstantInfo.toConstantVal, ps]⟩

/-- Constructor information in the installed environment, where both
source and original-block constructors are visible with their roles. -/
def FCtor (env : ConLeche.Env) (i u np nf : Nat) (raw : VLean.Expr) : Prop :=
  ∃ cv parent, env.find? (indexNames.constant i) = some (.ctorInfo cv np nf parent) ∧
    cv.levelParams.length = u ∧ cv.type = encode cv.levelParams raw

theorem fCtor_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    {b first i u ty np nf : F} {env : ConLeche.Env}
    (history : Prefix key params pvs traces events d before first.val)
    {roots : J0.Digest → SourceGroup} {ctors : Nat → List Constant}
    (source : SourceTables events d before roots groups ctors) (data : SourceData events d before)
    (owner : Slot.checkOwner key = true)
    (tables : BlockTables events d traces b first p w)
    (installed : TermAdmission.StoredNested indexNames env p)
    (keeps : TermAdmission.Keeps src.environment env)
    (complete : ∀ g m ctor j, SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
      (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries)
    (sent : ((245, [b, first, i, u, ty, np, nf]), (1 : F)) ∈ events) :
    FCtor env (d.slot i) u.val np.val nf.val (readExpr d traces ty) := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus245) (by simp [buses]) (by decide) sent
  simp only [bus245, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    simp only [srcCtorFCtor, blkCtorFCtor, srcCtor, blkCtor, member,
      List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
  · have liveSource : Active params events srcCtor r := ⟨live.live, live.zero, live.send, live.bound⟩
    obtain ⟨g, m, ctor, j, entry, paramsEq, _⟩ := srcCtor_of_live store liveSource history source data owner
    have lookup := keeps _ _ (find_sourceRecord (complete g m ctor j entry))
    obtain ⟨_, slot, arity, type⟩ := entry
    change ctor.index = _ at slot
    change g.numUniverses = _ at arity
    change ctor.type = _ at type
    change env.find? (indexNames.constant ctor.index) = some (.ctorInfo _ g.numParams _ _) at lookup
    rw [slot, paramsEq] at lookup
    exact ⟨_, _, lookup, by simpa [SourceEntry.value, SourceEntry.arity, formals] using arity,
      by simp [SourceEntry.value, SourceEntry.type, type]⟩
  · obtain ⟨arity, paramsEq, m, ctor, hm, hc, slot, fields, type⟩ := blkCtorHeader (m := blkCtorFCtor) rfl rfl live tables
    obtain ⟨cv, np, nf, parent, lookup, _, len, ty, _, cp, cf, _⟩ := installed.constructors _ _ _ _ hm hc
    rw [slot, cp, cf, fields, paramsEq] at lookup
    exact ⟨cv, parent, lookup, len.trans arity, by simpa [type, encode] using ty⟩

end VLean.K.Nested.View
