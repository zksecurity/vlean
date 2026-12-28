import Proof.K.Nested.View.Block

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {src : Sources before groups}

/-- Turn the selected former entry and its checked arrays into an exact
lookup of the `indInfo` record. The materialization premise concerns only
the record reconstructed from the unit request. -/
theorem sourceInd_lookup {i u ty np ni all cs : F}
    (decoded : SourceInd d traces before groups i u ty np ni all cs)
    (materialized : ∀ g m, SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
      (.former g m) → g.numParams = np.val → m.numIndices = ni.val →
      Arrays.readArray d traces all = g.members.map (fun x => .const x.former.index []) →
      Arrays.readArray d traces cs = m.ctors.map (fun x => .const x.index []) →
      (SourceEntry.former g m).record ∈ src.environment.consts) :
    ∃ caps, src.environment.find? (indexNames.constant (d.slot i)) =
      some (.indInfo ⟨indexNames.constant (d.slot i), formals u.val,
        encode (formals u.val) (readExpr d traces ty)⟩ caps) ∧
      caps.nparams = np.val ∧ caps.nIdx = ni.val ∧
      Arrays.readArray d traces all =
        caps.all.map (fun name => .const (match name with | .num .anonymous j => j | _ => 0) []) ∧
      Arrays.readArray d traces cs =
        caps.ctors.map (fun name => .const (match name with | .num .anonymous j => j | _ => 0) []) := by
  obtain ⟨g, m, entry, npEq, niEq, allEq, csEq⟩ := decoded
  have exactRecord := find_viewRecord (source_names_nodup src)
    (materialized g m entry npEq niEq allEq csEq)
  have slot := entry.2.1
  have arity := entry.2.2.1
  have raw := entry.2.2.2
  let caps : ConLeche.IndCaps :=
    { all := g.members.map (fun x => indexNames.constant x.former.index)
      nparams := g.numParams
      nIdx := m.numIndices
      ctors := m.ctors.map (fun x => indexNames.constant x.index) }
  refine ⟨caps, ?_, npEq, niEq, ?_, ?_⟩
  · simpa only [SourceEntry.record, SourceEntry.value, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
      slot, arity, raw, caps] using exactRecord
  · simpa [List.map_map, Function.comp_def, indexNames, caps] using allEq
  · simpa [List.map_map, Function.comp_def, indexNames, caps] using csEq

theorem sourceCtor_lookup {i u ty np nf parent : F}
    (decoded : SourceCtor d traces before groups i u ty np nf parent)
    (materialized : ∀ g m ctor j, SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
      (.ctor g m ctor j nf.val) → g.numParams = np.val → m.former.index = d.slot parent →
      (SourceEntry.ctor g m ctor j nf.val).record ∈ src.environment.consts) :
    src.environment.find? (indexNames.constant (d.slot i)) =
      some (.ctorInfo ⟨indexNames.constant (d.slot i), formals u.val,
        encode (formals u.val) (readExpr d traces ty)⟩ np.val nf.val (indexNames.constant (d.slot parent))) := by
  obtain ⟨g, m, ctor, j, entry, paramsEq, parentEq⟩ := decoded
  have exactRecord := find_viewRecord (source_names_nodup src)
    (materialized g m ctor j entry paramsEq parentEq)
  have slot := entry.2.1
  have arity := entry.2.2.1
  have raw := entry.2.2.2
  simpa only [SourceEntry.record, SourceEntry.value, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
    slot, arity, raw, paramsEq, parentEq] using exactRecord

theorem sourceDefn_lookup {i u : Nat} {ty value : VLean.Expr}
    (decoded : SourceDefinition before groups i u ty value)
    (aliasMaterialized : ∀ target sort, u = 0 → ty = .sort sort → value = .const target [] →
      (SourceEntry.alias i target sort).valid before groups →
      (SourceEntry.alias i target sort).record ∈ src.environment.consts)
    (defnMaterialized : (SourceEntry.definition i u ty value).valid before groups →
      (SourceEntry.definition i u ty value).record ∈ src.environment.consts) :
    src.environment.find? (indexNames.constant i) =
      some (.defnInfo ⟨indexNames.constant i, formals u, encode (formals u) ty⟩
        (encode (formals u) value) .abbrev) := by
  rcases decoded with ⟨target, sort, rfl, rfl, rfl, valid⟩ | valid
  · exact find_viewRecord (source_names_nodup src) (aliasMaterialized target sort rfl rfl rfl valid)
  · exact find_viewRecord (source_names_nodup src) (defnMaterialized valid)

theorem stageHead_rawInert {stage : Context} {i : Nat} {family : Bool}
    {raw : VLean.Expr} {ps : List ConLeche.Name} {us : List Level} {args : List VLean.Expr}
    (h : StageHead stage i family) (spine : Spine raw (.const i us) args) :
    RawInert stage ps (encode ps raw) :=
  ⟨raw, rfl, h.inert spine⟩

end VLean.K.Nested.View
