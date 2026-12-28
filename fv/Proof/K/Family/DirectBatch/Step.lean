import Proof.K.Family.DirectBatch.Reads
import Proof.K.Nested.Formation.Names.Reading

/-! The family step of a direct block in an admission history. The block is
decoded by the batch's own reader, at the key of an `adm-direct` or
`adm-direct-prop` row or of any request for its header. -/

set_option autoImplicit false
namespace VLean.K.Family.DirectBatch
open Swirl Core Core.Families Core.Admission
open Constructors (Item Decoded Direct slots digests AppendsRec)
open J0.Encoding (logOf)
open EndToEnd.Encoder (ReadsName nameAt)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}

/-- A direct block of a batch, decoded at the key `K`. The last rank is `q`
and the first rank of its span is `first`. -/
structure DirectBlock (b : History.Batch key params log) (ids : History.Assignment) (K : Constructors.Key)
    (q first : F) where
  (nu ty recTy rules kFlag flag : F)
  (name recName : List F)
  large : Bool
  level : Level
  items : List Item
  decoded : Decoded params b.w.traces b.events (b.localReader ids) K q first nu ty recTy rules kFlag flag
    name recName large level items

variable {b : History.Batch key params log} {ids : History.Assignment} {K : Constructors.Key} {q first : F}

namespace DirectBlock

/-- The block of the family rules. `nameOf` reads the name digests. -/
noncomputable def block (x : DirectBlock b ids K q first) (nameOf : List F → ConLeche.Name) : Block :=
  Constructors.block (b.localReader ids) b.w.traces nameOf K x.nu x.ty x.recTy x.name x.recName x.large
    (x.kFlag == 1) x.items

end DirectBlock

theorem Checks.setting (checks : Checks key) (layout : History.Layout key)
    (setup : History.Setup params log) (b : History.Batch key params log) (ids : History.Assignment) :
    Constructors.Setting key params b.w.publicValues b.w.heights b.w.traces b.events (b.localReader ids) :=
  checks.constructors.setting b.evaluated (b.store ids layout setup)

/-- Any request on bus 52 has a direct block. -/
theorem block_of_request (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (ids : History.Assignment) {chain : List F}
    (sent : ((52, K.fields ++ [q, first] ++ chain), (1 : F)) ∈ b.events) :
    Nonempty (DirectBlock b ids K q first) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    Constructors.decoded_of_request (checks.setting layout setup b ids) sent
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h⟩⟩

/-- The key of an active header row. The two rows keep the major premise in
different columns. -/
def rowKey (r : Frame) (major : Nat) (prop : F) : Constructors.Key :=
  ⟨cell r.cur 8, cell r.cur 48, cell r.cur 32, cell r.cur 42, cell r.cur 72, cell r.cur major, prop⟩

/-- The block of an active `adm-direct` row. -/
theorem block_of_direct (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (ids : History.Assignment) {r : Frame}
    (live : Judgment.Normal.Active params b.events Constructors.admDirect r) :
    Nonempty (DirectBlock b ids (rowKey r 121 0) (cell r.cur 97) (cell r.cur 39)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    Constructors.decoded_of_direct (checks.setting layout setup b ids) live
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h⟩⟩

/-- The block of an active `adm-direct-prop` row. -/
theorem block_of_prop (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (ids : History.Assignment) {r : Frame}
    (live : Judgment.Normal.Active params b.events Constructors.admProp r) :
    Nonempty (DirectBlock b ids (rowKey r 123 1) (cell r.cur 97) (cell r.cur 39)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    Constructors.decoded_of_prop (checks.setting layout setup b ids) live
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h⟩⟩

/-! ### Names -/

/-- The compression of the header row hashes the string `rec` under the name
of the former. -/
theorem suffixed_of_appends (setup : History.Setup params log) (b : History.Batch key params log)
    {name out : List F} (h : AppendsRec params b.events name out) :
    Nested.Formation.Names.Suffixed log name "rec" out := by
  obtain ⟨_, replay⟩ := setup.replay
  have header := (Direct.headers_of_replay replay).recName
  obtain ⟨long, wide, sent⟩ := h
  have call := b.logged (ExportCore.paramDigest params 192) name _ (by simp [ExportCore.paramDigest]) long
    (by simp [ExportCore.paramDigest, wide]) sent
  have feed : List.zipWith (· + ·) (List.zipWith (· + ·) (ExportCore.paramDigest params 193) out)
      (ExportCore.paramDigest params 192) = out := by
    apply List.ext_getElem (by simp [ExportCore.paramDigest, wide])
    intro i hi _
    have bound : i < 8 := by simpa [ExportCore.paramDigest, wide] using hi
    have neg : cell params (193 + 2 * i) = -cell params (192 + 2 * i) := by
      have := header.negated i bound
      rwa [show 16 * 12 + (2 * i + 1) = 193 + 2 * i by omega] at this
    simp only [List.getElem_zipWith, ExportCore.paramDigest, List.getElem_map, List.getElem_range, neg]
    grind
  rw [feed] at call
  exact .step header.call (.step call .done)

/-- With the name reader of the log, the recursor is the former's name with
`rec` appended, if the former's digest denotes a name. -/
theorem DirectBlock.suffix (setup : History.Setup params log) (x : DirectBlock b ids K q first)
    (denotes : ∃ n, ReadsName log x.name n) :
    nameAt log x.recName = .str (nameAt log x.name) "rec" :=
  Nested.Formation.Names.nameAt_extends setup.good denotes (by decide)
    (suffixed_of_appends setup b x.decoded.suffix)

/-! ### The step -/

/-- **The family step in a history.** The decoded block extends every history
that its staged judgments are about, under the roles and the annotations of
that history. The premises outside the batch are

* `families` and `imports`, the identities of family slots and the comparisons
  of earlier batches;
* `named`, the names that the assignment gives to the reserved addresses;
* `label` and `suffix`, that the assignment names each slot of the block as its
  digest does, and that the recursor is named after the former;
* `early` and `below`, the judgments below the first rank of the span in the
  context before the block and those below its last rank in the context with
  its types. -/
theorem DirectBlock.familyStep (x : DirectBlock b ids K q first) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Checks key) (families : b.FamilyIds)
    (imports : Fields.ImportedLeq params b.w.traces b.events) (named : EndToEnd.Pins.Named params ids)
    {ds : List Declaration} {Γ : Context} (ok : History.Admitted ids log ds Γ)
    {nameOf : List F → ConLeche.Name}
    (label : ∀ e ∈ (x.block nameOf).entries, ids.name e.constant.index = e.constant.name)
    (suffix : nameOf x.recName = .str (nameOf x.name) "rec") :
    let roles := Reserved.roles (canonical ds)
    let staged := withColumns Γ (x.block nameOf) roles
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) staged first.val →
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
      (withTypes staged (x.block nameOf) roles (x.block nameOf).entries) q.val →
    FamilyStep roles (Reserved.annotations (canonical ds)) Γ (x.block nameOf)
      (published roles Γ (x.block nameOf)) := by
  intro roles staged early below
  have facts := b.store ids layout setup
  have set := checks.setting layout setup b ids
  have indices : ((x.block nameOf).entries.map (·.constant.index)).Nodup := by
    have nodup := (Constructors.slots_nodup set checks.constructors.names x.decoded.header
      x.decoded.whole).map (b.local_injective ids layout setup checks.identities families)
    rw [block, Constructors.entries_map (·.index)]
    simpa [slots, Constructors.constant, Function.comp_def] using nodup
  have names : ((x.block nameOf).entries.map (·.constant.name)).Nodup := by
    rw [← List.map_congr_left label]
    simpa [Function.comp_def] using indices.map ids.labels
  have types := Constructors.types_closed (nameOf := nameOf) set checks.constructors.slots
    x.decoded.header x.decoded.whole (x.kFlag == 1)
  have member := direct_congr (fun _ typed => pinned_agrees named ok (columns_typed typed))
    (x.decoded.direct checks.constructors b.evaluated facts
      (fieldReads b ids layout setup checks families imports) (nameOf := nameOf) early below)
  rcases member with ⟨_, family⟩ | ⟨_, family⟩
  · exact .direct _ family indices names suffix types
  · exact .directRecursive _ family indices names suffix types

end VLean.K.Family.DirectBatch
