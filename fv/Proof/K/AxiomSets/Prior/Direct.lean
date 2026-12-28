import Proof.K.AxiomSets.Prior.Direct.Field

/-! The constants in the terms of a direct or an empty family. Each of them is
an entry of the block or a slot that ends before the block begins. The types
and the rules have fixed forms, which name only entries of the block and the
types of constructor fields. The rank of the check of a field gives the rest.

No premise concerns the admission of the block or the contents of a history. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl Core.Families Expressions
open CoreSoundness.Locality (Kept)
open History.Closure (MemberKept keptMono)
open History.Direct (Decoded nameEntry entries_named)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {b : History.Batch key params log} {ids : History.Assignment} {P : Nat → Prop}

namespace Prior

/-- A term with its references in `P` is kept. `Kept` ignores projection owners. -/
theorem kept_of_references {e : VLean.Expr} (h : TermAdmission.References P e) : Kept P e := by
  induction e <;> simp_all [TermAdmission.References, Kept]

/-- The type and the minor premise of a constructor. Only its own field request
is used, because the rank of that request is below the block. -/
private theorem form_kept {traces : List (Option Trace)} {events : List Event} {d : Decoders}
    {K : Family.Constructors.Key} {q first nu ty recTy : F} {name recName : List F} {large : Bool}
    {u : VLean.Level}
    (H : Family.Constructors.Header traces events d K q first nu ty recTy name recName large u)
    (former : P (d.slot K.former)) (shift : Judgment.Projection.ReadsLInst d traces events)
    (domains : ∀ {ctor domain rank : F}, ((54, [K.former, ctor, domain, rank]), (1 : F)) ∈ events →
      (-1 + first + rank * -1).val < 2 ^ 28 → Kept P (readExpr d traces domain))
    {n j : Nat} {x : Family.Constructors.Item} (slot : P (d.slot x.slot))
    (good : Family.Constructors.Good traces events d K q first nu recTy name recName large n j x) :
    Kept P (readExpr d traces x.ty) ∧ Kept P (readExpr d traces x.minor) := by
  have entry : Kept P (readExpr d traces x.entry) := good.entry ▸ slot
  have major : Kept P (readExpr d traces K.major) := H.major ▸ former
  rcases good.form with ⟨_, _, type, minor, _⟩ | ⟨_, _, type, minor, _⟩ |
    ⟨domain, shifted, _, _, _, type, ⟨_, sent, _, early⟩, ⟨_, inst, _⟩, minor, _⟩ <;> rw [type, minor]
  · exact ⟨former, trivial, entry⟩
  · exact ⟨⟨former, former⟩, major, ⟨trivial, trivial⟩, trivial, entry, trivial⟩
  · have field := domains sent early
    exact ⟨⟨field, former⟩, CoreSoundness.Locality.plainKept (shift inst) field, trivial, entry, trivial⟩

section Batch
variable (layout : History.Layout key) (setup : History.Setup params log)
  (checks : History.Batch.PackageChecks key)
include layout setup checks

/-- The member of a direct block. -/
private theorem direct_raw (scope : checkImportScope key = true) {K : Family.Constructors.Key}
    {q first : F} (x : Family.DirectBatch.DirectBlock b ids K q first)
    (old : ∀ i, Prior b ids first.val i → P i)
    (own : ∀ e ∈ (Decoded.direct x).raw.entries, P e.constant.index) :
    ∀ m ∈ (Decoded.direct x).raw.members, MemberKept P m := by
  have H := x.decoded.header
  have whole := x.decoded.whole
  have shift : Judgment.Projection.ReadsLInst (b.localReader ids) b.w.traces b.events :=
    checks.direct.direct.constructors.shift b.evaluated (b.store ids layout setup)
  change ∀ e ∈ (Family.Constructors.block ..).entries, _ at own
  rw [Family.Constructors.entries_eq] at own
  have former : P ((b.localReader ids).slot K.former) :=
    own _ (List.mem_append_left _ List.mem_cons_self)
  have recursor : P ((b.localReader ids).slot K.recursor) :=
    own _ (List.mem_append_right _ List.mem_cons_self)
  have form {y : Family.Constructors.Item} (mem : y ∈ x.items) :
      Kept P (readExpr (b.localReader ids) b.w.traces y.ty) ∧
        Kept P (readExpr (b.localReader ids) b.w.traces y.minor) := by
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
    refine form_kept H former shift (fun sent early => kept_of_references ?_) ?_ (whole.good j y found)
    · exact TermAdmission.references_mono old (field_references layout setup checks scope H.span sent early)
    · refine own _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨(Family.Constructors.constructor (b.localReader ids) b.w.traces (fun _ => .anonymous) y, j), ?_, rfl⟩)))
      exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [found])
  have major : Kept P (readExpr (b.localReader ids) b.w.traces K.major) := H.major ▸ former
  have type : Kept P (readExpr (b.localReader ids) b.w.traces x.recTy) := by
    rw [whole.type]
    refine ⟨⟨major, trivial⟩, DirectSupport.foldPi_kept ?_ ⟨major, trivial, trivial⟩⟩
    intro t mem
    obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
    exact (form inside).2
  intro m mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨?_, type, ?_⟩
  · change Kept P (readExpr _ _ x.ty)
    rw [H.sort]
    trivial
  · intro ctor mem
    obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp inside
    exact ⟨(form inside).1,
      DirectSupport.rule_kept H former recursor type (form inside).2 (whole.good j y found)⟩

omit layout setup in
/-- The member of an empty block. Its recursor type names the former only. -/
private theorem empty_raw (y : History.Batch.Package b) (own : Family.Empty.IsRoute y.route)
    (entries : ∀ e ∈ (Decoded.empty (ids := ids) y own).raw.entries, P e.constant.index) :
    ∀ m ∈ (Decoded.empty (ids := ids) y own).raw.members, MemberKept P m := by
  have active := Decoded.active checks.direct y own
  have empty := checks.direct.empty
  have store : Judgment.Application.Store key params b.w.publicValues _ b.w.traces b.events
      (b.localReader ids) :=
    ⟨b.evaluated, empty.expressions, empty.arrays,
      Arrays.agrees b.evaluated empty.levels empty.arrays (b.localReader ids)⟩
  change ∀ e ∈ (Family.Empty.block ..).entries, _ at entries
  rw [Family.Empty.entries_eq] at entries
  have former : P ((b.localReader ids).slot (cell y.frame.cur 8)) :=
    entries _ List.mem_cons_self
  intro m mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨?_, ?_, fun ctor none => absurd none List.not_mem_nil⟩
  · change Kept _ (readExpr _ _ (cell y.frame.cur 11))
    rw [Family.Empty.former_sort store active]
    trivial
  · change Kept _ (readExpr _ _ (cell y.frame.cur 38))
    rw [Family.Empty.recursor_shape (name := fun _ => .anonymous) b.evaluated store rfl rfl
      empty.levels empty.levelParams active]
    exact ⟨⟨former, trivial⟩, former, trivial, trivial⟩

end Batch
end Prior

/-- The terms of a direct or an empty family name only entries of the block and
slots that end before its first rank. -/
theorem direct_kept_first (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key) (scope : Prior.checkImportScope key = true)
    (s : Decoded b ids) :
    ∀ m ∈ s.block.members, MemberKept
      (fun i => Prior b ids s.first.val i ∨ ∃ e ∈ s.block.entries, e.constant.index = i) m := by
  have own : ∀ e ∈ s.raw.entries, ∃ e' ∈ s.block.entries, e'.constant.index = e.constant.index := by
    intro e mem
    refine ⟨nameEntry ids.name e, ?_, rfl⟩
    rw [Decoded.block, entries_named]
    exact List.mem_map_of_mem mem
  intro m mem
  obtain ⟨m, inside, rfl⟩ := List.mem_map.mp mem
  refine DirectSupport.MemberKept.named _ ?_
  cases s with
  | empty y route => exact Prior.empty_raw checks y route (fun e mem => .inr (own e mem)) m inside
  | direct x =>
    exact Prior.direct_raw layout setup checks scope x (fun _ => .inl) (fun e mem => .inr (own e mem)) m inside

/-- **References of a direct family.** Every type and every rule of a direct
or an empty family names only entries of the block and slots with a record of
smaller rank, or of rank zero for an import. This is the counterpart of
`point_references_prior`. The block may already be in the history. -/
theorem direct_kept (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key) (scope : Prior.checkImportScope key = true)
    (s : Decoded b ids) :
    let B := s.block
    let P i := Prior b ids s.last.val i ∨ ∃ e ∈ B.entries, e.constant.index = i
    ∀ m ∈ B.members, MemberKept P m := by
  intro B P m mem
  have le := (s.ranks layout checks.direct).2.1.le
  have kept := direct_kept_first layout setup checks scope s m mem
  have wider (i : Nat) : (Prior b ids s.first.val i ∨ ∃ e ∈ B.entries, e.constant.index = i) → P i :=
    Or.imp_left (·.mono le)
  exact ⟨keptMono wider kept.former, keptMono wider kept.recursor,
    fun ctor inside => (kept.ctors ctor inside).imp (keptMono wider) (keptMono wider)⟩

end VLean.K.AxiomSets
