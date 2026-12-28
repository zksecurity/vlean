import Proof.K.Family.Empty

/-! The empty rule in an admission history. The local reader of the batch
decodes the block, the shared assignment gives its slots and names, and the
extended history declares both exported entries. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Core.Admission ExportCore
open Core.Families (Block Entry FamilyStep published)
open Family.Empty (Checks IsRoute ReadsFormation staged block)
open TermAdmission (historyEntries typeInHistory)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Core.Families.Context}
  {route : Route} {a : Air} {r : Frame} {out : List Event} {name : Digest → ConLeche.Name}

/-- Fresh indices have new names, since the assignment is injective. -/
theorem Admitted.family_newNames (ok : Admitted ids log ds Γ) {b : Block}
    (label : ∀ e ∈ b.entries, ids.name e.constant.index = e.constant.name)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) : NewNames ds (.family b) := by
  intro c hc d hd old ho eq
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hc
  have listed : (old.1, old.2) ∈ historyEntries ds := List.mem_flatMap.mpr ⟨d, hd, ho⟩
  have same := ids.labels ((label e mem).trans (eq.trans (ok.recorded.named listed).symm))
  rw [← same] at listed
  obtain ⟨arity, ty, rank, has⟩ := (typeInHistory ok.reaches e.constant.index).mpr ⟨_, listed⟩
  exact fresh e mem arity ty rank has

/-- Record a block whose entries have addresses of their roles. -/
theorem Admitted.family_recorded (ok : Admitted ids log ds Γ) {b : Block}
    (label : ∀ e ∈ b.entries, ids.name e.constant.index = e.constant.name)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) b) :
    Point.Recorded log (Judgment.references log ids.slot) ids.name (.family b :: ds) := by
  constructor
  · intro i n mem
    rcases List.mem_append.mp (show (i, n) ∈ (Declaration.family b).constants ++ historyEntries ds
      from mem) with own | past
    · obtain ⟨e, he, eq⟩ := List.mem_map.mp own
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact label e he
    · exact ok.recorded.named past
  · intro d mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact bound
    · exact ok.recorded.bound earlier

namespace Batch
variable (b : Batch key params log)

/-- The block of the row, read with the batch's local reader. -/
noncomputable abbrev emptyBlock (ids : Assignment) (name : Digest → ConLeche.Name) (r : Frame) :
    Block := block (b.localReader ids) b.w.traces name r

/-- An active export row of the empty rule extends the history by its block.
The premises outside the row are the freshness of its two indices, the names
of the shared assignment, the policy on protected names, the history's own
invariant and the meaning of the `Check` request in the staged context. -/
theorem empty_admitted (checks : Checks key) (setup : Setup params log)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out b.events)
    (own : IsRoute route) (ok : Admitted ids log ds Γ)
    (fresh : ∀ e ∈ (b.emptyBlock ids name r).entries, Fresh Γ e.constant.index)
    (label : ∀ e ∈ (b.emptyBlock ids name r).entries, ids.name e.constant.index = e.constant.name)
    (named : name (rowDigest r 43) = .str (name (rowDigest r 16)) "rec")
    (authentic : ∀ e ∈ (b.emptyBlock ids name r).entries,
      e.constant.name ∈ Reserved.protectedNames →
        Reserved.blockMatches (canonical ds) (b.emptyBlock ids name r) = true)
    (keep : ids.keep (.family (b.emptyBlock ids name r) :: ds)
      (published (Reserved.roles (canonical ds)) Γ (b.emptyBlock ids name r)))
    (formation : ReadsFormation key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      (staged (Reserved.roles (canonical ds)) Γ (b.emptyBlock ids name r)) r) :
    Admitted ids log (.family (b.emptyBlock ids name r) :: ds)
      (published (Reserved.roles (canonical ds)) Γ (b.emptyBlock ids name r)) := by
  obtain ⟨_, replay⟩ := setup.replay
  have active := Family.Empty.active_of_row checks.row b.evaluated.bounds member provider own
  have hashes := Family.Empty.commitment_of_active replay setup.functional b.logged b.evaluated
    checks.privacy active
  exact ⟨.family ok.reaches fresh (ok.family_newNames label fresh) authentic
      (provider.empty_step checks b.evaluated member own replay setup.good setup.functional b.logged
        ids.distinct named formation),
    ok.family_recorded label (Family.Empty.bound_family b.evaluated active hashes), keep⟩

/-- Every slot record at either exported index has the arity and the type of
the corresponding entry, so the extended history declares it. This is the
row's part of `Batch.Members`. -/
theorem empty_declared (checks : Checks key)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out b.events)
    (own : IsRoute route) {kind arity ty : F} {rest : List F}
    (read : ((7, cell r.cur route.occurrence :: kind :: arity :: ty :: rest), (1 : F)) ∈ b.events) :
    GroupedExport.Declared (.family (b.emptyBlock ids name r) :: ds)
      (ids.slot (route.entry params r).address) arity.val
      (Expressions.readExpr (b.localReader ids) b.w.traces ty) := by
  have active := Family.Empty.active_of_row checks.row b.evaluated.bounds member provider own
  have slots := Family.Empty.slots_of_active active
  have agrees := Arrays.agrees b.evaluated checks.levels checks.arrays (b.localReader ids)
  have bound := (Family.Empty.major_read (name := name) (d := b.localReader ids) b.evaluated
    ⟨b.evaluated, checks.expressions, checks.arrays, agrees⟩ rfl checks.levels checks.levelParams
    active).2
  rcases Family.Empty.listed_iff.mp ⟨provider.listed, own⟩ with rfl | rfl
  · have same := Slot.PointNames.slot_agrees b.evaluated read slots.former
    obtain ⟨_, rfl, rfl, _⟩ : kind = cell r.cur 9 ∧ arity = cell r.cur 10 ∧ ty = cell r.cur 11 ∧ _ := by
      simpa only [L.cols, List.range', List.map_cons, List.cons.injEq] using same
    refine .family _ _ (List.mem_cons_self ..) (List.mem_cons_self ..) ?_ rfl rfl
    change ids.slot (Address.read b.w.traces (cell r.cur 8)) = _
    rw [Family.Empty.former_read b.evaluated active,
      (Family.Empty.route_address Family.Empty.formerRoute r).1 rfl]
    exact congrArg ids.slot (Family.Empty.former_address active).symm
  · have same := Slot.PointNames.slot_agrees b.evaluated read slots.recursor
    obtain ⟨_, rfl, rfl, _⟩ : kind = cell r.cur 36 ∧ arity = cell r.cur 37 ∧ ty = cell r.cur 38 ∧ _ := by
      simpa only [L.cols, List.range', List.map_cons, List.cons.injEq] using same
    refine .family _ _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
      (Family.Empty.recursor_arity active bound).symm rfl
    change ids.slot (Address.read b.w.traces (cell r.cur 35)) = _
    rw [Family.Empty.recursor_read b.evaluated active,
      (Family.Empty.route_address Family.Empty.recursorRoute r).2 rfl]
    exact congrArg ids.slot (Family.Empty.recursor_address active).symm

end Batch
end VLean.K.History

#print axioms VLean.K.History.Batch.empty_admitted
#print axioms VLean.K.History.Batch.empty_declared
