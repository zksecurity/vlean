import Proof.K.History.Stage.Admissions

/-! The family step of a fresh ordinary block before its reserved names are
authenticated. The roles come from any reserved history that matches the
block, for instance the one that lists every assigned name. The annotations
are still those of the admitted history. The step types every constant that
the block mentions, which is what the authentication over the canonical
history needs. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission Core.Families
open Family

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {limit n : Nat}
  (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
  (checks : PackageChecks key) (retain : Retains key params ids log)
  (named : EndToEnd.Pins.Named params ids) (backed : Backing key params log b.events)
  (linked : EndToEnd.Recursors.Linked log ids)

include layout setup checks retain named backed linked

/-- **The provisional step of a sealed block.** -/
theorem staged_provisional (providers : Stage.SealTypes.checkInventory key = true)
    (front : b.Prefix ids ds Γ limit n) {i r es}
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Seal.group i r)
    (sealed : Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    (finish : (cell r.cur 90).val ≤ n)
    (fresh : ∀ e ∈ (b.familyBlock ids r es).entries, Fresh Γ e.constant.index)
    {h : Reserved.History}
    (auth : ∀ e ∈ (b.familyBlock ids r es).entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h (b.familyBlock ids r es) = true) :
    FamilyStep (Reserved.roles h) (Reserved.annotations (canonical ds)) Γ (b.familyBlock ids r es)
      (published (Reserved.roles h) Γ (b.familyBlock ids r es)) := by
  obtain ⟨_, replay⟩ := setup.replay
  have families : b.FamilyIds := b.familyIds layout setup checks.nested.identity.names checks.interfaces
  have header : EndToEnd.Recursors.StagedKey key :=
    ⟨checks.stagedHeader, checks.staged.assembly.seal_, checks.interfaces.inventory⟩
  apply b.family_step ids layout setup named front.valid sealed.rows
  apply Stage.replay front.valid.reaches (arity := b.counts ids) (ids := ids) (params := params)
    (log := log) (after := published (Reserved.roles h)
      (Stage.base Γ ids params log (b.counts ids)) (b.familyBlock ids r es))
  exact Assembly.family_step checks.staged.assembly layout.points.slots b.evaluated replay b.logged
    setup.good (backed.levels layout setup checks.staged.levels) (fun _ h => h)
    (b.local_injective ids layout setup checks.staged.ids families) row sealed
    (Assembly.annotated_of_pinned b ids setup _) (b.family_indices ids layout setup sealed.rows)
    (b.family_names ids layout setup sealed.rows)
    (b.staged_suffix ids layout setup header linked sealed)
    (b.staged_judgments layout setup checks retain named backed providers front row sealed finish
      fresh auth)

/-- **The provisional step of a direct block.** -/
theorem direct_provisional (front : b.Prefix ids ds Γ limit n)
    (s : Direct.Decoded b ids) (finish : s.last.val ≤ n)
    (fresh : ∀ e ∈ s.block.entries, Fresh Γ e.constant.index)
    {h : Reserved.History}
    (auth : ∀ e ∈ s.block.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h s.block = true) :
    FamilyStep (Reserved.roles h) (Reserved.annotations (canonical ds)) Γ s.block
      (published (Reserved.roles h) Γ s.block) :=
  s.familyStep layout setup checks.direct backed named
    (b.familyIds layout setup checks.nested.identity.names checks.interfaces) front.valid
    (EndToEnd.Recursors.Direct.suffix_of_links layout setup checks.direct checks.directHeader linked s)
    (b.direct_judgments layout setup checks retain named backed front s finish fresh auth)

end VLean.K.History.Batch
