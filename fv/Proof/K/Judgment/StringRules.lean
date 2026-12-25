import Proof.K.Judgment.StringRules.DefEq
import Proof.K.Judgment.StringRules.Projection
import Proof.K.Judgment.StringRules.Iota
import Proof.K.Judgment.StringRules.Axioms
import Proof.K.Judgment.StringRules.Controls
import Proof.K.Judgment.Projection

/-! The four judgment registers of AIR 233, `group-string`: the DefEq
registers 121 and 122 of `defeq-string`, the Red register 168 of
`red-proj-string` and the Red register 251 of `red-iota-string`. Each
provider row is interpreted with the constructor of `VLean.Core` for its
rule, from the judgments at strictly smaller ranks.

`Group.red` and `Group.defeq` are the cases `route.air = 233` of
`Remaining.red` and `Remaining.defeq` in `Proof.K.Judgment.Induction`. This
module does not import the induction.

The helper members of the group, StringList and StringExpansion, and the
providers of Apps (AIR 226), FormerPositive (AIR 183), ParameterPairs (AIRs
181 and 182), PeelArgs (AIRs 192, 193 and 194) and IotaCertificate (AIRs
190 and 191) are interpreted from their own unit requests. `Group.of_rows`
lists what the group reads beyond the hypotheses of the judgment
induction.

`Group.of_masked` gives the same group in the environment that hides the
address of a string constant until its axiom set is known to be empty. The
pins stay hypotheses about the whole environment. AIR 233 reads the empty
axiom set of each constant that a rule introduces implicitly, so `Group.red`
and `Group.defeq` apply to the masked context without a change. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)

/-- What the four registers of the group read, with the ranked reads at
`limit`. -/
structure Group (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) (Γ : Context) (limit : Nat) : Prop where
  layouts : checkLayouts key = true
  routing : Routing key params pvs traces events
  reads : RankedReads key params pvs heights traces events d Γ limit
  spines : Spine.checkInventory key = true
  gets : Arrays.checkGet key = true
  concat : Stuck.checkConcat key = true
  tails : Projection.checkTail key = true
  predicates : Levels.Predicates.checkInventory key = true
  levelInst : Constants.ReadsLInstS d traces events
  declarations : Stuck.RankedDeclarations Γ d events limit
  universes : RedProj.ReadsUniverseCount Γ.2.toDeclarations d events
  rules : Iota.RankedRules Γ d traces events limit
  decl : Constants.ReadsConstType key params pvs traces events d Γ limit
  inst : Application.ReadsInst d traces events
  linst : Projection.checkLInst key = true
  levelEq : Arrays.Equality.checkInventory key = true
  norms : Equality.LevelNorms (d.reading traces) events

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {limit : Nat}

namespace Group

theorem inventory_of_layouts (layouts : checkLayouts key = true) : checkInventory key = true := by
  simp only [checkLayouts, Bool.and_eq_true] at layouts
  exact layouts.1.1.1.1.1

/-- The group from its interpreted reads, in any context. -/
private theorem of_reads (routing : Routing key params pvs traces events)
    (reads : RankedReads key params pvs heights traces events d Γ limit)
    (spines : Spine.checkInventory key = true) (get : Arrays.checkGet key = true)
    (concat : Stuck.checkConcat key = true)
    (declarationReads : Stuck.RankedDeclarations Γ d events limit)
    (universes : RedProj.ReadsUniverseCount Γ.2.toDeclarations d events)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (inst : Application.ReadsInst d traces events)
    (projection : Projection.checkInventory key = true)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (layouts : checkLayouts key = true) (tails : Projection.checkTail key = true)
    (predicates : Levels.Predicates.checkInventory key = true)
    (rules : Iota.RankedRules Γ d traces events limit) :
    Group key params pvs heights traces events d Γ limit :=
  ⟨layouts, routing, reads, spines, get, concat, tails, predicates, levelInst, declarationReads,
    universes, rules, declarations, inst, (Bool.and_eq_true_iff.mp projection).2, levelEq, norms⟩

/-- The group from the hypotheses of `below_of_rows`. The hypotheses up to
`norms` are hypotheses of that theorem. The others are new: the six layout
checks of this directory, the PiTail and level predicate layouts, the
literal reads, the pin of `Char` and the rule reads of the recursor row. The
declaration and rule reads are ranked at the limit of the other premises. -/
theorem of_rows (routing : Routing key params pvs traces events)
    (localStore : Application.Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (constants : Constants.checkInventory key = true)
    (literalReads : LiteralTyping.Reads params d Γ.1 traces events)
    (spines : Spine.checkInventory key = true) (get : Arrays.checkGet key = true)
    (concat : Stuck.checkConcat key = true)
    (declarationReads : Stuck.RankedDeclarations Γ d events limit)
    (universes : RedProj.ReadsUniverseCount Γ.2.toDeclarations d events)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (inst : Application.ReadsInst d traces events)
    (projection : Projection.checkInventory key = true)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (layouts : checkLayouts key = true) (tails : Projection.checkTail key = true)
    (predicates : Levels.Predicates.checkInventory key = true)
    (literals : ReadsLiterals d traces events) (char : ReadsCharPin params d Γ.1 events)
    (rules : Iota.RankedRules Γ d traces events limit) :
    Group key params pvs heights traces events d Γ limit :=
  of_reads routing (Reads.ranked ⟨localStore, levels, reader, arrays,
      (Bool.and_eq_true_iff.mp constants).2, literals,
      ⟨literalReads.strings, char, literalReads.types⟩⟩ (inventory_of_layouts layouts) limit)
    spines get concat declarationReads universes levelInst declarations inst projection levelEq
    norms layouts tails predicates rules

/-- The group in the masked context, at the hypotheses of `of_rows` in that
context. The literal reads and the pin of `Char` stay in the whole
environment. The two further layout checks are those of the axiom set reads
of the group and of the ConstType providers. No hypothesis on the signed
form of the empty digest is needed, since these rows compare the digest with
its positive limbs. -/
theorem of_masked {allow : Nat → Bool} (routing : Routing key params pvs traces events)
    (localStore : Application.Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (constants : Constants.checkInventory key = true)
    (literalReads : LiteralTyping.Reads params d Γ.1 traces events)
    (spines : Spine.checkInventory key = true) (get : Arrays.checkGet key = true)
    (concat : Stuck.checkConcat key = true)
    (declarationReads : Stuck.RankedDeclarations (masked Γ allow) d events limit)
    (universes : RedProj.ReadsUniverseCount (masked Γ allow).2.toDeclarations d events)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d (masked Γ allow)
      limit)
    (inst : Application.ReadsInst d traces events)
    (projection : Projection.checkInventory key = true)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (layouts : checkLayouts key = true) (tails : Projection.checkTail key = true)
    (predicates : Levels.Predicates.checkInventory key = true)
    (literals : ReadsLiterals d traces events) (char : ReadsCharPin params d Γ.1 events)
    (rules : Iota.RankedRules (masked Γ allow) d traces events limit)
    (axioms : checkAxioms key = true) (types : Slot.checkTypes key = true)
    (eligible : Eligible params events d allow limit) :
    Group key params pvs heights traces events d (masked Γ allow) limit :=
  of_reads routing (Reads.masked ⟨localStore, levels, reader, arrays,
      (Bool.and_eq_true_iff.mp constants).2, literals,
      ⟨literalReads.strings, char, literalReads.types⟩⟩ axioms types eligible)
    spines get concat declarationReads universes levelInst declarations inst projection levelEq
    norms layouts tails predicates rules

/-- The mask that allows every slot is no mask. `of_rows` therefore gives the
group in that context without the axiom set check. -/
theorem masked_all (Γ : Context) : masked Γ (fun _ => true) = Γ := rfl

variable (g : Group key params pvs heights traces events d Γ limit)
include g

/-- The six layout checks, one by one. -/
theorem checks : checkInventory key = true ∧ checkApps key = true ∧ checkFormer key = true ∧
    checkPairs key = true ∧ checkPeel key = true ∧ checkCertificate key = true := by
  have layouts := g.layouts
  simp only [checkLayouts, Bool.and_eq_true] at layouts
  obtain ⟨⟨⟨⟨⟨inventory, apps⟩, former⟩, pairs⟩, peel⟩, certificate⟩ := layouts
  exact ⟨inventory, apps, former, pairs, peel, certificate⟩

theorem inventory : checkInventory key = true := g.checks.1

theorem apps : checkApps key = true := g.checks.2.1

theorem former : checkFormer key = true := g.checks.2.2.1

/-- The certificate requests of the batch mean what the recursor row reads
from them. -/
theorem certificates : ReadsCertificate key params pvs traces events d Γ limit := by
  obtain ⟨_, _, _, pairs, peel, certificate⟩ := g.checks
  obtain ⟨_, routing, reads, spines, _, concat, _, _, _, _, _, _, decl, inst, linst, levelEq,
    norms⟩ := g
  exact readsCertificate certificate reads.store routing inst
    (Projection.readsLInst reads.store linst reads.levels reads.reader reads.arrays)
    (Spine.readsSpine reads.store spines) (Stuck.readsConcat reads.store concat) pairs peel
    levelEq reads.arrays norms reads.ranks decl

/-- The case `route.air = 233` of `Remaining.red`. The Red providers of the
group are the registers 168 and 251, and neither row sends a Stuck request. -/
theorem red {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F} (lt : rank.val < limit)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 233) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have inventory := g.inventory
  have apps := g.apps
  have former := g.former
  have certificates : ReadsCertificate key params pvs traces events d Γ limit := g.certificates
  obtain ⟨_, routing, reads, spines, gets, concat, tails, predicates, levelInst, declarations,
    universes, rules, decl, _, _, _, _⟩ := g
  rcases red_register provider selected with register | register
  · exact red_proj_string_row inventory routing (reads.mono lt.le) spines gets
      (declarations.mono lt.le) universes (decl.mono lt.le) provider selected register ih
  · exact red_iota_string_row inventory routing (reads.mono lt.le) spines concat apps former
      (Projection.readsPiTail reads.store tails) predicates levelInst
      (declarations.mono lt.le) (rules.mono lt.le) (decl.mono lt.le)
      (certificates.mono lt.le) provider selected register ih

/-- The case `route.air = 233` of `Remaining.defeq`, for both registers. -/
theorem defeq {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F} {mode : Bool} (lt : rank.val < limit)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, rank])
    (selected : route.air = 233) :
    DefEq Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) mode := by
  have inventory := g.inventory
  obtain ⟨_, routing, reads, _, _, _, _, _, _, _, _, _, decl, _, _, _, _⟩ := g
  exact defeq_string_row inventory routing (reads.mono lt.le) (decl.mono lt.le) provider selected ih

end Group

end VLean.K.Judgment.StringRules
