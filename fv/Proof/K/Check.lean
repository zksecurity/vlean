import Proof.K.Family.Parent.Check
import Proof.K.Family.RecData.Check
import Proof.K.Family.DataFields.Check
import Proof.K.Family.RecFields.Check
import Proof.K.Family.RuleFields.Check
import Proof.K.Family.Relative.Check
import Proof.K.Family.Common.Check
import Proof.K.Family.MemberType.Check
import Proof.K.History.Evidence.RuleImport.Check
import Proof.K.Nested.Formation.SourceGroup.Check
import Proof.EndToEnd.Readback.Recursors.Direct.Check
import Proof.EndToEnd.Readback.Recursors.Staged.Check
import Proof.K.Slot.FamilyIds.Check
import Proof.K.History.Quotient.Check
import Proof.K.History.Stage.SealTypes.Check
import Proof.K.Slot.CtorPositions.Check
import Proof.K.Family.LevelExports.Layout
import Proof.K.Family.Seal.Check
import Proof.K.Family.Member.Check
import Proof.K.Family.Decoded.Check
import Proof.K.Family.Assembly.Check
import Proof.K.Family.DataRank.Check
import Proof.K.Family.Location.Check
import Proof.K.Family.Constructor.Check
import Proof.K.Nested.Formation.WalkTables.Check
import Proof.K.Family.Constructors.Check
import Proof.K.Family.Tele.Check
import Proof.K.Family.Recursive.Check
import Proof.K.Family.Visibility.Check
import Proof.K.Nested.Formation.Names.Check
import Proof.K.Nested.Formation.SelectionTables.Check
import Proof.K.Family.Fields.Check
import Proof.K.Family.Direct.Check
import Proof.K.Family.Empty.Check
import Proof.K.Nested.Walk.Check
import Proof.K.Nested.Publication.Check
import Proof.K.Nested.RootWalk.Check
import Proof.K.Nested.Gates.Check
import Proof.K.Nested.SealMembers.Check
import Proof.K.Nested.HeaderRest.Check
import Proof.K.Slot.QuotientNames
import Proof.K.Nested.Generator.Check
import Proof.K.Nested.Iota.Check
import Proof.K.Nested.Classes.Check
import Proof.K.Nested.Select.Check
import Proof.K.Nested.Recursor.Check
import Proof.K.Nested.Normal.Check
import Proof.K.Nested.Apart.Check
import Proof.K.Nested.Header.Check
import Proof.K.Nested.Typing.Check
import Proof.K.Slot.ImportArity
import Proof.K.Nested.Tables.Check
import Proof.K.Nested.Compare.Check
import Proof.K.RecItem.InventoryTest
import Proof.K.Privacy.Check
import Proof.K.Nested.View.Check
import Proof.K.Nested.Infer.Check
import Proof.K.Judgment.Grouped.Check
import Proof.K.Nested.Close.Check
import Proof.K.Judgment.NatProduct.Mutations
import Proof.K.Nested.Tele.Check
import Proof.K.Slot.PointNames.Import
import Proof.K.Nested.Occur.Check
import Proof.K.Nested.Lift.Check
import Proof.K.Judgment.StringRules.Controls
import Proof.K.Nested.Replace.Check
import Proof.K.Slot.Kind.Grouped.Check
import Proof.K.Nested.Leq.Check
import Proof.K.Slot.Kind.Import
import Proof.K.Judgment.NatLogic.Checks
import Proof.K.Judgment.NatWords
import Proof.K.History.Completed
import Proof.K.GroupedExport
import Proof.K.Judgment.Iota
import Proof.K.Judgment.Iota.Check
import Proof.K.Judgment.Arithmetic
import Proof.K.Judgment.Arithmetic.Check
import Proof.K.Nested.ArrayOps.Inventory
import Proof.K.Point.Quotient.Rows
import Proof.K.Judgment.StructureEq.Inventory
/- Differential check of the Lean decoder and frozen row evaluator against
direct production DAG evaluation. Run with `lake env lean --run Proof/K/Check.lean`. -/
import Proof.K.CandidateSlots
import Proof.K.Nested.Levels.Check
import Proof.K.Nested.Apps.Check
import Proof.K.Nested.Shift.Check
import Proof.K.Nested.Substitution.Check
import Proof.K.Point.Definition.Rows
import Proof.K.Point.Axiom.Rows
import Proof.K.Address
import Proof.K.Compression.Check
import Proof.K.ImportRouting
import Proof.K.Exports.Inventory
import Proof.K.ExportCore.SetupReplay
import Proof.K.Range.Check
import Proof.K.BlockExport.Check
import Proof.K.Point.Inventory
import Proof.K.Point.Export
import Proof.K.JudgmentRouting.Inventory
import Proof.K.Ranks
import Proof.K.Stores.Inventory
import Proof.K.Levels.Air
import Proof.K.Levels.Predicates
import Proof.K.LevelNorm.Inventory
import Proof.K.LevelMax
import Proof.K.Spans.Inventory
import Proof.K.Slot.Quotient
import Proof.K.Slot.ImportValue.Check
import Proof.K.Slot.RecChain
import Proof.K.Shape.Witness
import Proof.K.NatOp.Check
import Proof.K.Literals.Bounded.Layout
import Proof.K.Judgment.Conversion.Inventory
import Proof.K.Judgment.Normal.Consumer
import Proof.K.Judgment.Stuck.Concat
import Proof.K.Judgment.RedProj.Rows
import Proof.K.Judgment.NatAdd.Checks
import Proof.K.Judgment.Projection
import Proof.K.Slot.Staged.Inventory
import Proof.K.AxiomSets.Points
import Proof.K.AxiomSets.Direct.Check
import Proof.K.AxiomSets.Source.Check
import Proof.K.AxiomSets.Prior.Scope
import Proof.K.AxiomSets.Staged.Check
import Proof.K.AxiomSets.Nested.Check
import Proof.K.AxiomSets.Expression.Check
import Proof.K.AxiomSets.Expression.Checked
import Proof.K.AxiomSets.Union.Check
import Proof.K.Slot.PublicNames.Mutations
import Proof.K.Slot.Reserved
import Proof.K.Point.Addresses
import Proof.K.Judgment.LiteralTyping.Rows
import Proof.K.Judgment.LiteralTyping.Masked.Check
import Proof.K.LevelSubstitution.Rows
import Proof.K.Arrays.Get
import Proof.K.Judgment.Equality.Inventory
import Proof.K.Judgment.Application.Rows
import Proof.K.Judgment.CheckLet
import Proof.K.Judgment.Delta
import Proof.K.Literals.Layout
import Proof.K.Instantiation.Inventory
import Proof.K.Abstraction.Rows
import Proof.K.Spine.Rows
import Proof.K.Arrays.Equality
import Proof.K.Judgment.Binders.Rows
import Proof.K.Judgment.Constants.Rows
import Proof.K.LevelHash.Routing
import Proof.K.Slot.Inventory
import Proof.K.Slot.Sources
import Proof.K.Expressions.Air
import Proof.K.ClosedExpr.Hash
import Proof.K.ClosedExpr.Literal
import Proof.K.OpenExpr.Hash
import Proof.K.OpenExpr.Owner
import Proof.K.Judgment.CheckLeaves
import Proof.K.Judgment.Fact
import Proof.K.Judgment.InferCheck

set_option autoImplicit false
namespace VLean.K
open Swirl

private def word (checksum value : Nat) : Nat :=
  (48271 * checksum + value) % 2147483647

private def checksum (params : Array F) (shape : AirShape) (air : Air) : Option Nat := do
  let cur := (List.range shape.commonWidth).toArray.map (fun i => ofNat (i + 1))
  let next := (List.range shape.commonWidth).toArray.map (fun i => -ofNat (i + 2))
  let pv := (List.range shape.arity).toArray.map (fun i => ofNat (37 * i + 11))
  let mut acc := 0
  for (first, last) in [(true, false), (false, false), (false, true)] do
    let field := eval params ⟨cur, next, pv, first, last⟩
    acc := word acc air.zeros.length
    for root in air.zeros do
      acc := word acc (← field root).val
    acc := word acc air.interactions.length
    for interaction in air.interactions do
      acc := word acc interaction.bus
      acc := word acc interaction.weight
      acc := word acc (← field interaction.count).val
      acc := word acc interaction.message.length
      for root in interaction.message do
        acc := word acc (← field root).val
  return acc

private def checkCircuit (label : String) (key : OracleCircuit) (params : Array F) : IO Unit := do
  let expected := Generated.sampleChecksums.toArray
  unless expected.size == key.circuit.airs.length do
    throw (IO.userError "K checksum inventory mismatch")
  for air in key.circuit.airs do
    let some shape := key.circuit.shapes[air.id]?
      | throw (IO.userError s!"Missing K shape for AIR {air.id}")
    unless checksum params shape air == expected[air.id]? do
      throw (IO.userError s!"K evaluation differs from the Rust DAG at AIR {air.id}")
  IO.println s!"Matched {expected.size} K AIRs on three frames each ({label})"

private def instantiate (params : Array F) : Swirl.Expr → Option Swirl.Expr
  | .param i => return .lit (← params[i]?)
  | .add a b => return .add (← instantiate params a) (← instantiate params b)
  | .sub a b => return .sub (← instantiate params a) (← instantiate params b)
  | .mul a b => return .mul (← instantiate params a) (← instantiate params b)
  | .neg a => return .neg (← instantiate params a)
  | e => some e

private def instantiateAir (params : Array F) (air : Air) :
    Option (List Swirl.Expr × List Interaction) := do
  let zeros ← air.zeros.mapM (instantiate params)
  let interactions ← air.interactions.mapM fun x => do
    let message ← x.message.mapM (instantiate params)
    let count ← instantiate params x.count
    return { x with message := message, count := count }
  return (zeros, interactions)

/- Controls on the same fixture. The check fails once AIR 11 loses its
inactive-row constraint, a zero attribute, the high limb of a universe split
or its place in the key, and once a request count on AIR 203 is not a bit. -/
private def checkSlotMutations (key : OracleCircuit) : Bool :=
  let edit (id : Nat) (f : Air → Air) : OracleCircuit :=
    { key with circuit := { key.circuit with
        airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }
  !Slot.checkInventory (edit 11 fun a => { a with zeros := a.zeros.erase Slot.inactive }) &&
  !Slot.checkInventory (edit 11 fun a => { a with zeros := a.zeros.erase (.mul (.cur 0) (.cur 49)) }) &&
  !Slot.checkInventory (edit 11 fun a =>
    { a with interactions := a.interactions.modify 21 fun it => { it with bus := 0 } }) &&
  !Slot.checkInventory (edit 11 fun a => { a with id := 12 }) &&
  !Slot.checkInventory (edit 203 fun a =>
    { a with interactions := a.interactions.modify 3 fun it => { it with count := .cur 30 } })

/- Reject a missing rank branch, a detached import CORE, and damage to
either the ordinary or the grouped computation of a declaration. -/
private def checkSourceMutations (key : OracleCircuit) : Bool :=
  let redirect (id reg : Nat) : OracleCircuit :=
    { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a =>
      if a.id == id then { a with
        interactions := a.interactions.modify reg fun it => { it with bus := 0 } }
      else a } }
  !AxiomSets.checkPointUnions (redirect 201 28) &&
  !AxiomSets.checkPointUnions (redirect 202 37) &&
  !AxiomSets.checkPointUnions (redirect 203 34) &&
  !AxiomSets.checkPointUnions (redirect 203 36) &&
  !AxiomSets.checkPointUnions (redirect 204 39) &&
  !Slot.checkOwner (redirect 11 37) && !Slot.checkOwner (redirect 11 41) &&
  !Slot.checkSources (redirect 50 10) && !Slot.checkSources (redirect 211 231) &&
  !Slot.checkSources (redirect 203 38) && !Slot.checkSources (redirect 242 1902) &&
  !Slot.checkTypes (redirect 213 258) && !Slot.checkTypes (redirect 220 96) &&
  !Slot.Kind.checkImports (redirect 52 0) && !Slot.Kind.checkImports (redirect 211 248) &&
  !Slot.checkImportTypes (redirect 50 14) && !Slot.checkImportTypes (redirect 211 235) &&
  !Slot.Interface.checkInventory (redirect 51 8) &&
  !Slot.RecChain.checkInventory (redirect 7 2)

def checkConcrete : IO Unit := do
  Compression.checkConcrete
  let some key := Generated.decodeCircuitChecked (fun _ => #[])
    | throw (IO.userError "K DAG decoding failed")
  let some candidate := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K candidate slot decoding failed")
  Range.checkConcrete candidate
  unless importsAirMatches candidate do
    throw (IO.userError "K candidate AIR 2 differs from the imports proof")
  unless importRoutingMatches candidate do
    throw (IO.userError "K import routing count check failed")
  unless Exports.checkInventory candidate do
    throw (IO.userError "K export AIR inventory changed")
  IO.println "Matched AIRs 2–5 and every local ExportTree participant in the K candidate key"
  unless ExportCore.checkInventory candidate do
    throw (IO.userError "K ExportCore or JudgmentExport inventory changed")
  for route in ExportCore.routes do
    let some air := candidate.circuit.airs[route.air]?
      | throw (IO.userError s!"Missing K provider AIR {route.air}")
    unless decide (air.interactions[route.register]? = some route.provider) do
      throw (IO.userError s!"Missing K provider at AIR {route.air}, register {route.register}")
  unless ExportCore.checkSetupLayout do
    throw (IO.userError "K CORE setup layout changed")
  IO.println s!"Matched {ExportCore.routes.length} local provider registers and all export-core bus interactions in the checked K candidate key"
  IO.println "Matched the CORE header and all twelve quotient CORE edges in the generated setup DAG"
  ExportCore.checkBlockAddressesConcrete
  unless Point.checkInventory candidate && Point.checkTermReads candidate &&
      Point.checkAddresses candidate &&
      Point.Definition.checkInventory candidate && Point.Axiom.checkInventory candidate do
    throw (IO.userError "K point admission register or constraint mismatch")
  IO.println "Matched theorem admission requests and point address and interface registers"
  unless JudgmentRouting.checkInventory candidate do
    throw (IO.userError "K Check, Infer, Red or DefEq bus inventory changed")
  IO.println s!"Matched {JudgmentRouting.routes.length} K typing and conversion providers"
  unless Ranks.checkAdmissionInventory candidate && Ranks.checkProviderInventory candidate do
    throw (IO.userError "K theorem admission or judgment rank constraints changed")
  IO.println "Matched AIR 203 rank comparisons and every Check, Infer, Red and DefEq provider bound"
  unless Stores.checkInventory candidate do
    throw (IO.userError "K expression or level store inventory changed")
  IO.println "Matched eight K store providers and all requester counts on buses 3 through 7"
  unless Levels.checkAir candidate && Arrays.checkInventory candidate && Arrays.checkGet candidate do
    throw (IO.userError "K level or array store layout changed")
  IO.println "Matched the level and array stores and all Get and LGet providers"
  unless Levels.Predicates.checkInventory candidate do
    throw (IO.userError "K zero or positivity provider layout changed")
  IO.println "Matched seven level zero and positivity providers on buses 16 and 17"
  unless LevelNorm.checkInventory candidate && LevelNorm.checkMutations candidate &&
      LevelSubstitution.checkInventory candidate && LevelMax.checkInventory candidate do
    throw (IO.userError "K level normalization or substitution checks failed")
  IO.println "Matched max, imax, normalization and substitution providers and rejected 30 invalid key variants"
  unless Address.checkInventory candidate do
    throw (IO.userError "K address provider does not bind to its slot")
  IO.println "Matched K address providers with slot requests and all eight limb equalities"
  unless Slot.checkInventory candidate && Slot.checkOwner candidate && checkSlotMutations candidate do
    throw (IO.userError "K slot checks or mutation controls failed")
  IO.println "Matched AIR 11 slot constraints and owner requests and rejected five invalid key variants"
  Slot.ImportValue.checkConcrete candidate
  NatOp.checkConcrete candidate
  Privacy.checkConcrete candidate
  RecItem.checkConcrete candidate
  Judgment.NatAdd.checkConcrete candidate
  Judgment.NatLogic.checkConcrete candidate
  Judgment.Grouped.checkConcrete candidate
  unless Judgment.NatProduct.checkInventory candidate && Judgment.NatProduct.checkMutations candidate do
    throw (IO.userError "K natural product or power layouts or mutation controls failed")
  unless Judgment.NatWords.checkInventory candidate do
    throw (IO.userError "K NatWords routing or literal size layout changed")
  Judgment.Quotient.checkConcrete candidate
  Nested.Levels.checkConcrete candidate
  Nested.Apps.checkConcrete candidate
  Nested.Replace.checkConcrete candidate
  Nested.Occur.checkConcrete candidate
  Nested.Lift.checkConcrete candidate
  Nested.Tele.checkConcrete candidate
  Nested.Close.checkConcrete candidate
  Nested.View.checkConcrete candidate
  Nested.Infer.checkConcrete candidate
  Nested.Compare.checkConcrete candidate
  Nested.Tables.checkConcrete candidate
  Nested.Typing.checkConcrete candidate
  Nested.Apart.checkConcrete candidate
  Nested.Header.checkConcrete candidate
  Family.Direct.checkConcrete candidate Generated.concreteParams
  Family.Fields.checkConcrete candidate Generated.concreteParams
  Family.Constructors.checkConcrete candidate
  Family.Tele.checkConcrete candidate
  Family.Recursive.checkConcrete candidate Generated.concreteParams
  Family.Visibility.checkConcrete candidate Generated.concreteParams
  Family.Seal.checkConcrete candidate
  Family.Member.checkConcrete candidate
  Family.Decoded.checkConcrete candidate
  Family.Assembly.checkConcrete candidate
  Family.DataRank.checkConcrete candidate
  Family.Parent.checkConcrete candidate
  Family.RecData.checkConcrete candidate
  Family.DataFields.checkConcrete candidate
  Family.RecFields.checkConcrete candidate
  Family.RuleFields.checkConcrete candidate
  Family.Relative.checkConcrete candidate
  Family.Common.checkConcrete candidate
  Family.MemberType.checkConcrete candidate
  History.RuleImport.checkConcrete candidate
  Nested.Formation.SourceGroup.checkConcrete candidate
  EndToEnd.Recursors.Direct.checkConcrete candidate Generated.concreteParams
  EndToEnd.Recursors.checkConcrete candidate
  History.Quotient.checkConcrete candidate
  History.Stage.SealTypes.checkConcrete candidate
  Slot.CtorPositions.checkConcrete candidate
  Slot.FamilyIds.checkConcrete candidate
  Family.Location.checkConcrete candidate
  Family.Constructor.checkConcrete candidate Generated.concreteParams
  unless Family.LevelExports.checkAll candidate do
    throw (IO.userError "K comparison export inventory mismatch")
  Nested.Formation.Names.checkConcrete candidate
  Nested.Formation.SelectionTables.checkConcrete candidate
  Nested.Formation.WalkTables.checkConcrete candidate
  Family.Empty.checkConcrete candidate Generated.concreteParams
  Nested.Walk.checkConcrete candidate
  Nested.Publication.checkConcrete candidate
  Nested.RootWalk.checkConcrete candidate
  Nested.Gates.checkConcrete candidate
  Nested.SealMembers.checkConcrete candidate
  Nested.HeaderRest.checkConcrete candidate
  Nested.Generator.checkConcrete candidate
  Nested.Iota.checkConcrete candidate
  Nested.Classes.checkConcrete candidate
  Nested.Normal.checkConcrete candidate
  Nested.Select.checkConcrete candidate
  Nested.Recursor.checkConcrete candidate
  Nested.Shift.checkConcrete candidate
  Nested.Substitution.checkConcrete candidate
  Nested.Leq.checkConcrete candidate
  Slot.Kind.checkGroupedCandidate candidate
  unless Slot.PointNames.checkImports candidate do
    throw (IO.userError "K point import name or address opening changed")
  unless Slot.checkImportArities candidate do
    throw <| IO.userError "K import arity layout mismatch"
  for route in Slot.importRoutes do
    let airs := candidate.circuit.airs.map fun a =>
      if a.id == route.air then { a with zeros := a.zeros.erase (Slot.importArityEq route) } else a
    if Slot.checkImportArities { candidate with circuit := { candidate.circuit with airs } } then
      throw <| IO.userError s!"Missing arity check accepted in K AIR {route.air}"
  unless Slot.Kind.checkImports candidate do
    throw (IO.userError "K import slot kind layout changed")
  unless Nested.ArrayOps.checkTake candidate && Nested.ArrayOps.checkReverse candidate do
    throw <| IO.userError "K nested prefix or reverse check failed"
  unless Judgment.StringRules.checkLayouts candidate && Judgment.StringRules.checkAxioms candidate &&
      Judgment.StringRules.checkControls candidate do
    throw (IO.userError "K string reduction or equality layout changed")
  unless Judgment.Arithmetic.checkInventory candidate && Judgment.Arithmetic.checkImplicit candidate &&
      Judgment.Arithmetic.checkImplicitMutations candidate do
    throw <| IO.userError "K arithmetic reduction check failed"
  unless Slot.checkSources candidate && Slot.checkTypes candidate &&
      Spans.checkInventory candidate && Slot.checkImportTypes candidate &&
      Slot.Interface.checkInventory candidate && Slot.Interface.checkQuotients candidate &&
      Slot.RecChain.checkInventory candidate && checkSourceMutations candidate do
    throw (IO.userError "K slot source checks or mutation controls failed")
  IO.println "Matched declaration sources, spans and imported types and rejected twelve invalid key variants"
  unless Expressions.checkInventory candidate do
    throw (IO.userError "K expression constructor or attribute constraints changed")
  IO.println "Matched the constructor and attribute constraints on all four expression AIRs"
  unless Judgment.checkLeaves candidate do
    throw (IO.userError "K variable or sort typing rule changed")
  IO.println "Matched Check and Infer for free variables and sorts in AIRs 133, 136, 143 and 146"
  unless Judgment.LiteralTyping.checkInventory candidate && Judgment.LiteralTyping.checkEmptySets candidate &&
      Judgment.LiteralTyping.checkMaskedControls candidate do
    throw <| IO.userError "K literal typing layout mismatch"
  unless Judgment.Normal.checkInventory candidate && Judgment.Normal.checkStuckRanks candidate &&
      Judgment.Normal.checkConsumerRanks candidate do
    throw <| IO.userError "K Normal or Stuck rank layout mismatch"
  unless Slot.Staged.checkInventory candidate do
    throw <| IO.userError "K staged type slot layout mismatch"
  unless AxiomSets.checkInventory candidate && AxiomSets.checkStoreOrder candidate &&
      AxiomSets.checkPointReads candidate && AxiomSets.checkPointUnions candidate do
    throw <| IO.userError "K axiom set or point dependency layout mismatch"
  unless AxiomSets.Union.checkRequests candidate && AxiomSets.Union.checkPrefixOrder candidate &&
      AxiomSets.Union.checkMutations candidate do
    throw <| IO.userError "K axiom union, subset or prefix check failed"
  unless AxiomSets.Expression.checkLayouts candidate &&
      AxiomSets.Expression.checkMutations candidate &&
      AxiomSets.Expression.checkOwnerSet candidate do
    throw <| IO.userError "K expression axiom sets or projection owner layout changed"
  unless AxiomSets.Prior.checkImportScope candidate do
    throw <| IO.userError "K imported judgment subject scope check failed"
  unless AxiomSets.Source.checkMutations candidate && AxiomSets.DirectSupport.checkMutations candidate &&
      AxiomSets.Staged.checkInventory candidate && AxiomSets.Staged.checkMutations candidate &&
      AxiomSets.NestedSupport.checkConcrete candidate do
    throw <| IO.userError "K family axiom sets or their mutation controls failed"
  unless Slot.Reserved.checkInventory candidate && Slot.Reserved.checkMutations candidate &&
      Slot.Reserved.checkBusMutations candidate do
    throw <| IO.userError "K reserved slot name, address or bus checks failed"
  unless Slot.QuotientNames.checkInventory candidate && Slot.QuotientNames.checkMutations candidate do
    throw <| IO.userError "K quotient slot names did not match"
  unless Slot.PublicNames.checkInventory candidate && Slot.PublicNames.checkMutations candidate do
    throw <| IO.userError "K public slot name checks failed"
  unless Judgment.Iota.checks candidate && Judgment.Iota.checkRankControls candidate do
    throw <| IO.userError "K recursor reduction checks failed"
  unless History.Completed.checkPoints candidate && History.Completed.checkStages candidate do
    throw <| IO.userError "K package admission spans did not match"
  unless GroupedExport.checkInventory candidate do
    throw <| IO.userError "K grouped member exports did not match"
  unless Point.Quotient.checkInventory candidate && Point.Quotient.checkMutations candidate do
    throw <| IO.userError "K quotient admission checks failed"
  unless Judgment.StructureEq.checkInventory candidate && Judgment.StructureEq.checkMutations candidate do
    throw <| IO.userError "K structure or unit comparison checks failed"
  unless Judgment.Projection.checkInventory candidate do
    throw <| IO.userError "K projection typing layout mismatch"
  unless Judgment.RedProj.checkInventory candidate do
    throw <| IO.userError "K projection reduction layout mismatch"
  unless Judgment.Delta.checkInventory candidate do
    throw <| IO.userError "K definition unfolding or value provider mismatch"
  unless Judgment.Stuck.checkInventory candidate && Judgment.Stuck.checkConcat candidate do
    throw <| IO.userError "K Stuck or array concatenation layout mismatch"
  unless Judgment.Constants.checkInventory candidate do
    throw (IO.userError "K constant typing or declaration rank layout changed")
  IO.println "Matched AIRs 137 and 147 and every ConstType provider rank"
  unless Judgment.Binders.checkInventory candidate do
    throw (IO.userError "K binder rule layout changed")
  IO.println "Matched the Check and Infer lambda and Pi rules in AIRs 140, 142, 149 and 151"
  unless Judgment.Rule.checkReduction candidate && Judgment.Rule.checkSingle candidate &&
      Judgment.Rule.checkLet.matches candidate do
    throw (IO.userError "K let or reduction layout changed")
  IO.println "Matched let checking and inference, beta, zeta, application reduction and transitivity"
  unless Judgment.Application.checkInventory candidate do
    throw (IO.userError "K application rule layout changed")
  IO.println "Matched the Check and Infer application rules in AIRs 138, 139 and 148"
  unless Judgment.Conversion.checkInventory candidate do
    throw (IO.userError "K eta, irrelevance or projection conversion layouts changed")
  IO.println "Matched conversion AIRs 178–180 in both modes"
  unless Arrays.Equality.checkInventory candidate && Judgment.Equality.checkEquality candidate &&
      Judgment.Equality.checkMutations candidate do
    throw (IO.userError "K DefEq rows or their mutation controls failed")
  IO.println "Matched fourteen DefEq providers, checked universe list comparison and rejected fourteen invalid key variants"
  unless LevelHash.checkInventory candidate do
    throw (IO.userError "K level or level array hash layout changed")
  IO.println "Matched LevelHash, LevelsHash and LevelChain providers"
  unless Shape.checkInventory candidate && Shape.checkMutations candidate &&
      Shape.Witness.positive candidate && Shape.Witness.negative candidate do
    throw (IO.userError "K shape guard layout or witness checks failed")
  IO.println "Matched AIR 236 and checked two positive and four negative shape rows"
  unless Spine.checkInventory candidate do
    throw (IO.userError "K spine provider layout changed")
  IO.println "Matched application spine heads and recursive providers"
  unless Abstraction.checkInventory candidate do
    throw (IO.userError "K abstraction or scope provider layout changed")
  IO.println "Matched all eight abstraction providers and their scope requests"
  unless Instantiation.checkInventory candidate do
    throw (IO.userError "K substitution rules changed")
  IO.println "Matched all eleven substitution providers on bus 10"
  unless Literals.checkInventory candidate && Literals.Bounded.checkInventory candidate do
    throw (IO.userError "K literal header, chunk or digit provider layout changed")
  IO.println "Matched natural and string headers, chunks and digit providers"
  unless ClosedExpr.checkInventory candidate && ClosedExpr.checkHashInventory candidate &&
      ClosedExpr.checkCommitInventory candidate do
    throw (IO.userError "K closed expression or literal commitment layout changed")
  IO.println "Matched closed expression and literal commitment providers on buses 29 and 92"
  unless OpenExpr.checkInventory candidate && OpenExpr.checkHashInventory candidate &&
      OpenExpr.checkOwnerInventory candidate do
    throw (IO.userError "K open expression lookup or hash constraints changed")
  IO.println "Matched bus 118 routing and all eleven open expression layouts"
  unless Judgment.checkInferFromCheck candidate do
    throw (IO.userError "K inference from Check changed in AIR 152")
  unless Judgment.checkLevelFact candidate do
    throw <| IO.userError "K level comparison fact header mismatch"
  unless Judgment.checkBoundary candidate do
    throw (IO.userError "K judgment import or export layout changed")
  IO.println "Matched the Check, Infer, Red and DefEq openings in AIRs 36 through 43"
  let params := Generated.concreteParams
  for i in [:Generated.providerAir] do
    for slot in Generated.candidateSlots i do
      unless params[slot.param]? == some slot.expected do
        throw (IO.userError s!"K concrete setup differs at AIR {i}, node {slot.node}")
  for (concrete, patched) in key.circuit.airs.zip candidate.circuit.airs do
    unless decide (instantiateAir params patched = some (concrete.zeros, concrete.interactions)) do
      throw (IO.userError s!"K concrete re-instantiation differs at AIR {concrete.id}")
  IO.println s!"Matched every K constraint and interaction after concrete re-instantiation"
  checkCircuit "concrete literals" key #[]
  checkCircuit "candidate slots with concrete setup" candidate params

end VLean.K

def main : IO Unit := VLean.K.checkConcrete
