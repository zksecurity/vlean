import Proof.K.Judgment.StringRules.Implicit
import Proof.K.Judgment.StringRules.Apps
import Proof.K.Judgment.StringRules.Former
import Proof.K.Judgment.StringRules.Certificate

/-! Controls for the layout checks of the string rules, run on the exported
production circuit. Every polynomial, request and range check that a member
lists is needed for the member to match its AIR, and the bus checks reject a
moved AIR, a provider on another AIR and a request with an unconstrained
count. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl
open LevelNorm (Member Split)
local notation "c" => Swirl.Expr.cur

/-- The six layout checks that the four registers of AIR 233 use from this
directory: the group itself and the providers of Apps, FormerPositive,
ParameterPairs, PeelArgs and IotaCertificate. -/
def checkLayouts (key : OracleCircuit) : Bool :=
  checkInventory key && checkApps key && checkFormer key && checkPairs key && checkPeel key &&
    checkCertificate key


/-- The members of the six layout checks. -/
def members : List Member :=
  helpers ++ judgments ++ [appsNil, appsSnoc, formerPositive, pairsNil, pairsSnoc, peelStart,
    peelStep, peelChecked, certificate.member, certificateIndexed.member]

/-- The polynomial of a range check, as `Range.splitMatches` reads it. -/
def residual (s : Split) : Swirl.Expr :=
  .mul s.gate (.sub s.value (.add (c s.low) (.mul (c s.high) (.lit 65536))))

/-- The member matches the AIR, and stops matching once the AIR loses the
provider, the multiplicity gate, or any one polynomial, request, range
equation or limb lookup that the member lists. -/
def sensitive (m : Member) (a : Air) : Bool :=
  let without (e : Swirl.Expr) : Air := { a with zeros := a.zeros.filter (· != e) }
  let unread (it : Interaction) : Air :=
    { a with interactions := a.interactions.filter (· != it) }
  let unlimbed (bus limb : Nat) (gate : Swirl.Expr) : Air :=
    { a with interactions := a.interactions.filter fun i =>
        !(i.bus == bus && i.message == [c limb] && i.count == gate) }
  m.matches a && !m.matches (unread m.provider) && !m.matches (without m.off) &&
  m.zeros.all (fun e => !m.matches (without e)) &&
  m.reads.all (fun it => !m.matches (unread it)) &&
  m.splits.all fun s =>
    !m.matches (without (residual s)) && !m.matches (unlimbed 0 s.low s.gate) &&
      !m.matches (unlimbed 124 s.high s.gate)

/-- The key with one AIR changed. -/
def editAir (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

/-- Controls on the axiom set reads of the implicit constants, in the
production circuit. Each of the three providers is sensitive to everything
that it lists. Each of the six blocks loses `checkAxioms`, and not
`checkInventory`, once its axiom set read or one limb of its comparison is
dropped, once it reads the set of another column, once a request has no unit
count and once the comparison is with another setup digest or with a negative
limb. AIR 233 has no further axiom set read, so the explicit head of
`defeq-string` has none. -/
def checkAxiomControls (key : OracleCircuit) : Bool :=
  let rejected (f : Air → Air) : Bool :=
    let changed := editAir key groupAir f
    checkInventory changed && !checkAxioms changed
  let swapZero (e new : Swirl.Expr) (a : Air) : Air :=
    { a with zeros := a.zeros.map fun z => if z == e then new else z }
  let swapRead (it new : Interaction) (a : Air) : Air :=
    { a with interactions := a.interactions.map fun i => if i == it then new else i }
  let block (sel : Nat) (q : Constant) : Bool :=
    let it := q.axiomRead sel
    rejected (fun a => { a with interactions := a.interactions.filter (· != it) }) &&
    rejected (swapRead it { it with message := c (q.stored + 6) :: it.message.drop 1 }) &&
    rejected (swapRead it { it with count := .lit 0 }) &&
    (q.axiomZeros sel).all (fun e =>
      rejected fun a => { a with zeros := a.zeros.filter (· != e) }) &&
    (List.range 8).all fun i =>
      let poly (start : Nat) := LevelNorm.eq sel (q.digest + i) (.param (start + 2 * i))
      rejected (swapZero (poly 352) (poly 353)) && rejected (swapZero (poly 352) (poly q.pin))
  let reads := (List.range 6).flatMap fun sel => (implicit sel).map fun p => p.1.axiomRead sel
  checkAxioms key &&
  (helpers.map withAxioms).all (fun m => (key.circuit.airs[m.air]?).any (sensitive m)) &&
  (List.range 6).all (fun sel => (implicit sel).all fun p => block sel p.1) &&
  reads.length == 6 &&
  (key.circuit.airs[groupAir]?).any (fun a => a.interactions.filter (·.bus == 34) == reads) &&
  !checkAxioms (editAir key groupAir fun a => { a with id := 232 }) &&
  !checkAxioms (editAir key 232 fun a =>
    { a with interactions := a.interactions ++ [expand.provider] })

/-- Controls on the production circuit. Each member is sensitive to
everything it lists. The checks fail once the AIR of a member is moved,
once another AIR provides StringList, StringExpansion, Apps, FormerPositive,
ParameterPairs, PeelArgs or IotaCertificate, once a helper provider of the
group moves to another register, and once a request on one of the seven
helper buses has the unconstrained count of a provider multiplicity. The
controls on the axiom set reads are included. -/
def checkControls (key : OracleCircuit) : Bool :=
  let edit := editAir key
  let foreign (id : Nat) (it : Interaction) : OracleCircuit :=
    edit id fun a => { a with interactions := a.interactions ++ [it] }
  let recount (id bus : Nat) (count : Swirl.Expr) : OracleCircuit :=
    edit id fun a => { a with interactions := a.interactions.map fun it =>
      if it.bus == bus && it.weight == 1 then { it with count := count } else it }
  let remessage (id bus : Nat) (message : List Swirl.Expr) : OracleCircuit :=
    edit id fun a => { a with interactions := a.interactions.map fun it =>
      if it.bus == bus && it.weight == 0 then { it with message := message } else it }
  (members.all fun m => (key.circuit.airs[m.air]?).any (sensitive m)) &&
  !checkInventory (edit 233 fun a => { a with id := 232 }) &&
  !checkApps (edit 226 fun a => { a with id := 225 }) &&
  !checkFormer (edit 183 fun a => { a with id := 182 }) &&
  ([181, 182].all fun id => !checkPairs (edit id fun a => { a with id := 180 })) &&
  ([192, 193, 194].all fun id => !checkPeel (edit id fun a => { a with id := 180 })) &&
  ([190, 191].all fun id => !checkCertificate (edit id fun a => { a with id := 180 })) &&
  !checkInventory (foreign 232 listNil.provider) &&
  !checkInventory (foreign 232 expand.provider) &&
  !checkApps (foreign 225 appsNil.provider) &&
  !checkFormer (foreign 182 formerPositive.provider) &&
  !checkPairs (foreign 180 pairsNil.provider) &&
  !checkPeel (foreign 180 peelStart.provider) &&
  !checkCertificate (foreign 180 certificate.member.provider) &&
  !checkInventory (remessage 233 116 [c 9, c 6, c 18, c 39]) &&
  !checkInventory (remessage 233 117 [c 33, c 15, c 45]) &&
  !checkInventory (recount 233 116 (c 352)) &&
  !checkInventory (recount 233 117 (c 353)) &&
  !checkApps (recount 233 61 (c 357)) &&
  !checkFormer (recount 233 157 (c 357)) &&
  !checkPairs (recount 190 156 (c 217)) &&
  !checkPeel (recount 190 161 (c 217)) &&
  !checkCertificate (recount 233 160 (c 357)) &&
  checkAxiomControls key


end VLean.K.Judgment.StringRules
