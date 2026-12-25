import Proof.K.Load.Key
import Proof.K.Load.Sites

/-! The commands `certify_sites` and `index_sites`. They look up the answers
to the count tests, group the interactions by bus, and prove both with the
rules of `Proof.K.Load.Sites`. The search itself is untrusted. -/

set_option autoImplicit false

namespace VLean.K.Load.Certify
open Lean Meta Elab Command
open private bitProduct gatedBitProduct from Proof.K.Compression.Counts
open private withoutOne from Proof.K.Range.Counts
open Quotation

private def busT : Lean.Expr := mkConst ``Swirl.Interaction
private def siteT : Lean.Expr := mkConst ``Site
private def groupT : Lean.Expr := mkConst ``Group
private def true' : Lean.Expr := mkConst ``true

/-- The elements of a quoted list. -/
private partial def elements (e : Lean.Expr) (out : Array Lean.Expr := #[]) : Array Lean.Expr :=
  if e.isAppOfArity ``List.cons 3 then elements e.appArg! (out.push e.appFn!.appArg!) else out

/-- The value of a definition made by a command of this directory. -/
private def valueOf (name : Lean.Name) : CoreM Lean.Expr := do
  let some (.defnInfo info) := (← getEnv).find? name | throwError "missing {name}"
  return info.value

private def airName (i : Nat) : Lean.Name := `VLean.K.Loaded ++ Lean.Name.mkSimple s!"a{i}"

/-- The answer to a count test, and its proof. -/
private structure Answer where
  value : Lean.Expr
  proof : Lean.Expr

/-- Prove both count tests for one count. A test that fails, or that no rule
covers, keeps itself as its answer. -/
private def answers (base : Lean.Name) (zerosE : Lean.Expr) (zeros : List Swirl.Expr) (countE : Lean.Expr)
    (count : Swirl.Expr) : CoreM (Answer × Answer) := do
  let singleOf := fun e => mkApp2 (mkConst ``Compression.countBit) zerosE e
  let requestOf := fun e => mkApp2 (mkConst ``Range.requestCountBit) zerosE e
  let search (p : Swirl.Expr → Bool) := zeros.findIdx? p
  let single (countE : Lean.Expr) (count : Swirl.Expr) : Option Lean.Expr :=
    match search (bitProduct count) with
    | some i => some (mkAppN (mkConst ``single_direct) #[zerosE, countE, nat i, yes])
    | none => match count with
      | .mul (.cur col) rest => do
        let i ← search (bitProduct (.cur col))
        let j ← search (gatedBitProduct (.cur col) rest)
        return mkAppN (mkConst ``single_gated) #[zerosE, nat col, countE.appArg!, nat i, nat j, yes, yes]
      | _ => none
  let holds (name : Lean.Name) (test value : Lean.Expr) : CoreM Answer :=
    return { value := true', proof := ← proof name (eq boolT test true') value }
  let open_ (test : Lean.Expr) : Answer := { value := test, proof := refl boolT test }
  let one ← match single countE count with
    | some h => holds (base ++ `single) (singleOf countE) h
    | none => pure (open_ (singleOf countE))
  let two : Option Lean.Expr := match count with
    | .lit v => if v.val == 1 then
        some (mkAppN (mkConst ``request_one) #[zerosE, countE.appArg!, yes]) else none
    | _ => if one.value.isConst then
        some (mkAppN (mkConst ``request_single) #[zerosE, countE, one.proof])
      else match count with
      | .mul gate rest => do
        let gateE := countE.appFn!.appArg!
        let h ← single gateE gate
        let i ← search fun z => z == .mul gate (.mul rest (withoutOne rest))
        return mkAppN (mkConst ``request_complement) #[zerosE, gateE, countE.appArg!, nat i, h, yes]
      | _ => none
  let two ← match two with
    | some h => holds (base ++ `request) (requestOf countE) h
    | none => pure (open_ (requestOf countE))
  return (two, one)

private def siteLimit : Nat := 256

private def listed (air n its sites : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Listed) air n its sites

/-- Define and prove the list of sites of one AIR. -/
def sites (i : Nat) : CoreM Unit := do
  let base := airName i
  let air := mkConst (base ++ `air)
  let value ← valueOf (base ++ `air)
  let some native := decodeAir (Generated.encodedAirs[i]?.getD #[]) (Generated.candidateSlots i)
    | throwError "AIR {i} does not decode"
  let zerosE := mkApp (mkConst ``Swirl.Air.zeros) air
  let items := elements value.appArg!
  let mut known : Std.HashMap Lean.Expr (Answer × Answer) := {}
  let mut entries := #[]
  let mut n := 0
  for (e, it) in items.toList.zip native.interactions do
    let count := e.appFn!.appArg!
    let found ← match known[count]? with
      | some found => pure found
      | none =>
        let found ← answers (.num (base ++ `count) known.size) zerosE native.zeros count it.count
        known := known.insert count found
        pure found
    let site := mkApp5 (mkConst ``Site.mk) air (nat n) e found.1.value found.2.value
    entries := entries.push (e, found, site)
    n := n + 1
  let mut whole := mkApp2 (mkConst ``Listed.nil) air (nat n)
  let mut allIts := listOf busT #[]
  let mut allSites := listOf siteT #[]
  let chunks := (entries.size + siteLimit - 1) / siteLimit
  for c in [:chunks] do
    let c := chunks - 1 - c
    let first := c * siteLimit
    let part := entries.extract first (first + siteLimit)
    let last := first + part.size
    let size := nat part.size
    let mut h := mkApp2 (mkConst ``Listed.nil) air (nat last)
    let mut its := listOf busT #[]
    let mut ss := listOf siteT #[]
    let mut k := last
    for (e, (request, single), site) in part.reverse do
      k := k - 1
      let args := e.getAppArgs
      h := mkAppN (mkConst ``Listed.cons) #[air, nat k, args[0]!, args[1]!, args[2]!, args[3]!,
        request.value, single.value, its, ss, request.proof, single.proof, h]
      its := mkApp3 (mkConst ``List.cons [0]) busT e its
      ss := mkApp3 (mkConst ``List.cons [0]) siteT site ss
    let part ← proof (.num (base ++ `listed) c) (listed air (nat first) its ss) h
    whole := mkAppN (mkConst ``Listed.append) #[air, nat first, size, nat last, its, allIts, ss, allSites,
      part, refl natT size, refl natT (nat last), whole]
    allIts := mkAppN (mkConst ``List.append [0]) #[busT, its, allIts]
    allSites := mkAppN (mkConst ``List.append [0]) #[siteT, ss, allSites]
  let sitesE ← define (base ++ `sites) (mkApp (mkConst ``List [0]) siteT)
    (listOf siteT (entries.map (·.2.2)))
  discard <| proof (base ++ `listed) (listed air (nat 0)
    (mkApp (mkConst ``Swirl.Air.interactions) air) sitesE) whole

/-- Group sites by bus. Each split halves the number of sites. -/
private partial def group (base : Lean.Name) (sitesE : Lean.Expr) (sites : Array (Nat × Lean.Expr)) :
    CoreM (Array Lean.Expr × Lean.Expr × Lean.Expr) := do
  let covers := fun s gs => mkApp2 (mkConst ``Covers) s gs
  let counts := (sites.foldl (fun (m : Std.HashMap Nat Nat) s => m.alter s.1 fun c => some (c.getD 0 + 1)) {})
    |>.toArray.qsort (·.1 < ·.1)
  if counts.size ≤ 1 then
    let bus := nat (counts[0]?.getD (0, 0)).1
    let g := mkApp4 (mkConst ``Prod.mk [0, 0]) natT (mkApp (mkConst ``List [0]) siteT) bus sitesE
    let gs := listOf groupT #[g]
    return (#[g], gs, ← proof base (covers sitesE gs) (mkApp3 (mkConst ``Covers.bus) sitesE bus yes))
  let mut m := 0
  let mut seen := 0
  for j in [:counts.size - 1] do
    let (bus, c) := counts[j]!
    if j == 0 || 2 * seen + c ≤ sites.size then m := bus
    seen := seen + c
  let lows := sites.filter (·.1 ≤ m)
  let highs := sites.filter (·.1 > m)
  let low := listOf siteT (lows.map (·.2))
  let high := listOf siteT (highs.map (·.2))
  let (gs, gsE, first) ← group (base ++ `low) low lows
  let (hs, hsE, second) ← group (base ++ `high) high highs
  let sitesT := mkApp (mkConst ``List [0]) siteT
  let all := mkApp3 (mkConst ``List.append [0]) groupT gsE hsE
  let h ← proof base (covers sitesE all) (mkAppN (mkConst ``Covers.split)
    #[sitesE, low, high, gsE, hsE, nat m, refl sitesT low, refl sitesT high, first, second])
  return (gs ++ hs, all, h)

elab "certify_sites " a:num b:num : command => liftCoreM do
  for i in [a.getNat : b.getNat + 1] do sites i

/-- Define the index of the AIRs `0` to `n - 1` and prove it complete. -/
elab "index_sites " n:num : command => liftCoreM do
  let n := n.getNat
  let airT := mkConst ``Swirl.Air
  let mut listedAll := mkConst ``ListedAll.nil
  let mut airs := listOf airT #[]
  let mut sitesE := listOf siteT #[]
  let mut all : Array (Array (Nat × Lean.Expr)) := #[]
  for i in [:n] do
    let i := n - 1 - i
    let air := mkConst (airName i ++ `air)
    let these := mkConst (airName i ++ `sites)
    listedAll := mkAppN (mkConst ``ListedAll.cons) #[air, airs, these, sitesE,
      mkConst (airName i ++ `listed), listedAll]
    airs := mkApp3 (mkConst ``List.cons [0]) airT air airs
    sitesE := mkApp3 (mkConst ``List.append [0]) siteT these sitesE
    let own := (elements (← valueOf (airName i ++ `sites))).map fun s =>
      ((s.getAppArgs[2]!.getAppArgs[0]!.rawNatLit?).getD 0, s)
    all := all.push own
  let (groups, groupsE, covers) ← group `VLean.K.Loaded.covers sitesE all.reverse.flatten
  let index ← define `VLean.K.Loaded.index (mkApp (mkConst ``List [0]) groupT) (listOf groupT groups)
  let airsC := mkConst `VLean.K.Loaded.airs
  discard <| proof `VLean.K.Loaded.indexed (mkApp2 (mkConst ``Indexed) airsC index)
    (mkAppN (mkConst ``ListedAll.indexed) #[airs, sitesE, groupsE, listedAll, covers])

end VLean.K.Load.Certify
