/- Declaration preimages from docs/hashing.md §§5, 8 and
   crates/vlean-export/src/consumer/resolver.rs::{simple_preimages,block,member_info}. -/
import Proof.EndToEnd.Encoder.Term
import ConLeche.Kernel.Basis

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

/-- The words after the kind tag of a declaration address: the scope `vleanaddr`
as three big-endian ASCII triples, then the address version 1 and the Lean release
4.36.0 as the bytes `01 04 24 00`. They match `vlean_hash::ADDRESS_FIELDS`. The
fields of the declaration follow. No other object has them. -/
def addressFields : List Nat := [0x766c65, 0x616e61, 0x646472, 0x01042400]

def theoremHashes (addresses : Addresses) (cv : ConstantVal) : Build (Ref × Ref) := do
  let n ← nameHash cv.name
  let t ← termHash ⟨addresses, []⟩ cv
  let fields := [cv.levelParams.length]
  return (← object 50 (addressFields ++ fields) [n, t], ← object 66 fields [t])

def axiomPreimage (addresses : Addresses) (cv : ConstantVal) : Build (Ref × Preimage) := do
  let n ← nameHash cv.name
  let t ← termHash ⟨addresses, []⟩ cv
  return (t, ← objectPreimage 48 (addressFields ++ [cv.levelParams.length]) [n, t])

def simpleHashes (addresses : Addresses) (decl : Declaration) : Build (Ref × Ref) := do
  let mode : TermMode := ⟨addresses, []⟩
  let hashes := fun (cv : ConstantVal) tag infoTag includeName (body : Option Expr) => do
    let n ← nameHash cv.name
    let t ← termHash mode cv
    let value ← body.toList.mapM (exprHash mode cv.levelParams 0)
    let fields := [cv.levelParams.length]
    let info := (if includeName then [n] else []) ++ [t] ++ (if tag == 49 then value else [])
    return (← object tag (addressFields ++ fields) ([n, t] ++ value), ← object infoTag fields info)
  match decl with
  | .axiomDecl cv =>
    let (t, preimage) ← axiomPreimage addresses cv
    return (← appendObject preimage, ← object 64 [cv.levelParams.length] [t])
  | .defnDecl cv value _ => hashes cv 49 65 false (some value)
  | .thmDecl cv _ => theoremHashes addresses cv
  | .opaqueDecl cv value => hashes cv 51 67 true (some value)
  | .quotDecl kind cv =>
    require (kind != .sound && cv = (quotPin kind).toConstantVal)
    let eq ← liftOption (addresses.lookup eqName)
    let ty ← termHash mode cv
    let pkg ← object 55 [] [eq.digest]
    return (← object 56 (addressFields ++ [kind.slot]) [pkg], ← object 72 [cv.levelParams.length] [ty])
  | .indDecl .. => failure

structure Member where
  role : Nat
  i : Nat
  j : Nat
  record : ConstantInfo

def Member.fields (m : Member) : List Nat := [m.role, m.i, m.j]
def Member.cv (m : Member) : ConstantVal := m.record.toConstantVal

private def Member.address (m : Member) (digest : Ref) (projection : Option Nat := none) : Address :=
  let ctor := match m.record with
    | .ctorInfo _ _ fields parent => some (parent, fields)
    | _ => none
  ⟨digest, m.cv.levelParams.length, projection, ctor⟩

private def piArity : Expr → Nat
  | .forallE _ b => 1 + piArity b
  | _ => 0

private def mentions (names : List Name) : Expr → Bool
  | .const n _ => names.contains n
  | .app a b | .lam a b | .forallE a b => mentions names a || mentions names b
  | .letE t v b => mentions names t || mentions names v || mentions names b
  | .proj _ _ e | .fvar _ e => mentions names e
  | _ => false

private def recursiveDomain (names : List Name) : Expr → Bool
  | .forallE domain body => mentions names domain || recursiveDomain names body
  | _ => false

structure BlockShape where
  params : Nat
  formers : List Member
  constructors : List (List Member)
  recursors : List Member
  minors : Nat
  isRec : Bool

private def rawRecursor
    (records : List ConstantInfo) (i : Nat) (name : Name) : Option Member := do
  let r ← records.find? (fun r => r.name == name)
  let .recInfo .. := r | none
  return ⟨2, i, 0, r⟩

/-- ExportC.indBlockOfF retains the former and constructor order, and stores
recursor metadata as two sums. The named recursors identify the motive count.
Their rule lists enumerate the constructors of the expanded block, so their
total length is the minor count, including specialized container constructors. -/
def inspectBlock (records : List ConstantInfo) (params : Nat) : Option BlockShape := do
  let types := records.filter fun | .indInfo .. => true | _ => false
  let ctors := records.filter fun | .ctorInfo .. => true | _ => false
  let recs := records.filter fun | .recInfo .. => true | _ => false
  let first ← types.head?
  let names := types.map (·.name)
  guard (decide (records.map (·.name)).Nodup)
  guard (records.length == types.length + ctors.length + recs.length)
  guard (types.length ≤ recs.length)
  let formers := types.zipIdx.map fun (t, i) => Member.mk 0 i 0 t
  let constructors ← formers.mapM fun t => do
    let .indInfo cv caps := t.record | none
    -- These capabilities are installed data. The export decoder supplies none.
    guard (caps = ({} : IndCaps) && cv.levelParams == first.toConstantVal.levelParams)
    let cs := ctors.filter fun
      | .ctorInfo _ _ _ parent => parent == cv.name
      | _ => false
    cs.zipIdx.mapM fun (c, j) => do
      let .ctorInfo cc p f _ := c | none
      guard (cc.levelParams == cv.levelParams && p == params && p + f == piArity cc.type)
      return ⟨1, t.i, j, c⟩
  guard (constructors.flatten.length == ctors.length)
  let originals ← formers.mapM fun t => rawRecursor recs t.i (t.cv.name.str "rec")
  let extra ← (List.range (recs.length - types.length)).mapM fun j =>
    rawRecursor recs (types.length + j) (first.name.str ("rec_" ++ toString (j + 1)))
  let recursors := originals ++ extra
  let minors := recursors.foldl (fun k r => match r.record with
    | .recInfo _ _ _ _ rules => k + rules.length
    | _ => k) 0
  let rulePrefix := params + recursors.length + minors
  for r in recursors do
    let .recInfo cv major pre k rules := r.record | none
    guard (pre == rulePrefix && pre ≤ major && major < piArity cv.type)
    guard (cv.levelParams == first.toConstantVal.levelParams ||
      (cv.levelParams.tail == first.toConstantVal.levelParams &&
        cv.levelParams.length == first.toConstantVal.levelParams.length + 1))
    guard (!k || extra.isEmpty)
    guard (rules.all fun rule => rule.fire == .plain)
    if let some cs := constructors[r.i]? then
      guard (rules.map (·.ctor) == cs.map (·.cv.name))
      let former ← formers[r.i]?
      if let some arity := former.cv.type.piSortTeleLen? then
        guard (params + (major - pre) == arity)
    else
      guard (decide (rules.map (·.ctor)).Nodup)
      guard (rules.all fun rule => !ctors.any (fun c => c.name == rule.ctor))
  -- A nested replacement is an application of an auxiliary former in a
  -- constructor's field. For a non-nested block, use the kernel's is_rec walk.
  let isRec := !extra.isEmpty || ctors.any (fun c => recursiveDomain names c.toConstantVal.type)
  return ⟨params, formers, constructors, recursors, minors, isRec⟩

private def BlockShape.members (b : BlockShape) : List Member :=
  b.formers ++ b.constructors.flatten ++ b.recursors

private def BlockShape.numIndices (b : BlockShape) (i : Nat) : Option Nat := do
  let r ← b.recursors[i]?
  let .recInfo _ major pre _ _ := r.record | none
  return major - pre

private def BlockShape.projection (b : BlockShape) (m : Member) : Option Nat := do
  guard (m.role == 0 && !b.isRec && (b.numIndices m.i == some 0))
  let [c] ← b.constructors[m.i]? | none
  let .ctorInfo _ _ fields _ := c.record | none
  return fields

private def recRuleHash (mode : TermMode) (params : List Name) (rule : RecRule) : Build Ref := do
  let c ← liftOption (mode.addresses.lookup rule.ctor)
  let _ ← liftOption c.constructor
  let rhs ← exprHash mode params 0 rule.rhs
  object 71 [rule.nfields] [c.digest, rhs]

def memberInfo (b : BlockShape) (addresses : Addresses) (m : Member) : Build Ref := do
  let mode : TermMode := ⟨addresses, []⟩
  let n ← nameHash m.cv.name
  let t ← termHash mode m.cv
  let u := m.cv.levelParams.length
  match m.record with
  | .indInfo .. =>
    let idx ← liftOption (b.numIndices m.i)
    let ctors ← liftOption b.constructors[m.i]?
    object 68 [u, b.params, idx, ctors.length, b.isRec.toNat] [n, t]
  | .ctorInfo _ params fields _ => object 69 [u, params, fields] [n, t]
  | .recInfo _ major pre k rules =>
    if m.i < b.formers.length then
      for rule in rules do
        let hit ← liftOption (addresses.lookup rule.ctor)
        let (_, fields) ← liftOption hit.constructor
        require (rule.nfields == fields)
    let rhs ← rules.mapM (recRuleHash mode m.cv.levelParams)
    object 70 [u, b.params, major - pre, b.recursors.length, b.minors, k.toNat, rules.length]
      ([n, t] ++ rhs)
  | _ => failure

def blockAddresses (addresses : Addresses) (b : BlockShape) : Build Addresses := do
  let first ← liftOption b.formers.head?
  let params := first.cv.levelParams
  let mode : TermMode := ⟨addresses, b.formers.map (fun m => (m.cv.name, m.i, params.length))⟩
  let specs ← (b.formers.zip b.constructors).mapM fun (m, cs) => do
    let n ← nameHash m.cv.name
    let t ← termHash mode m.cv
    let ctors ← cs.mapM fun c => do
      return [← nameHash c.cv.name, ← termHash mode c.cv]
    object 53 [cs.length] ([n, t] ++ ctors.flatten)
  let structureRoot ← object 52 [params.length, b.params, specs.length] specs
  let members := b.members
  let relative ← members.mapM fun m => do
    let h ← object 60 m.fields
    return (m.cv.name, m.address h (b.projection m))
  let items ← members.mapM fun m => do
    let info ← memberInfo b (relative ++ addresses) m
    object 59 m.fields [info]
  let interfaceRoot ← object 61 [items.length] items
  let block ← object 58 [] [structureRoot, interfaceRoot]
  members.mapM fun m => do
    let a ← object 54 (addressFields ++ m.fields) [block]
    return (m.cv.name, m.address a (b.projection m))

end VLean.EndToEnd.Encoder
