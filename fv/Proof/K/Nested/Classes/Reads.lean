import Proof.K.Nested.Classes.Inventory
import Proof.K.Nested.Tables.Reads
import Proof.K.Nested.ArrayOps
import Proof.K.Nested.Apps
import Proof.K.Nested.Close
import Proof.K.Nested.Infer
import Proof.K.Nested.Compare.LevelNames
import Proof.Families.NestedRestoredSignatures

/-! The lookups which the `classes` rules make in the other certificate families, and
the class majors which the header's class entries denote.

Every premise here is about a unit request at the certificate key. The header family's
entries are read as table lookups in the witness: a slot, induction-hypothesis or
recursor entry gives the witness's prefix layout `w.read` at its index, and a class
entry gives the columns of `ClassRows`. None of them says that the layout is the one
con-leche computes, that a class resolves, or that a class index is a motive's
ordinal: those are the conclusions of this family. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness (Names term level)
open Shift (readTerm readTerms)
open Tables (blockNames)

/-- The columns of the certificate's class entries (buses 232 and 233), by class index.
`member c` is 0 for an outside class and `t + 1` for member `t`; `ctor c j` is the slot
and field count of constructor `j`. -/
structure ClassRows where
  count : Nat
  ind : Nat → Nat
  lvls : Nat → List Level
  ds : Nat → List VLean.Expr
  numParams : Nat → Nat
  numIndices : Nat → Nat
  member : Nat → Nat
  numCtors : Nat → Nat
  ctor : Nat → Nat → Nat × Nat

/-- The constructors of the major of class `c`: the member's own, or the stored
inductive's as con-leche's `targetCtorsOf` lists them. The class entries carry their
names and field counts, which the `clsctors` rules compare with this list. -/
def ClassRows.ctors (rows : ClassRows) (env : ConLeche.Env) (sh : ConLeche.BlockShape) (c : Nat) :
    List (ConLeche.ConstantVal × Nat) :=
  match rows.member c with
  | 0 => ((ConLeche.targetCtorsOf (ConLeche.mkFEnv env)
      (indexNames.constant (rows.ind c))).map (·.2)).getD []
  | t + 1 => ((sh.members[t]?).map (·.ctors)).getD []

/-- The major recorded by the entries of class `c`, over the opened parameters `params`. -/
def ClassRows.major (rows : ClassRows) (large : Bool) (env : ConLeche.Env)
    (sh : ConLeche.BlockShape) (params : List ConLeche.Expr) (c : Nat) : ConLeche.TargetMajor :=
  { ind := indexNames.constant (rows.ind c)
    lvls := (rows.lvls c).map (level (blockNames large))
    ds := (rows.ds c).map (term (blockNames large) id)
    nPc := rows.numParams c
    nIdx := rows.numIndices c
    ctors := rows.ctors env sh c
    member := match rows.member c with
      | 0 => none
      | t + 1 => some t
    pfvs := params }

/-- What slot entry `s` (bus 230) says about the prefix layout `slots`. -/
def SlotEntry (d : Decoders) (traces : List (Option Trace)) (names : Names)
    (slots : List ConLeche.ClassSlot) (slotClass : Nat → Nat)
    (s motive ind lvls ds cls ctor nIhs : F) : Prop :=
  (motive = 1 ∧ slotClass s.val = cls.val ∧
    slots[s.val]? = some (.motive ⟨names.constant (d.slot ind),
      (Arrays.readLevels traces lvls).map (level names), readTerms names d traces ds⟩)) ∨
  (motive = 0 ∧ ∃ ihs, ihs.length = nIhs.val ∧
    slots[s.val]? = some (.minor cls.val (names.constant (d.slot ctor)) ihs))

/-- Lookups in the header family at this certificate key. `slotClass` is the class
column of the motive slots. -/
structure HeaderReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (p : PublicBlock) (w : RelaxedWitness) (rows : ClassRows)
    (slotClass : Nat → Nat) : Prop where
  counts : ∀ {q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec},
    ((222, [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec]), (1 : F)) ∈ events →
    p.original.numParams = np.val ∧ p.original.members.length = nm.val ∧
    p.recPrefix = rp.val ∧ p.recursors.length = nr.val ∧ w.read.recCls.length = nr.val ∧
    w.read.slots.length = ns.val ∧ rows.count = nc.val ∧
    w.sort = level (blockNames p.original.large) (Levels.read traces sort)
  arrays : ∀ {params holes tHoles phs chs idLv shLv recLv elim names recs apps},
    ((223, [b, first, params, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names, recs, apps]), (1 : F)) ∈ events →
    readTerms (blockNames p.original.large) d traces params = w.params ∧
    (Arrays.readLevels traces shLv).map (level (blockNames p.original.large)) =
      (formals p.original.numUniverses).map .param
  members : ∀ {i slot ni nc ty typer},
    ((226, [b, first, i, slot, ni, nc, ty, typer]), (1 : F)) ∈ events →
    ∃ m, p.original.members[i.val]? = some m ∧ m.former.index = d.slot slot ∧
      m.numIndices = ni.val ∧ m.ctors.length = nc.val
  constructors : ∀ {i j slot nf ty typer},
    ((227, [b, first, i, j, slot, nf, ty, typer]), (1 : F)) ∈ events →
    ∃ m ctor, p.original.members[i.val]? = some m ∧ m.ctors[j.val]? = some ctor ∧
      ctor.index = d.slot slot ∧ ctor.numFields = nf.val
  recursors : ∀ {i slot ni tgt nr ty cls gty},
    ((228, [b, first, i, slot, ni, tgt, nr, ty, cls, gty]), (1 : F)) ∈ events →
    ∃ r, p.recursors[i.val]? = some r ∧ r.numIndices = ni.val ∧
      readTerm (blockNames p.original.large) d traces ty =
        encode (recursorFormals p.original) r.constant.type ∧
      w.read.recCls[i.val]? = some cls.val
  slots : ∀ {s motive ind lvls ds cls ctor nIhs},
    ((230, [b, first, s, motive, ind, lvls, ds, cls, ctor, nIhs]), (1 : F)) ∈ events →
    SlotEntry d traces (blockNames p.original.large) w.read.slots slotClass
      s motive ind lvls ds cls ctor nIhs
  ihs : ∀ {s l field cls}, ((231, [b, first, s, l, field, cls]), (1 : F)) ∈ events →
    ∃ c C ihs, w.read.slots[s.val]? = some (.minor c C ihs) ∧
      ihs[l.val]? = some (field.val, cls.val)
  classes : ∀ {c ind lvls ds np ni member nc ty},
    ((232, [b, first, c, ind, lvls, ds, np, ni, member, nc, ty]), (1 : F)) ∈ events →
    rows.ind c.val = d.slot ind ∧ rows.lvls c.val = Arrays.readLevels traces lvls ∧
    rows.ds c.val = Arrays.readArray d traces ds ∧ rows.numParams c.val = np.val ∧
    rows.numIndices c.val = ni.val ∧ rows.member c.val = member.val ∧ rows.numCtors c.val = nc.val
  ctors : ∀ {c j slot nf}, ((233, [b, first, c, j, slot, nf]), (1 : F)) ∈ events →
    rows.ctor c.val j.val = (d.slot slot, nf.val)

/-- Lookups in the view and walk families, at the source view of the certificate. The
last two are the contract's readings of `NpContainerRes` (con-leche's `nestContainer`,
through `targetCtorsOf`) and of `NpCtorEntry` with result 1 (`nestCtorEntry`). -/
structure SourceReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (env : ConLeche.Env) : Prop where
  ind : ∀ {i u ty np ni all cs},
    ((241, [b, first, 0, i, u, ty, np, ni, all, cs]), (1 : F)) ∈ events →
    ∃ caps, env.find? (indexNames.constant (d.slot i)) =
      some (.indInfo ⟨indexNames.constant (d.slot i), formals u.val,
        encode (formals u.val) (readExpr d traces ty)⟩ caps) ∧
      caps.nparams = np.val ∧ exprLpb (readExpr d traces ty) ≤ u.val
  notInd : ∀ {i}, ((244, [b, first, i, 0]), (1 : F)) ∈ events →
    ∀ cv caps, env.find? (indexNames.constant (d.slot i)) ≠ some (.indInfo cv caps)
  container : ∀ {i np cs}, ((286, [b, first, i, np, cs]), (1 : F)) ∈ events →
    ∃ ctors, ConLeche.targetCtorsOf (ConLeche.mkFEnv env) (indexNames.constant (d.slot i)) =
        some (np.val, ctors) ∧
      readTerms indexNames d traces cs = ctors.map fun x => .const x.1.name []
  ctorEntry : ∀ {i slot np nf}, ((284, [b, first, i, slot, 1, np, nf]), (1 : F)) ∈ events →
    ∃ ci cv, env.find? (indexNames.constant (d.slot slot)) = some ci ∧
      ConLeche.nestCtorEntry (indexNames.constant (d.slot i)) ci = some (cv, np.val, nf.val)

/-- The block key is the array of the original members' names, in order: a list of names
is an array of constants without levels (`docs/nested-public/contract.md` §0, "Names"). -/
def BlockArray (d : Decoders) (traces : List (Option Trace)) (b : F) (p : PublicBlock) : Prop :=
  Arrays.readArray d traces b = p.original.members.map fun m => .const m.former.index []

theorem BlockArray.slots {d : Decoders} {traces : List (Option Trace)} {b : F} {p : PublicBlock}
    (block : BlockArray d traces b p) :
    Occur.readSlots d traces b = p.original.members.map (·.former.index) := by
  rw [Occur.readSlots, block, Occur.constantSlots, List.filterMap_map, ← List.filterMap_eq_map]
  rfl

/-- The inference bundle of the formers' view, whose code is 1. -/
def formerInfer {before : Context} {groups : List SourceGroup} (roles : Roles)
    (src : Sources before groups) (p : PublicBlock) : Infer.Bundle where
  source := before.1
  stage := (formerBundle roles src p).stage
  params := (formerBundle roles src p).formals
  view := (formerBundle roles src p).view
  large := p.original.large

theorem formerInfer_names {before : Context} {groups : List SourceGroup} (roles : Roles)
    (src : Sources before groups) (p : PublicBlock) :
    (formerInfer roles src p).names = blockNames p.original.large := rfl

/-- The layout checks of the K providers whose proofs these rules use. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  infer : Infer.HelperChecks key
  inference : Infer.checkInventory key = true
  spine : Spine.checkInventory key = true
  piAll : Tele.checkPiAll key = true
  openPis : Tele.checkOpen key = true
  instPis : Tele.checkInstPis key = true
  map : Close.checkMap key = true
  repF : Apps.checkRep key = true
  scope : Occur.checkScopeA key = true
  occAny : Occur.checkOccAny key = true
  occ : Occur.checkOcc key = true
  indMember : Occur.checkIndMember key = true
  levelEq : Compare.LevelChecks key

end VLean.K.Nested.Classes
