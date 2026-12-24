import Proof.K.Nested.Close.Map
import Proof.K.Nested.Occur
import Proof.K.Nested.Replace
import Proof.K.Nested.RootWalk.Contains
import Proof.K.Nested.RootWalk.Inventory
import Proof.K.Nested.Select.Fields
import Spec.Rules.Families.NestedPublicRelaxedCertificate

/-! Premises of the interpretations of the last 39 walk rules. Helper families
whose providers are already interpreted are used through their checked layouts.
The remaining lookups leave the eighteen buses 284 to 286 and 290 to 304.
`Outside`, `Views` and `Walk` state the meaning of each of them at the messages
which are actually requested. None of their fields mentions one of those
eighteen buses, and none of them states a conclusion of this family. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl Expressions CoreSoundness
open Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Infer (Bundle Unit readE readA)
open Select (name readL)

/-- The data of the certificate which the walk refers to: the block with its
canonical parameters and the earlier declarations, the member holes, the
recursor classes, the row predicate of the walk, and the constructors which
the walk looks up by name. -/
structure Block where
  shape : ConLeche.BlockShape
  params : List ConLeche.Expr
  find? : ConLeche.Name → Option ConLeche.ConstantInfo
  holes : List ConLeche.Expr
  classes : List ConLeche.TargetMajor
  rows : ConLeche.NestCtorNf → Prop
  table : ConLeche.Name → Option (ConLeche.ConstantVal × Nat)

/-- The positivity context of the block. -/
def Block.ctx (K : Block) : ConLeche.NestCtx := K.shape.nestCtx K.params K.find?

theorem hiAt_eq (K : Block) (n : Nat) :
    K.ctx.hiAt n = K.shape.nP + K.shape.memberNames.length + n := rfl

/-- The block's own levels. -/
abbrev Block.levels (K : Block) : List ConLeche.Level := K.shape.lps.map .param

/-- A constructor type at the block's own levels. -/
abbrev Block.typeOf (K : Block) (x : ConLeche.ConstantVal × Nat) : ConLeche.Expr :=
  x.1.type.instantiateLevelParams x.1.levelParams K.levels

/-- The constructor lookup of the walk finds the block's own constructors. -/
def Block.Own (K : Block) : Prop :=
  ∀ M ∈ K.shape.members, ∀ x ∈ M.ctors, K.table x.1.name = some x

/-- A list of free variables. `NpRepF` treats `bvar 0` as an absent table
entry, which such a list does not contain. -/
def Openers (xs : List ConLeche.Expr) : Prop := ∀ x ∈ xs, ∃ i ty, x = .fvar i ty

/-- The names denoted by an array of constants. -/
noncomputable abbrev readN (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (xs : F) :
    List ConLeche.Name :=
  Replace.readNames B.names (Arrays.withLevels d traces) traces xs

/-- The lookups of the walk rules in the inference and header families, for
one certificate key `(block, first)`, with the former bundle `B`. -/
structure Outside (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (K : Block) : Prop where
  /-- Lookups of the inference family at bundle 1. -/
  infer : Infer.Reads events d traces block first 1 B
  /-- `NpHdr`, bus 222. -/
  counts : ∀ {q nu np large members nr na ns nc nmin nrt nt rp sort isProp rec : F},
    Unit events 222 [block, first, q, nu, np, large, members, nr, na, ns, nc, nmin, nrt, nt, rp,
      sort, isProp, rec] →
    K.shape.nP = np.val ∧
      K.shape.lps = Occur.paramNames B.names large.val (large + nu).val ∧
      K.shape.resSort = level B.names (Levels.read traces sort) ∧
      isProp = Occur.bit (ConLeche.Level.isEquiv K.shape.resSort .zero == some true)
  /-- `NpHdrA`, bus 223. -/
  header : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F},
    Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names,
      recs, apps] →
    readA B d traces ps = K.params ∧ readA B d traces holes = K.holes ∧
      readA B d traces phs = ConLeche.nestPhs K.shape.nP ∧
      Occur.readNames B.names (Arrays.withLevels d traces) traces names = K.shape.memberNames ∧
      readN B d traces names = K.shape.memberNames ∧
      readL B traces shLv = K.levels
  /-- `NpMem`, bus 226. -/
  member : ∀ {t slot nIdx nCtors ty tyR : F},
    Unit events 226 [block, first, t, slot, nIdx, nCtors, ty, tyR] →
    ∃ M, K.shape.members[t.val]? = some M ∧ M.cvT.name = name d slot ∧
      M.ctors.length = nCtors.val ∧ readE B d traces tyR = M.cvT.type
  /-- `NpCtorE`, bus 227. -/
  ctor : ∀ {t j slot nF ty tyR : F},
    Unit events 227 [block, first, t, j, slot, nF, ty, tyR] →
    ∃ M x, K.shape.members[t.val]? = some M ∧ M.ctors[j.val]? = some x ∧
      x.1.name = name d slot ∧ x.2 = nF.val ∧ readE B d traces tyR = K.typeOf x
  /-- `NpCtorList`, bus 252, at a member of the block. -/
  ctorList : ∀ {slot j cs : F}, Unit events 252 [slot, j, cs] →
    ∀ M ∈ K.shape.members, M.cvT.name = name d slot → M.ctors.length = j.val →
      readN B d traces cs = M.ctors.map (·.1.name)
  /-- `NpCls`, bus 232. -/
  cls : ∀ {i ind lvls ds nPc nIdx mem nCtors formerTy : F},
    Unit events 232 [block, first, i, ind, lvls, ds, nPc, nIdx, mem, nCtors, formerTy] →
    ∃ M, K.classes[i.val]? = some M ∧ M.ind = name d ind ∧ readL B traces lvls = M.lvls ∧
      readA B d traces ds = M.ds ∧ M.nPc = nPc.val

/-- The declaration lookups of the container rules, at the view before the
block (level 0). -/
structure Views (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (find? : ConLeche.Name → Option ConLeche.ConstantInfo) : Prop where
  /-- `NpViewInd`, bus 241. -/
  ind : ∀ {i u ty np ni all ctors : F},
    Unit events 241 [block, first, 0, i, u, ty, np, ni, all, ctors] →
    ∃ (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps),
      find? (name d i) = some (.indInfo cv caps) ∧ caps.nparams = np.val ∧
      caps.ctors = readN B d traces ctors
  /-- `NpViewCtor`, bus 242. -/
  ctor : ∀ {i u ty np nf parent : F},
    Unit events 242 [block, first, 0, i, u, ty, np, nf, parent] →
    ∃ (cv : ConLeche.ConstantVal) (parent' : ConLeche.Name),
      find? (name d i) = some (.ctorInfo cv np.val nf.val parent') ∧
      cv.type = encode cv.levelParams (readExpr (Arrays.withLevels d traces) traces ty)
  /-- `NpViewNot` at the constructor tag, bus 244. -/
  notCtor : ∀ {i : F}, Unit events 244 [block, first, i, 2] →
    ∀ cv np nf parent, find? (name d i) ≠ some (.ctorInfo cv np nf parent)

/-- The lookups in the first half of the walk family. The three walk buses are
read at an empty stack, the only stack which the rules of this file request. -/
structure Walk (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (K : Block) : Prop where
  /-- `NpWalkTele`, bus 271. -/
  tele : ∀ {h n act pK pH pB base nF j cur ks nds res : F},
    Unit events 271 [block, first, h, n, act, pK, pH, pB, base, nF, j, cur, ks, nds, res] →
    readA B d traces act = [] → readA B d traces pK = [] → readA B d traces pH = [] →
    readA B d traces pB = [] →
    ∃ kinds, WalkAt B.source B.stage B.params B.view K.rows K.ctx n.val
      (.tele [] [] base.val nF.val j.val (readE B d traces cur) kinds (readA B d traces nds)
        (readE B d traces res))
  /-- `NpWalkCtors`, bus 272. -/
  ctors : ∀ {h n act pK pH pB hi us ds names holes cs j : F},
    Unit events 272 [block, first, h, n, act, pK, pH, pB, hi, us, ds, names, holes, cs, j] →
    readA B d traces act = [] → readA B d traces pK = [] → readA B d traces pH = [] →
    readA B d traces pB = [] →
    Openers (readA B d traces holes) →
    ∀ L, ((readN B d traces cs).drop j.val).mapM K.table = some L →
      WalkAt B.source B.stage B.params B.view K.rows K.ctx n.val
        (.ctors [] [] hi.val (readL B traces us) (readA B d traces ds)
          (readN B d traces names)
          (readA B d traces holes) L)
  /-- `NpWalkFrame`, bus 273. -/
  frame : ∀ {h n act pK pH pB us ds gN gT : F},
    Unit events 273 [block, first, h, n, act, pK, pH, pB, us, ds, gN, gT] →
    readA B d traces act = [] → readA B d traces pK = [] → readA B d traces pH = [] →
    readA B d traces pB = [] →
    ∃ grp : List (ConLeche.Name × ConLeche.Expr),
      grp.map (·.1) = readN B d traces gN ∧
      grp.map (·.2) = readA B d traces gT ∧
      WalkAt B.source B.stage B.params B.view K.rows K.ctx n.val
        (.frame [] [] (readL B traces us) (readA B d traces ds) grp)
  /-- `NpSites`, bus 280. -/
  sites : ∀ {fvs fuel i : F}, Unit events 280 [block, first, fvs, fuel, i] →
    ∀ l, i.val ≤ l → ∀ field, (readA B d traces fvs)[l]? = some field →
      literalSite K.ctx fuel.val (K.ctx.hiAt 0 + l) field.fvarTypeD = true
  /-- `NpInstLit`, bus 281. -/
  instLit : ∀ {hi i us ds nI cty : F}, Unit events 281 [block, first, hi, i, us, ds, nI, cty] →
    InstLit K.ctx hi.val ⟨name d i, readL B traces us, readA B d traces ds⟩ nI.val
      (readE B d traces cty)
  /-- `NpCrest`, bus 289, at free variables. -/
  crest : ∀ {names us ds holes cty out : F},
    Unit events 289 [block, first, names, us, ds, holes, cty, out] →
    Openers (readA B d traces ds) → Openers (readA B d traces holes) →
    ConLeche.nestCrest (readN B d traces names)
      (readL B traces us) (readA B d traces ds) (readA B d traces holes) (readE B d traces cty) =
      some (readE B d traces out)

/-- A strict bound from the range check of the predecessor of a difference. -/
theorem lt_of_gap {left right gap : F} (small : left.val < 2 ^ 28) (range : gap.val < 2 ^ 28)
    (same : gap = right - (1 + left)) : left.val < right.val := by
  have next := valAddOne small
  have sum : (1 + left) + gap = right := by grind
  have val := congrArg Fin.val sum
  rw [Fin.val_add, next, Nat.mod_eq_of_lt (by omega)] at val
  omega

/-- A difference with a range check is the difference of the values. -/
theorem gap_val {left right gap : F} (small : left.val < 2 ^ 29) (range : gap.val < 2 ^ 28)
    (same : gap = right - left) : left.val + gap.val = right.val := by
  have sum : left + gap = right := by grind
  have val := congrArg Fin.val sum
  rwa [Fin.val_add, Nat.mod_eq_of_lt (by omega)] at val

theorem val_add_three {x y z : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) (hz : z.val < 2 ^ 28) :
    (x + y + z).val = x.val + y.val + z.val := by
  have base : (x + y).val = x.val + y.val := by rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, base, Nat.mod_eq_of_lt (by omega)]

/-- Checked layouts of the helper providers. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  apart : Apart.HelperChecks key
  contains : checkContains key = true
  apps : Judgment.Quotient.checkApps key = true
  occ : Occur.checkOcc key = true
  piDomsOcc : Occur.checkPiDomsOcc key = true
  depth : Occur.checkDepth key = true
  levelIn : Occur.checkLvIn key = true
  levelArrayIn : Occur.checkLvInA key = true
  paramsIn : Occur.checkLpIn key = true
  strip : Tele.checkStrip key = true
  piAll : Tele.checkPiAll key = true
  open_ : Tele.checkOpen key = true
  instPis : Tele.checkInstPis key = true
  close : Close.checkClose key false = true
  range : Lift.checkRange key = true
  map : Close.checkMap key = true
  repApps : Replace.checkApps key = true
  placeholders : Replace.checkPh key = true

/-! ## Array readings -/

theorem drop_eq_cons {α : Type} {xs : List α} {j : Nat} {e : α} (entry : xs[j]? = some e) :
    xs.drop j = e :: xs.drop (j + 1) := by
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp entry
  rw [List.drop_eq_getElem_cons inside, found]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {m : LevelNorm.Member} {r : Frame}

theorem names_get (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {xs j x : F} (sent : Unit events 8 [xs, j, x]) :
    (readN B d traces xs)[j.val]? =
      some (Replace.entryName B.names (readExpr (Arrays.withLevels d traces) traces x)) := by
  have found := lookupExpr (Arrays.get store.batch store.arrays checks.apart.infer.get sent
    (readExpr (Arrays.withLevels d traces) traces))
  change (Arrays.readArray (Arrays.withLevels d traces) traces xs)[j.val]? = _ at found
  simp [readN, Replace.readNames, List.getElem?_map, found]

theorem terms_get (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {xs j x : F} (sent : Unit events 8 [xs, j, x]) :
    (readA B d traces xs)[j.val]? = some (readE B d traces x) := by
  have found := lookupExpr (Arrays.get store.batch store.arrays checks.apart.infer.get sent
    (readExpr (Arrays.withLevels d traces) traces))
  change (Arrays.readArray (Arrays.withLevels d traces) traces xs)[j.val]? = _ at found
  simp [readA, readE, Shift.readTerm, Shift.readTerms, List.getElem?_map, found]

theorem names_concat
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {xs ys out : F} (sent : Unit events 60 [xs, ys, out]) :
    readN B d traces out = readN B d traces xs ++ readN B d traces ys := by
  have read := Judgment.Stuck.readsConcat store checks.apart.infer.concat sent
  simp only [readN, Replace.readNames, read, List.map_append]

theorem terms_concat
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {xs ys out : F} (sent : Unit events 60 [xs, ys, out]) :
    readA B d traces out = readA B d traces xs ++ readA B d traces ys := by
  have read := Judgment.Stuck.readsConcat store checks.apart.infer.concat sent
  simp only [readA, Shift.readTerms, read, List.map_append]

/-- Replacing whole member applications is con-leche's `nestCanonSub`. -/
theorem replaceApps_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (slots : Function.Injective d.slot) {e names us n out : F}
    (sent : Unit events 179 [e, names, us, 0, n, out]) :
    readE B d traces out = (readE B d traces e).replaceApps
      (ConLeche.nestCanonSub (readN B d traces names) (readL B traces us) n.val) 0 n.val :=
  Replace.npRepApps_of_request store checks.repApps checks.placeholders checks.apart.infer.get
    checks.apart.infer.take checks.apart.infer.concat
    (Replace.memberReads_of_inventory store checks.apart.member slots) checks.apart.infer.levels
    checks.apart.levelNeq checks.apart.infer.levelConcat checks.apart.levelArrayNeq rfl rfl B.names
    (Apart.bundle_constants B) (Apart.bundle_levels_injective B) sent

/-- Closing a telescope is con-leche's `closeTelescope`. -/
theorem close_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {ds i body out : F} (sent : Unit events 172 [ds, 0, i, body, out]) :
    readE B d traces out =
      ConLeche.closeTelescope (readA B d traces ds) i.val (readE B d traces body) := by
  have read := Close.npClose_of_request store false checks.close checks.apart.infer.get checks.range
    B.names (by exact sent)
  rw [readE, read, ← Core.Families.Nested.PublicCheck.closeAt_tele]
  rfl

theorem names_length
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Judgment.Normal.Active params events m r) {start : Nat}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads) :
    (readN B d traces (cell r.cur start)).length = (cell r.cur (start+4)).val ∧
      (cell r.cur (start+4)).val < 2 ^ 28 := by
  have h := Apart.array_length (B := B) store live mem
  exact ⟨by simpa [readN, readA, Shift.readTerms] using h.1, h.2⟩

theorem array_empty
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Judgment.Normal.Active params events m r) {start : Nat}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads)
    (off : LevelNorm.on m.selector (.cur (start+1)) ∈ m.zeros) :
    Arrays.readArray (Arrays.withLevels d traces) traces (cell r.cur start) = [] :=
  Judgment.Stuck.array_nil live store mem (live.poly off)

/-- An array record whose predecessor is empty holds one entry. -/
theorem array_single
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Judgment.Normal.Active params events m r) {start prior entry : Nat}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads)
    (tag : LevelNorm.eq m.selector (start+1) (.lit 1) ∈ m.zeros)
    (prev : LevelNorm.eq m.selector (start+2) (.cur prior) ∈ m.zeros)
    (last : LevelNorm.eq m.selector (start+3) (.cur entry) ∈ m.zeros)
    (empty : Arrays.readArray (Arrays.withLevels d traces) traces (cell r.cur prior) = []) :
    Arrays.readArray (Arrays.withLevels d traces) traces (cell r.cur start) =
      [readExpr (Arrays.withLevels d traces) traces (cell r.cur entry)] := by
  have snoc := Judgment.Stuck.array_snoc live store mem (live.column tag) (live.column prev)
    (live.column last)
  rw [snoc, empty, List.nil_append]

end VLean.K.Nested.RootWalk
