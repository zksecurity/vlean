import Proof.K.Nested.Close
import Proof.K.Nested.Occur
import Proof.K.Nested.Select.Fields
import Proof.K.Nested.Walk.Inventory
import Spec.Rules.Families.NestedPublicPositiveWalk
import Spec.Rules.Families.NestedPublicSites

/-! Premises of the walk interpretations.

`Lookups` lists the meaning of every helper request of the walk rules whose
providers are already interpreted. `lookups_of_checks` derives all of them
from the checked layouts of those providers. The remaining lookups leave the
walk family, or go to its later rules. `Outside` states the meaning of each of
them at the messages which are actually requested. None of its fields mentions
one of the nineteen buses of `Walk.Inventory`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Walk
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Select (name readL)
open Apart (Identity)

/-! ## Readings -/

/-- The names of the constants in an array. An entry which is no constant is
read as the anonymous name, so positions are kept. -/
noncomputable abbrev readNames (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (xs : F) :
    List ConLeche.Name :=
  Replace.readNames B.names (Arrays.withLevels d traces) traces xs

/-- The instantiation `c.{us} ds` read from its key term. -/
def keyOf (e : ConLeche.Expr) : ConLeche.NestKey :=
  match e.getAppFn with
  | .const n us => ⟨n, us, e.getAppArgs⟩
  | _ => default

/-- The natural number in a `bvar` entry. -/
def indexOf : ConLeche.Expr → Nat
  | .bvar i => i
  | _ => 0

/-- One frame hole, from its entries in the three parallel stack arrays: the
key term, the hole variable typed by its former, and the base index. -/
def holeOf (key hole base : ConLeche.Expr) : ConLeche.NestHole :=
  ⟨keyOf key, indexOf base, hole.fvarTypeD.piBinders.1.length⟩

/-- The frame stack, from the outside. -/
def holesOf : List ConLeche.Expr → List ConLeche.Expr → List ConLeche.Expr → List ConLeche.NestHole
  | key :: keys, hole :: holes, base :: bases => holeOf key hole base :: holesOf keys holes bases
  | _, _, _ => []

/-- The frame stack `prog`, innermost first, of the arrays `pK`, `pH`, `pB`. -/
noncomputable def readProg (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (pK pH pB : F) :
    List ConLeche.NestHole :=
  (holesOf (readA B d traces pK) (readA B d traces pH) (readA B d traces pB)).reverse

/-- The keys in progress. -/
noncomputable def readAct (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (act : F) :
    List ConLeche.NestKey :=
  (readA B d traces act).map keyOf

/-- A field kind from its code `c + 8 t`. -/
def kindOf (code : Nat) : ConLeche.NestFieldKind :=
  match code % 8 with
  | 0 => .ordinary
  | 1 => .recursive (code / 8)
  | 2 => .reflexive (code / 8)
  | 3 => .inProgress
  | 4 => .nested false
  | _ => .nested true

/-- The field kinds of a telescope, stored as `bvar code` entries. -/
noncomputable def readKinds (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (ks : F) :
    List ConLeche.NestFieldKind :=
  (readA B d traces ks).map fun e => kindOf (indexOf e)

/-- The constructors named by an array, looked up in `table`. -/
noncomputable def readCtors (table : ConLeche.Name → ConLeche.ConstantVal × Nat) (B : Bundle)
    (d : Decoders) (traces : List (Option Trace)) (cs : F) : List (ConLeche.ConstantVal × Nat) :=
  (readNames B d traces cs).map table

/-- A frame's group, from the parallel arrays of its names and types. -/
noncomputable def readGroup (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (gN gT : F) :
    List (ConLeche.Name × ConLeche.Expr) :=
  (readNames B d traces gN).zip (readA B d traces gT)

/-- The three stack arrays are parallel and every key is an applied constant.
The walk rules copy the arrays without a check of this. It holds for the empty
stack, and the frame rule keeps it. -/
structure Stack (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (pK pH pB : F) : Prop where
  holes : (readA B d traces pH).length = (readA B d traces pK).length
  bases : (readA B d traces pB).length = (readA B d traces pK).length
  keyed : ∀ x ∈ readA B d traces pK, ∃ n us, x.getAppFn = .const n us

/-! ## Interpreted helpers -/

/-- Checked layouts of the helper providers. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  apart : Apart.HelperChecks key
  apps : Judgment.Quotient.checkApps key = true
  occ : Occur.checkOcc key = true
  occAny : Occur.checkOccAny key = true
  bocc : Occur.checkBOcc key = true
  wsc : Occur.checkWsc key = true
  wscA : Occur.checkWscA key = true
  scopeA : Occur.checkScopeA key = true
  drop : Tele.checkDrop key = true
  strip : Tele.checkStrip key = true
  piAll : Tele.checkPiAll key = true
  instPis : Tele.checkInstPis key = true
  fvars : Tele.checkFvarSeq key = true
  repApps : Replace.checkApps key = true
  repPh : Replace.checkPh key = true
  close : Close.checkClose key false = true
  map : Close.MapChecks key

/-- The meaning of every helper request of the walk rules. -/
structure Lookups (events : List Event) (d : Decoders) (traces : List (Option Trace)) (B : Bundle) :
    Prop where
  slots : Function.Injective d.slot
  /-- `Get`, bus 8. -/
  get : ∀ {xs j x : F}, Unit events 8 [xs, j, x] →
    (readA B d traces xs)[j.val]? = some (readE B d traces x)
  /-- `Get`, bus 8, at an array of constants. -/
  getName : ∀ {xs j x : F}, Unit events 8 [xs, j, x] →
    (readNames B d traces xs)[j.val]? =
      some (Replace.entryName B.names (readExpr (Arrays.withLevels d traces) traces x))
  /-- `Spine`, bus 15. -/
  spine : ∀ {e head args : F}, Unit events 15 [e, head, args] →
    (readE B d traces e).getAppFn = readE B d traces head ∧
      (readE B d traces e).getAppArgs = readA B d traces args
  /-- `IndMember`, bus 46. -/
  member : ∀ {s xs b : F}, Unit events 46 [s, xs, b] →
    b = Occur.bit ((readNames B d traces xs).contains (name d s))
  /-- `Concat`, bus 60. -/
  concat : ∀ {xs ys out : F}, Unit events 60 [xs, ys, out] →
    readA B d traces out = readA B d traces xs ++ readA B d traces ys
  concatNames : ∀ {xs ys out : F}, Unit events 60 [xs, ys, out] →
    readNames B d traces out = readNames B d traces xs ++ readNames B d traces ys
  /-- `Apps`, bus 61. -/
  apps : ∀ {f xs out : F}, Unit events 61 [f, xs, out] →
    readE B d traces out = ConLeche.Expr.mkAppN (readE B d traces f) (readA B d traces xs)
  /-- `ArrayReverse`, bus 108. -/
  reverseNames : ∀ {xs out : F}, Unit events 108 [xs, out] →
    readNames B d traces out = (readNames B d traces xs).reverse
  /-- `NpInst1`, bus 165. -/
  inst : ∀ {e x out : F}, Unit events 165 [e, x, 0, out] →
    readE B d traces out = (readE B d traces e).instantiate1 (readE B d traces x)
  /-- `NpAbs1`, bus 170. -/
  abs : ∀ {e i out : F}, Unit events 170 [e, i, 0, out] →
    readE B d traces out = (readE B d traces e).abstract1 i.val
  /-- `NpCloseT`, bus 172. -/
  close : ∀ {ds i body out : F}, Unit events 172 [ds, 0, i, body, out] →
    readE B d traces out =
      ConLeche.closeTelescope (readA B d traces ds) i.val (readE B d traces body)
  /-- `NpLInst`, bus 174. -/
  linst : ∀ {e us out : F}, Unit events 174 [e, us, out] →
    Substitution.readTerm d traces out =
      Substitution.substExpr (Substitution.positionalLookup (Arrays.readLevels traces us))
        (Substitution.readTerm d traces e)
  /-- `NpMap`, bus 175, at the operation 12 from index 0. -/
  holes : ∀ {hi ea la xs out : F}, Unit events 175 [12, hi, 0, 0, ea, la, xs, out] →
    readA B d traces ea = [] →
    readA B d traces out = (readA B d traces xs).mapIdx fun i x => .fvar (hi.val + i) x
  /-- `NpRepF`, bus 176, at a table without absent entries. -/
  repF : ∀ {e table out : F}, Unit events 176 [e, table, out] → .bvar 0 ∉ readA B d traces table →
    readE B d traces out =
      (readE B d traces e).replaceFVars fun i => (readA B d traces table)[i]?
  /-- `NpRepApps`, bus 179. -/
  repApps : ∀ {e xs us b n out : F}, Unit events 179 [e, xs, us, b, n, out] →
    readE B d traces out = (readE B d traces e).replaceApps
      (ConLeche.nestCanonSub (readNames B d traces xs) (readL B traces us) n.val) b.val n.val
  /-- `NpOcc`, bus 181, at an array of constants. -/
  occ : ∀ {e xs lo hi b : F}, Unit events 181 [e, xs, lo, hi, b] →
    .anonymous ∉ readNames B d traces xs →
    b = Occur.bit ((readE B d traces e).nestOcc (readNames B d traces xs) lo.val hi.val)
  /-- `NpOccAny`, bus 182, at index 0 and an array of constants. -/
  occAny : ∀ {es xs lo hi b : F}, Unit events 182 [es, xs, lo, hi, 0, b] →
    .anonymous ∉ readNames B d traces xs →
    b = Occur.bit ((readA B d traces es).any
      (ConLeche.Expr.nestOcc (readNames B d traces xs) lo.val hi.val))
  /-- `NpBOcc`, bus 186. -/
  bocc : ∀ {e i b : F}, Unit events 186 [e, i, b] →
    b = Occur.bit ((readE B d traces e).hasLooseBVarB i.val)
  /-- `NpWscA`, bus 189, at index 0. -/
  wscA : ∀ {xs depth : F}, Unit events 189 [xs, depth, 0] →
    ∀ x ∈ readA B d traces xs, ConLeche.Expr.WScoped depth.val x
  /-- `NpNeq`, bus 193. -/
  neq : ∀ {x y : F}, Unit events 193 [x, y] → (readE B d traces x == readE B d traces y) = false
  /-- `NpScopeA`, bus 196, at index 0. -/
  scopeA : ∀ {xs depth : F}, Unit events 196 [xs, depth, 0] →
    ∀ x ∈ readA B d traces xs, x.bvarB = 0 ∧ x.fvarB ≤ depth.val
  /-- `NpTake`, bus 197. -/
  take : ∀ {xs n ys : F}, Unit events 197 [xs, n, ys] →
    readA B d traces ys = (readA B d traces xs).take n.val
  /-- `NpDropL`, bus 198. -/
  drop : ∀ {xs n ys : F}, Unit events 198 [xs, n, ys] →
    readA B d traces ys = (readA B d traces xs).drop n.val
  dropNames : ∀ {xs n ys : F}, Unit events 198 [xs, n, ys] →
    readNames B d traces ys = (readNames B d traces xs).drop n.val
  /-- `NpStrip`, bus 199. -/
  strip : ∀ {e n ds body : F}, Unit events 199 [e, n, ds, body] →
    (readE B d traces e).stripPis n.val = some (readA B d traces ds, readE B d traces body)
  /-- `NpPiAll`, bus 201. -/
  piAll : ∀ {e n ds res : F}, Unit events 201 [e, n, ds, res] →
    (readE B d traces e).piBinders = (readA B d traces ds, readE B d traces res) ∧
      n.val = (readA B d traces ds).length
  /-- `NpInstPis`, bus 203. -/
  instPis : ∀ {xs e out : F}, Unit events 203 [xs, e, out] →
    ConLeche.instPisWith (readA B d traces xs) (readE B d traces e) = some (readE B d traces out)
  /-- `NpFvarSeq`, bus 206, from base 0. -/
  fvars : ∀ {xs : F}, Unit events 206 [xs, 0] →
    readA B d traces xs = ConLeche.nestPhs (readA B d traces xs).length
  /-- `ClEq`, bus 214, at the result `true`. -/
  equiv : ∀ {l r : F}, Unit events 214 [l, r, 2] →
    ConLeche.Level.isEquiv (level B.names (Levels.read traces l))
      (level B.names (Levels.read traces r)) = some true

/-! ## Lookups outside the family -/

/-- The lookups of the walk rules in the other certificate families and in the
later walk rules, for one certificate key `(block, first)`. The bundle `B` is
the former bundle (index 1), `ctx` is the positivity context, `P` the row
predicate, and `table` gives the constructor records. -/
structure Outside (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (ctx : ConLeche.NestCtx)
    (table : ConLeche.Name → ConLeche.ConstantVal × Nat) (P : ConLeche.NestCtorNf → Prop) : Prop where
  /-- Lookups of the inference family at bundle 1, with the head normal forms
  of bus 257. -/
  infer : Infer.Reads events d traces block first 1 B
  /-- `NpHdr`, bus 222. -/
  counts : ∀ {q nu np large members nr na ns nc nmin nrt nt rp sort isProp rec : F},
    Unit events 222 [block, first, q, nu, np, large, members, nr, na, ns, nc, nmin, nrt, nt, rp,
      sort, isProp, rec] →
    np.val = ctx.nP ∧ level B.names (Levels.read traces sort) = ctx.sort
  /-- `NpHdrA`, bus 223. -/
  arrays : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F},
    Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names,
      recs, apps] →
    readNames B d traces names = ctx.names
  named : .anonymous ∉ ctx.names
  /-- `NpMem`, bus 226. -/
  members : ∀ {t slot nIdx nCtors ty tyR : F},
    Unit events 226 [block, first, t, slot, nIdx, nCtors, ty, tyR] →
    ctx.nIdxs[t.val]? = some nIdx.val
  /-- `NpViewInd`, bus 241, at the source view. -/
  family : ∀ {i u ty np ni all ctors : F},
    Unit events 241 [block, first, 0, i, u, ty, np, ni, all, ctors] →
    ∃ (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps),
      ctx.find? (name d i) = some (.indInfo cv caps) ∧ cv.levelParams.length = u.val ∧
      cv.levelParams.Nodup ∧ cv.type = encode cv.levelParams (Substitution.readTerm d traces ty) ∧
      Core.exprLpb (Substitution.readTerm d traces ty) ≤ u.val ∧
      caps.all = readNames B d traces all
  /-- `NpFCtor`, bus 245. -/
  ctor : ∀ {i u ty np nf : F}, Unit events 245 [block, first, i, u, ty, np, nf] →
    (table (name d i)).1.name = name d i ∧ (table (name d i)).2 = nf.val ∧
      (table (name d i)).1.levelParams.length = u.val ∧ (table (name d i)).1.levelParams.Nodup ∧
      (table (name d i)).1.type =
        encode (table (name d i)).1.levelParams (Substitution.readTerm d traces ty) ∧
      Core.exprLpb (Substitution.readTerm d traces ty) ≤ u.val
  /-- `NpNorm`, bus 260. -/
  norm : ∀ {h e nf : F}, Unit events 260 [block, first, 1, h, e, nf] →
    NormalAt B.stage B.params B.view (readE B d traces e) (readE B d traces nf)
  /-- `NpContainerRes`, bus 286. -/
  container : ∀ {i np cs : F}, Unit events 286 [block, first, i, np, cs] →
    ConLeche.nestContainer ctx (name d i) = some (np.val, readCtors table B d traces cs)
  /-- `NpCtorNf`, bus 291. -/
  ctorNf : ∀ {pK pH pB hi us ds i nds cur rds rty : F},
    Unit events 291 [block, first, pK, pH, pB, hi, us, ds, i, nds, cur, rds, rty] →
    Stack B d traces pK pH pB → ∀ cv : ConLeche.ConstantVal, cv.name = name d i →
    ConLeche.nestCtorNf ctx (readProg B d traces pK pH pB) hi.val (readL B traces us)
        (readA B d traces ds) cv (readA B d traces nds) (readE B d traces cur) =
      ⟨name d i, readL B traces us, readA B d traces rds, readE B d traces rty⟩
  /-- `NpRow`, bus 307. -/
  row : ∀ {i us ds ty : F}, Unit events 307 [block, first, i, us, ds, ty] →
    P ⟨name d i, readL B traces us, readA B d traces ds, readE B d traces ty⟩

end VLean.K.Nested.Walk
