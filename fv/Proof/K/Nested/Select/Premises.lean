import Proof.K.Judgment.Quotient.Apps
import Proof.K.Nested.Apart
import Proof.K.Nested.Select.Inventory
import Proof.K.Nested.Tele
import Spec.Rules.Families.NestedPublicRelaxedCertificate

/-! Premises of the selection interpretations. Helper families whose providers
are already interpreted are used through their checked layouts. The remaining
lookups leave the selection family. `Outside`, `Views` and `Rows` state the
meaning of each of them at the messages which are actually requested. None of
their fields mentions one of the seventeen selection buses 307 to 323. -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Apart (Header)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The constant denoted by a slot. -/
abbrev name (d : Decoders) (slot : F) : ConLeche.Name := indexNames.constant (d.slot slot)

/-- The positional levels denoted by a level array. -/
noncomputable abbrev readL (B : Bundle) (traces : List (Option Trace)) (us : F) : List ConLeche.Level :=
  (Arrays.readLevels traces us).map (level B.names)

/-- Facts about the generator input which do not mention a circuit row. Each
of them is a field of `RelaxedCertificate`, or follows from one. -/
structure Generator (H : Header) (g : ConLeche.ClassGen) : Prop where
  /-- The header classes are the generator's classes, up to the recorded rows. -/
  agree : H.classes.map stripM = g.cls.map stripM
  /-- The two class tables list the same constructors. -/
  ctors : ∀ i, (g.ctors.getD i []).map (·.cv.name) =
    (H.classes.getD i default).ctors.map (·.1.name)
  /-- A class has no two constructors of one name. -/
  distinct : ∀ i, ((g.ctors.getD i []).map (·.cv.name)).Nodup
  kinds : ∀ i, ∀ x ∈ g.ctors.getD i [], x.kinds.length = x.nF

/-- The lookups of the selection rules in the inference, stage and header
families, for one certificate key `(block, first)`. Apart from the longer
class entry these are the premises of the apartness family. -/
structure Outside (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (H : Header) : Prop where
  infer : Infer.Reads events d traces block first 2 B
  /-- `NpHdrA`, bus 223. -/
  header : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F},
    Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names,
      recs, apps] →
    readA B d traces ps = H.pfvs ∧
      readA B d traces tHoles = ConLeche.targetHoles H.formerTys H.pfvs.length ∧
      Replace.readNames B.names (Arrays.withLevels d traces) traces names = H.shape.memberNames ∧
      readL B traces shLv = H.shape.lps.map .param
  openers : .bvar 0 ∉ H.pfvs
  /-- `NpCls`, bus 232. -/
  cls : ∀ {i ind lvls ds nPc nIdx mem nCtors formerTy : F},
    Unit events 232 [block, first, i, ind, lvls, ds, nPc, nIdx, mem, nCtors, formerTy] →
    ∃ M, H.classes[i.val]? = some M ∧ M.ind = name d ind ∧ readL B traces lvls = M.lvls ∧
      readA B d traces ds = M.ds ∧ M.nPc = nPc.val ∧ M.ctors.length = nCtors.val ∧ M.pfvs = H.pfvs
  /-- `NpStage` at stage 2 with the family flag, bus 246. -/
  stage : ∀ {slot : F}, Unit events 246 [block, first, 2, slot, 1] →
    ∃ arity template provider, B.stage.1.constType (d.slot slot) arity template provider ∧
      B.stage.2.isInd (d.slot slot) = true
  /-- `NpNonProof` at bundle 2 with result 1, bus 261. -/
  nonProof : ∀ {e : F}, Unit events 261 [block, first, 2, e, 1] →
    nonProofHead B.view (readE B d traces e) = true
  /-- `NpEndsSort` with result 1, bus 262. -/
  endsSort : ∀ {e : F}, Unit events 262 [e, 1] → endsInSort (readE B d traces e) = true
  /-- `NpLS`, bus 266. -/
  levelShape : ∀ {x y : F}, Unit events 266 [x, y] →
    LevelShape (readE B d traces x) (readE B d traces y)

/-- The declaration lookups of the alias rules, at the view of the bundle. The
rules check the level bound 2 of the constructor-row view themselves. -/
structure Views (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (view : ConLeche.Env) : Prop where
  /-- `NpViewDefn`, bus 243. -/
  defn : ∀ {lvl i u ty value : F}, Unit events 243 [block, first, lvl, i, u, ty, value] →
    lvl.val ≤ 2 →
    ∃ (cv : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint),
      view.find? (name d i) =
        some (.defnInfo cv (encode cv.levelParams (readExpr d traces value)) hint) ∧
      cv.levelParams.length = u.val ∧ cv.type = encode cv.levelParams (readExpr d traces ty) ∧
      Core.exprLpb (readExpr d traces ty) ≤ u.val
  /-- `NpViewInd`, bus 241. -/
  ind : ∀ {lvl i u ty np ni all ctors : F},
    Unit events 241 [block, first, lvl, i, u, ty, np, ni, all, ctors] → lvl.val ≤ 2 →
    ∃ (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps),
      view.find? (name d i) = some (.indInfo cv caps) ∧ cv.levelParams.length = u.val ∧
      cv.type = encode cv.levelParams (readExpr d traces ty) ∧
      Core.exprLpb (readExpr d traces ty) ≤ u.val
  /-- `NpViewNot` at the definition tag, bus 244. -/
  notDefn : ∀ {i : F}, Unit events 244 [block, first, i, 3] →
    ∀ cv value hint, view.find? (name d i) ≠ some (.defnInfo cv value hint)
  /-- `NpViewNot` at the family tag, bus 244. -/
  notInd : ∀ {i : F}, Unit events 244 [block, first, i, 0] →
    ∀ cv caps, view.find? (name d i) ≠ some (.indInfo cv caps)

/-- The lookups of the row rules in the header counts and the class tables. -/
structure Rows (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (H : Header) (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) :
    Prop where
  /-- `NpHdr`, bus 222. -/
  counts : ∀ {q nu np large members nr na ns nc nmin nrt nt rp sort isProp rec : F},
    Unit events 222 [block, first, q, nu, np, large, members, nr, na, ns, nc, nmin, nrt, nt, rp,
      sort, isProp, rec] →
    H.shape.nP = np.val ∧ H.shape.k = members.val ∧ H.classes.length = nc.val
  /-- `NpClsCtor`, bus 233. -/
  clsCtor : ∀ {i j slot nf : F}, Unit events 233 [block, first, i, j, slot, nf] →
    ∃ q, (H.classes.getD i.val default).ctors[j.val]? = some q ∧ q.1.name = name d slot
  /-- `NpGenCtor`, bus 234. -/
  genCtor : ∀ {i j slot nf tyD tyN s : F},
    Unit events 234 [block, first, i, j, slot, nf, tyD, tyN, s] →
    ∃ x ihs, (g.ctors.getD i.val [])[j.val]? = some x ∧ x.cv.name = name d slot ∧ x.nF = nf.val ∧
      x.tyN = readE B d traces tyN ∧
      ConLeche.classMinorSlot (m := ConLeche.CheckM) rd i.val x.cv.name = .ok (s.val, ihs)
  /-- `NpKind`, bus 235, at the two codes which the rules request. -/
  kind : ∀ {i j f code t tele : F}, Unit events 235 [block, first, i, j, f, code, t, tele] →
    ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
      (code = 0 → x.kinds[f.val]? = some .ordinary) ∧
      (code = 1 → x.kinds[f.val]? = some (.recursive t.val tele.val))
  /-- `NpFieldsOf` at field 0, bus 355: the field classification at the minor
  slot `s`. -/
  fields : ∀ {i j s fvs : F}, Unit events 355 [block, first, i, j, s, fvs, 0] →
    ∀ x ihs, (g.ctors.getD i.val [])[j.val]? = some x →
      ConLeche.classMinorSlot (m := ConLeche.CheckM) rd i.val x.cv.name = .ok (s.val, ihs) →
      ConLeche.classFieldsOf (m := ConLeche.CheckM) H.shape x.cv.name ihs 0 (readA B d traces fvs) =
        .ok x.kinds

/-- Checked layouts of the helper providers. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  apart : Apart.HelperChecks key
  erase : Apps.checkErase key = true
  occ : Occur.checkOcc key = true
  drop : Tele.checkDrop key = true
  strip : Tele.checkStrip key = true
  open_ : Tele.checkOpen key = true
  domains : Tele.checkPiDoms key = true
  fvars : Tele.checkFvarSeq key = true
  apps : Judgment.Quotient.checkApps key = true

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {H : Header} {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead}
  {block first : F} {m : Member} {r : Frame}

/-- The premises of the apartness family, once `NpPairLit` is interpreted. -/
theorem Outside.apart (reads : Outside events d traces block first B H)
    (pairLit : ∀ {a b : F}, Unit events 314 [block, first, a, b] →
      ParamPairLit B.view H.absM H.pfvs (readE B d traces a) (readE B d traces b)) :
    Apart.Reads events d traces block first B H where
  infer := reads.infer
  header := reads.header
  openers := reads.openers
  cls sent := by
    obtain ⟨M, found, _, levels, ds, _, _, openers⟩ := reads.cls sent
    exact ⟨M, found, levels, ds, openers⟩
  stage := reads.stage
  nonProof := reads.nonProof
  endsSort := reads.endsSort
  levelShape := reads.levelShape
  pairLit := pairLit

local notation "v" => cell r.cur

/-! ## Row readings -/

/-- `Spec::is_zero` under a gate, with the products kept in two columns. -/
theorem nonzero_of_gated (live : Active params events m r) {gate value : Swirl.Expr}
    {bit inverse right : Nat} (selected : total params r gate = 1)
    (inverted : on m.selector (.sub (.mul value (c inverse)) (c right)) ∈ m.zeros)
    (total' : (Swirl.Expr.mul (.mul (c m.selector) gate)
      (.sub (c right) (.add (k 1) (.mul (c bit) (k (-1)))))) ∈ m.zeros)
    (clear : (Swirl.Expr.mul (.mul (c m.selector) gate) (c bit)) ∈ m.zeros) :
    total params r value ≠ 0 := by
  have p := live.poly inverted
  have t := live.zero total'
  have z := live.zero clear
  simp only [total, live.live, selected, Fin.one_mul] at p t z
  have right' : cell r.cur right = 1 := by
    rw [z] at t
    grind
  intro zero
  rw [zero, Fin.zero_mul, right'] at p
  exact absurd p (by decide)

theorem request_of_gate (live : Active params events m r) {gate : Swirl.Expr} {bus : Nat}
    {message : List Swirl.Expr} (selected : total params r gate = 1)
    (mem : (⟨bus, message, .mul (c m.selector) gate, 1⟩ : Interaction) ∈ m.reads) :
    Unit events bus (message.map (total params r)) := by
  simpa only [emit, total, live.live, selected, Fin.one_mul] using live.send mem

theorem level_nil
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces)) {id prior entry len : F}
    {tail : List F} (sent : Unit events 6 (id :: 0 :: prior :: entry :: len :: tail)) :
    Arrays.readLevels traces id = [] := by
  have view := Arrays.view (b := .level) (id := id) (len := len) store.batch store.arrays sent
  rcases view.cases with ⟨_, empty⟩ | ⟨on, _⟩
  · rw [Arrays.readLevels, empty]; rfl
  · exact absurd on (by decide)

theorem level_nil_iff
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces)) {id tag prior entry len : F}
    {tail : List F} (sent : Unit events 6 (id :: tag :: prior :: entry :: len :: tail)) :
    Arrays.readLevels traces id = [] ↔ len = 0 := by
  have view := Arrays.view (b := .level) (id := id) (len := len) store.batch store.arrays sent
  have length : (Arrays.readLevels traces id).length = len.val := by
    simpa [Arrays.readLevels] using view.length
  rw [← List.length_eq_zero_iff, length]
  exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩

theorem expr_const
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat} (mem : Apps.exprRecord m.selector start ∈ m.reads) :
    (∀ i us, readExpr (Arrays.withLevels d traces) traces (v start) = .const i us →
      v (start+1) = 3 ∧ i = d.slot (v (start+2)) ∧ us = Arrays.readLevels traces (v (start+3))) ∧
    (v (start+1) = 3 → readExpr (Arrays.withLevels d traces) traces (v start) =
      .const (d.slot (v (start+2))) (Arrays.readLevels traces (v (start+3)))) := by
  obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live mem
  constructor
  · intro i us read
    rw [value] at read
    simp only [construct, ht, hx, hy] at read
    split at read
    case h_4 tag =>
      injection read with slot levels
      exact ⟨Fin.ext tag, slot.symm, levels.symm⟩
    all_goals injection read
  · intro tag
    rw [value]
    simp only [construct, ht, hx, hy, tag]
    rfl

end VLean.K.Nested.Select
