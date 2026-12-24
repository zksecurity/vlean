import Proof.K.Nested.Select.Certificate
import Proof.K.Nested.Select.Rows
import Proof.K.Nested.Select.View
import Proof.K.Nested.Select.Witness

/-! Interpretation of the `select` family of the nested public certificate
(`docs/nested-public/select.md`) on a checked production batch. A unit request
on any of its seventeen buses denotes the corresponding predicate of
`Spec/Rules/Families/NestedPublicGenerator.lean` or
`NestedPublicSelection.lean`. Lookups in families which are not interpreted
here are the fields of `Outside`, `Views` and `Rows`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl Expressions CoreSoundness
open Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Infer (Bundle Unit readE readA)
open Apart (Header Identity)
open J0 (Digest Bad)
open J0.Encoding (logOf)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {H : Header} {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead}
  {digest : ConLeche.Literal → List F} {block first : F}

/-- The meanings of the seventeen selection buses at one certificate key. -/
structure Meaning (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (H : Header) (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) :
    Prop where
  row : ∀ {ctor us ds ty : F}, Unit events 307 [block, first, ctor, us, ds, ty] →
    ∀ {e : ConLeche.NestCtorNf}, e.ctor = name d ctor → e.lvls = readL B traces us →
      e.ds = readA B d traces ds → e.ty = readE B d traces ty →
      RowSelectAt B.source B.stage B.params B.view H.shape g rd H.classes e
  classes : ∀ {ctor us ds ty n : F}, Unit events 308 [block, first, ctor, us, ds, ty, n] →
    ∀ {e : ConLeche.NestCtorNf}, e.ctor = name d ctor → e.lvls = readL B traces us →
      e.ds = readA B d traces ds → e.ty = readE B d traces ty → ∀ i < n.val, ClassAt B H g rd e i
  search : ∀ {i slot j hit at' : F}, Unit events 309 [block, first, i, slot, j, hit, at'] →
    Search H i.val (name d slot) j.val hit at'.val
  keyMatch : ∀ {i us ds : F}, Unit events 310 [block, first, i, us, ds] →
    ∃ M, H.classes[i.val]? = some M ∧
      KeyMatch B.view H.shape H.formerTys M (readL B traces us) (readA B d traces ds)
  keyMatchNo : ∀ {i us ds : F}, Unit events 311 [block, first, i, us, ds] →
    ∃ M, H.classes[i.val]? = some M ∧
      ¬ KeyMatch B.view H.shape H.formerTys M (readL B traces us) (readA B d traces ds)
  pairs : ∀ {as bs j : F}, Unit events 312 [block, first, as, bs, j] →
    PairsLit B.view H.absM H.pfvs ((readA B d traces as).drop j.val) ((readA B d traces bs).drop j.val)
  pairsNo : ∀ {as bs j : F}, Unit events 313 [block, first, as, bs, j] →
    ¬ PairsLit B.view H.absM H.pfvs ((readA B d traces as).drop j.val) ((readA B d traces bs).drop j.val)
  pairLit : ∀ {a b : F}, Unit events 314 [block, first, a, b] →
    ParamPairLit B.view H.absM H.pfvs (readE B d traces a) (readE B d traces b)
  pairNo : ∀ {a b : F}, Unit events 315 [block, first, a, b] →
    ¬ ParamPairLit B.view H.absM H.pfvs (readE B d traces a) (readE B d traces b)
  aliasPair : ∀ {n i : F}, Unit events 316 [block, first, n, i] → AliasPair B.view (name d n) (name d i)
  aliasNo : ∀ {n i : F}, Unit events 317 [block, first, n, i] → ¬ AliasPair B.view (name d n) (name d i)
  rowRef : ∀ {i j ty : F}, Unit events 318 [block, first, i, j, ty] →
    ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
      ∀ e : ConLeche.NestCtorNf, e.ctor = x.cv.name → e.ty = readE B d traces ty →
        RowRefAt H.shape g rd i.val x x.tyN e
  rowRefLeaf : ∀ {i j ty f : F}, Unit events 319 [block, first, i, j, ty, f] →
    ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧ From x f.val (LeafAt H g x (readE B d traces ty))
  teleRel : ∀ {i j f a b : F}, Unit events 320 [block, first, i, j, f, a, b] →
    ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧
      teleRelB ((specsOf g x).drop f.val) (readE B d traces a) (readE B d traces b) = true
  fieldRel : ∀ {n i a b : F}, Unit events 321 [n, i, a, b] →
    fieldRelB n.val i.val (readE B d traces a) (readE B d traces b) = true
  canonLeaf : ∀ {base nF ty i tele bs l : F}, Unit events 322 [base, nF, ty, i, tele, bs, l] →
    PublicCheck.canonLeaf base.val nF.val (readE B d traces ty) i.val tele.val =
      some (readA B d traces bs, readE B d traces l)
  rowMatch : ∀ {i j ty f : F}, Unit events 323 [block, first, i, j, ty, f] →
    ∃ x, (g.ctors.getD i.val [])[j.val]? = some x ∧ From x f.val (MatchAt B H g x (readE B d traces ty))

theorem meaning_of_inventory
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (apart : Apart.checkInventory key = true) (reads : Outside events d traces block first B H)
    (views : Views events (Arrays.withLevels d traces) traces block first B.view)
    (rows : Rows events d traces block first B H g rd) (gen : Generator H g)
    (formers : H.formerTys = H.shape.formers.map (·.type)) (ident : Identity events d traces B digest) :
    Meaning events d traces block first B H g rd := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row, cls⟩, ctor⟩, key'⟩, keyNo⟩, pairs⟩, pairsNo⟩, pair⟩, pairNo⟩, alias'⟩,
    aliasNo⟩, ref⟩, refLeaf⟩, tele⟩, field⟩, leaf⟩, match'⟩ := inventory
  have pairLit {a b : F} (sent : Unit events 314 [block, first, a, b]) :=
    npPairLit_of_request store checks pair alias' reads views ident sent
  have pairNo' {a b : F} (sent : Unit events 315 [block, first, a, b]) :=
    npPairNo_of_request store checks pairNo aliasNo reads views ident sent
  have pairsLit {as bs j : F} (sent : Unit events 312 [block, first, as, bs, j]) :=
    npPairs_of_request store checks pairs pairLit sent
  have pairsNo' {as bs j : F} (sent : Unit events 313 [block, first, as, bs, j]) :=
    npPairsNo_of_request store checks pairsNo pairNo' sent
  have keyMatch {i us ds : F} (sent : Unit events 310 [block, first, i, us, ds]) :=
    npKeyMatch_of_request store checks key' reads pairsLit sent
  have keyMatchNo {i us ds : F} (sent : Unit events 311 [block, first, i, us, ds]) :=
    npKeyMatchNo_of_request store checks keyNo reads pairsNo' sent
  have keyApart {i us ds : F} (sent : Unit events 324 [block, first, i, us, ds]) :=
    Apart.npKeyApart_of_request store checks.apart apart (reads.apart pairLit) ident sent
  have fieldRel {n i a b : F} (sent : Unit events 321 [n, i, a, b]) :=
    npFieldRel_of_request (B := B) store checks field sent
  have leafs {base nF ty i tele' bs l : F} (sent : Unit events 322 [base, nF, ty, i, tele', bs, l]) :=
    npCanonLeaf_of_request (B := B) store checks leaf sent
  have teleRel {i j f a b : F} (sent : Unit events 320 [block, first, i, j, f, a, b]) :=
    npTeleRel_of_request store tele reads gen rows fieldRel sent
  have rowRefLeaf {i j ty f : F} (sent : Unit events 319 [block, first, i, j, ty, f]) :=
    npRowRefLeaf_of_request store checks refLeaf reads ident gen rows leafs sent
  have rowMatch {i j ty f : F} (sent : Unit events 323 [block, first, i, j, ty, f]) :=
    npRowMatch_of_request store checks match' reads gen rows leafs keyMatch sent
  have rowRef {i j ty : F} (sent : Unit events 318 [block, first, i, j, ty]) :=
    npRowRef_of_request store checks ref rows teleRel rowRefLeaf sent
  have search {i slot j hit at' : F} (sent : Unit events 309 [block, first, i, slot, j, hit, at']) :=
    npRowClsCtor_of_request store ctor ident.slots reads rows sent
  have classes {ctor' us ds ty n : F} (sent : Unit events 308 [block, first, ctor', us, ds, ty, n])
      {e : ConLeche.NestCtorNf} (hctor : e.ctor = name d ctor') (hus : e.lvls = readL B traces us)
      (hds : e.ds = readA B d traces ds) (hty : e.ty = readE B d traces ty) :=
    npRowCls_of_request store cls gen search keyMatch keyMatchNo keyApart rowRef rowMatch sent
      hctor hus hds hty
  exact {
    row := fun sent _ hctor hus hds hty =>
      npRow_of_request store row gen formers rows (fun s => classes s) sent hctor hus hds hty
    classes := fun sent => classes sent
    search, keyMatch, keyMatchNo
    pairs := pairsLit
    pairsNo := pairsNo'
    pairLit
    pairNo := pairNo'
    aliasPair := npAlias_of_request store alias' ident.slots views
    aliasNo := npAliasNo_of_request store checks aliasNo ident.slots views
    rowRef, rowRefLeaf, teleRel, fieldRel
    canonLeaf := leafs
    rowMatch }

/-- A literal reading does not depend on the numbering of slots. -/
private theorem literal_numbered (names : Names) (d : Decoders) {e : F} {l : ConLeche.Literal}
    (value : Shift.readTerm names (numbered d) traces e = .lit l) :
    Shift.readTerm names d traces e = .lit l := by
  rw [Shift.readTerm, readExpr] at value ⊢
  cases found : rowAt traces e with
  | none => rw [found] at value; exact value
  | some a =>
    rw [found] at value
    simp only [construct] at value ⊢
    split at value <;> first | exact value | simp [term] at value

/-- All seventeen meanings on a checked production batch. Slots are numbered
by their identifiers in the batch. The digest comparison of distinct literals
uses the permutation log of the batch. -/
theorem meaning_of_checked_batch {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {w : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (hashRows : ClosedExpr.checkInventory key = true)
    (commits : ClosedExpr.checkCommitInventory key = true) (literals : Literals.checkInventory key = true)
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (apart : Apart.checkInventory key = true) (good : ¬Bad (logOf p seen)) (slot : Digest → Nat)
    (d : Decoders) (decoder : d = numbered (Judgment.decoder key params events slot w.traces))
    (reads : Outside events d w.traces block first B H)
    (views : Views events (Arrays.withLevels d w.traces) w.traces block first B.view)
    (rows : Rows events d w.traces block first B H g rd) (gen : Generator H g)
    (formers : H.formerTys = H.shape.formers.map (·.type)) :
    Meaning events d w.traces block first B H g rd := by
  subst decoder
  have exprBatch := batch.expressionBatch keyChecks stores
  exact meaning_of_inventory
    ⟨exprBatch, expressions, arrays, Arrays.agrees exprBatch checks.apart.infer.levels arrays _⟩
    checks inventory apart reads views rows gen formers
    ⟨fun _ _ same => Fin.ext same, fun sent value =>
      LiteralHash.reads_of_checked_batch keyChecks batch stores expressions hashRows commits literals
        good slot B.names sent (literal_numbered B.names _ value)⟩

/-- At the header and the constructor-row bundle of a certificate, an NpRow
request denotes the row predicate `RelaxedRows` of the positivity walk. -/
theorem Meaning.relaxedRows {before : Context} {groups : List SourceGroup} {roles : Roles}
    {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}
    (meaning : Meaning events d traces block first (rowBundle roles src p) (certificateHeader p w)
      w.gen w.read)
    {ctor us ds ty : F} (sent : Unit events 307 [block, first, ctor, us, ds, ty])
    {e : ConLeche.NestCtorNf} (hctor : e.ctor = name d ctor)
    (hus : e.lvls = readL (rowBundle roles src p) traces us)
    (hds : e.ds = readA (rowBundle roles src p) d traces ds)
    (hty : e.ty = readE (rowBundle roles src p) d traces ty) : RelaxedRows roles src p w e :=
  meaning.row sent hctor hus hds hty

end VLean.K.Nested.Select
