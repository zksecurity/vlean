/-
The vlean-side differential corpus of `vlean-conleche`: evaluates the executable definitions of the
nested rule's statement (`fv/Spec/Rules/Term.lean`, `Families/Block.lean`, `NestedPublicData.lean`,
`NestedSources.lean`, `NestedPublicLayout.lean`, `NestedPublicWalk.lean`,
`NestedPublicRelaxedCertificate.lean`) on generated inputs and on the blocks, sources and witnesses
of the Lean nested examples, and prints one line per case as `Corpus.lean` does:
`(case V<id> <function> (args …) <result>)`, with `(def <id> <value>)` for shared inputs.

Run from `fv/`: `lake env lean --run ../crates/vlean-conleche/tests/lean/Nested.lean`.
Outside the trusted import closure: nothing under `fv/` imports it.

A context is printed as the term that builds it: `(ctx-empty)`, `(ctx-published <block> <ctx>)`
(`Families.published` at no roles) or `(ctx-pub-nested <public block> <ctx>)`
(`PublicBlock.published` at no roles). Every block used here has no protected name, so the roles of
its history are `none` at every position. Relations of a context are evaluated at probes through
decidability instances obtained by unfolding the stage functions.
-/
import Proof.Families.NestedRoseRawWitness
import Proof.Families.NestedSyntaxRawWitness
import Proof.Families.NestedBoxRawWitness
import Proof.Families.NestedThroughBoxRawWitness
import Proof.Families.NestedMutualRawWitness
import Proof.Families.NestedLayersWitness

set_option autoImplicit false

namespace NFx
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck

deriving instance DecidableEq for VLean.Level
deriving instance DecidableEq for VLean.Expr

/-! ## Serialization (con-leche side, as in `Corpus.lean`) -/

def nm : ConLeche.Name → String
  | .anonymous => "anon"
  | .num .anonymous k => toString k
  | .str .anonymous "motive" => "motive"
  | n => "(badname " ++ toString (repr n) ++ ")"

def sl (xs : List String) : String := "[" ++ " ".intercalate xs ++ "]"
def sp (tag : String) (xs : List String) : String := "(" ++ " ".intercalate (tag :: xs) ++ ")"
def ls {α} (f : α → String) (xs : List α) : String := sl (xs.map f)
def op {α} (f : α → String) : Option α → String
  | none => "none"
  | some x => sp "some" [f x]
def bo (b : Bool) : String := if b then "true" else "false"
def na (n : Nat) : String := toString n
def t2 {α β} (f : α → String) (g : β → String) (p : α × β) : String := sp "t" [f p.1, g p.2]

def lv : ConLeche.Level → String
  | .zero => "z"
  | .succ u => sp "s" [lv u]
  | .max a b => sp "max" [lv a, lv b]
  | .imax a b => sp "imax" [lv a, lv b]
  | .param n => sp "p" [nm n]

def ex : ConLeche.Expr → String
  | .bvar i => sp "bv" [toString i]
  | .fvar i t => sp "fv" [toString i, ex t]
  | .sort u => sp "sort" [lv u]
  | .const n us => sp "c" [nm n, sl (us.map lv)]
  | .app f a => sp "app" [ex f, ex a]
  | .lam t b => sp "lam" [ex t, ex b]
  | .forallE t b => sp "pi" [ex t, ex b]
  | .letE t v b => sp "let" [ex t, ex v, ex b]
  | .lit (.natVal n) => sp "nat" [toString n]
  | .lit (.strVal s) => sp "str" [s]
  | .proj s i e => sp "proj" [nm s, toString i, ex e]

def cv (c : ConLeche.ConstantVal) : String := sp "cv" [nm c.name, ls nm c.levelParams, ex c.type]
def caps (c : ConLeche.IndCaps) : String :=
  sp "caps" [bo c.eta, ls nm c.all, na c.nparams, na c.nIdx, ls nm c.ctors, bo c.neverZero]
def fire : ConLeche.RecRuleFire → String
  | .plain => "plain"
  | .nested l p => sp "nested" [ls lv l, ls ex p]
  | .levels l => sp "levels" [ls lv l]
def rule (r : ConLeche.RecRule) : String := sp "rule" [nm r.ctor, na r.nfields, fire r.fire, ex r.rhs]
def hint : ConLeche.ReducibilityHint → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular h => sp "regular" [na h]
def ci : ConLeche.ConstantInfo → String
  | .axiomInfo v => sp "axiom" [cv v]
  | .defnInfo v e h => sp "defn" [cv v, ex e, hint h]
  | .thmInfo v => sp "thm" [cv v]
  | .indInfo v c => sp "ind" [cv v, caps c]
  | .ctorInfo v p f i => sp "ctor" [cv v, na p, na f, nm i]
  | .recInfo v m r k rs => sp "rec" [cv v, na m, na r, bo k, ls rule rs]
def tbl (t : ConLeche.ProjTable) : String :=
  sp "table" [nm t.structName, ls nm t.levelParams, na t.numParams, nm t.ctor, na t.numFields,
    ls ex t.bodies.toList]
def envS (e : ConLeche.Env) : String := sp "env" [ls ci e.consts, ls tbl e.tables]
def nf (n : ConLeche.NestCtorNf) : String := sp "ctornf" [nm n.ctor, ls lv n.lvls, ls ex n.ds, ex n.ty]
def ckey (k : ConLeche.ClassKey) : String := sp "ckey" [nm k.ind, ls lv k.lvls, ls ex k.ds]
def slot : ConLeche.ClassSlot → String
  | .motive k => sp "motive" [ckey k]
  | .minor c n ihs => sp "minor" [na c, nm n, ls (t2 na na) ihs]
def cread (r : ConLeche.ClassRead) : String := sp "cread" [ls slot r.slots, ls na r.recCls]
def maj (m : ConLeche.TargetMajor) : String :=
  sp "major" [nm m.ind, ls lv m.lvls, ls ex m.ds, na m.nPc, na m.nIdx, ls (t2 cv na) m.ctors,
    op na m.member, ls nf m.nfs, ls ex m.pfvs]
def mem (m : ConLeche.MemberShape) : String :=
  sp "member" [cv m.cvT, cv m.declared, na m.nIdx, ls (t2 cv na) m.ctors]
def recS (r : ConLeche.RecShape) : String :=
  sp "recshape" [cv r.cvR, na r.rP, na r.mI, na r.tgt, ls rule r.rules, bo r.isK]
def blk (p : ConLeche.BlockShape) : String :=
  sp "block" [ls mem p.members, ls recS p.recs, na p.nP, nm p.elim, lv p.resSort, bo p.large,
    bo p.isProp]
def field : ConLeche.ClassField → String
  | .ordinary => "ordinary"
  | .recursive c t => sp "recursive" [na c, na t]
def cctor (c : ConLeche.ClassCtor) : String :=
  sp "cctor" [cv c.cv, na c.nF, ls field c.kinds, ex c.tyD, ex c.tyN]
def gen (g : ConLeche.ClassGen) : String :=
  sp "gen" [na g.nP, ls ex g.params, ls maj g.cls, ls ex g.formerTys, ls slot g.slots,
    ls (ls cctor) g.ctors, lv g.elim, ls ex g.pre]
def ctxS (c : ConLeche.NestCtx) : String :=
  sp "ctx" [ls nm c.names, ls nm c.lps, na c.nP, ls na c.nIdxs, ls ex c.params, lv c.sort,
    ls cv c.formers]

/-! ## Serialization (vlean side) -/

def dn : ConLeche.Name → String
  | .anonymous => "anon"
  | .str p s => sp "s" [dn p, s]
  | .num p k => sp "n" [dn p, toString k]

def vlv : VLean.Level → String
  | .zero => "z"
  | .param i => sp "p" [toString i]
  | .succ u => sp "s" [vlv u]
  | .max a b => sp "max" [vlv a, vlv b]
  | .imax a b => sp "imax" [vlv a, vlv b]

def vex : VLean.Expr → String
  | .bvar i => sp "bv" [toString i]
  | .fvar i t => sp "fv" [toString i, vex t]
  | .sort u => sp "sort" [vlv u]
  | .const n us => sp "c" [toString n, sl (us.map vlv)]
  | .app f a => sp "app" [vex f, vex a]
  | .lam t b => sp "lam" [vex t, vex b]
  | .pi t b => sp "pi" [vex t, vex b]
  | .letE t v b => sp "let" [vex t, vex v, vex b]
  | .natLit n => sp "nat" [toString n]
  | .strLit s => sp "str" [s]
  | .proj s i e => sp "proj" [toString s, toString i, vex e]

def kc (c : Constant) : String := sp "k" [na c.index, dn c.name, vex c.type]
def kctor (c : Constructor) : String := sp "kc" [kc c.toConstant, na c.numFields, vex c.rhs]
def kmem (m : Member) : String :=
  sp "m" [kc m.former, na m.numIndices, ls kctor m.ctors, kc m.recursor, bo m.isK]
def kblock (b : Block) : String :=
  sp "b" [na b.numUniverses, na b.numParams, ls kmem b.members, bo b.recursive, bo b.large]
def krow (r : RuleRecord) : String := sp "row" [na r.ctor, na r.numFields, vex r.rhs]
def krec (r : RecursorRecord) : String := sp "rr" [kc r.constant, na r.numIndices, ls krow r.rules]
def kpub (p : PublicBlock) : String := sp "pb" [kblock p.original, ls krec p.auxiliary]
def ksm (m : SourceMember) : String := sp "sm" [kc m.former, na m.numIndices, ls kc m.ctors]
def kgroup (g : SourceGroup) : String :=
  sp "g" [na g.numParams, na g.numUniverses, ls ksm g.members, bo g.recursive]
def kentry : SourceEntry → String
  | .typeOnly i u t => sp "typeOnly" [na i, na u, vex t]
  | .former g m => sp "former" [kgroup g, ksm m]
  | .ctor g m c j n => sp "ctor" [kgroup g, ksm m, kc c, na j, na n]
  | .alias i t s => sp "alias" [na i, na t, vlv s]
  | .definition i u t b => sp "definition" [na i, na u, vex t, vex b]
def kpos : Position → String
  | .former i => sp "former" [na i]
  | .ctor i j => sp "ctor" [na i, na j]
  | .recursor i => sp "recursor" [na i]
def kent (e : Entry) : String := sp "entry" [kc e.constant, kpos e.position, na e.universes]
def kkind : SlotKind → String
  | .definition => "definition" | .theoremSlot => "theorem" | .opaqueSlot => "opaque"
  | .axiomSlot => "axiom" | .ctorSlot => "ctor" | .recursorSlot => "recursor"
  | .quotMkSlot => "quotMk" | .quotLiftSlot => "quotLift" | .quotIndSlot => "quotInd"
  | .other => "other"
def kpin : StringPin → String
  | .stringType => "stringType" | .ofList => "ofList" | .listNil => "listNil"
  | .listCons => "listCons" | .charType => "charType" | .charOfNat => "charOfNat"
def kqpin : QuotPin → String
  | .mk => "mk" | .lift => "lift" | .ind => "ind"
def kwit (w : RelaxedWitness) : String :=
  sp "witness" [lv w.sort, ls ex w.params, ls ex w.holes, cread w.read, ls maj w.classes, gen w.gen,
    ls tbl w.tables, ls (ls ex) w.data, ls ex w.gtys, ls (ls ex) w.gens]

/-! ## Output -/

def emit (k f : String) (args : List String) (res : String) : IO Unit :=
  IO.println ("(case " ++ k ++ " " ++ f ++ " " ++ sp "args" args ++ " " ++ res ++ ")")

def define (id v : String) : IO Unit := IO.println (sp "def" [id, v])

/-! ## Contexts with decidable relations -/

/-- A context whose relations are decidable, with the term that builds it. -/
structure DCtx where
  ctx : Context
  term : String
  ct : ∀ c n t q, Decidable (ctx.1.constType c n t q)
  cvl : ∀ c v q, Decidable (ctx.1.constValue c v q)
  rd : ∀ c p i q, Decidable (ctx.1.recData c p i q)
  co : ∀ k c j, Decidable (ctx.2.ctorOf k c j)
  idt : ∀ c p i nc r, Decidable (ctx.2.indData c p i nc r)
  cd : ∀ k p nf q, Decidable (ctx.2.ctorData k p nf q)
  rk : ∀ c p q, Decidable (ctx.2.recK c p q)
  ri : ∀ c j nf k rhs, Decidable (ctx.2.recItem c j nf k rhs)

instance optSomeDec {α : Type} (o : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ d, o = some d ∧ P d) :=
  match o with
  | none => isFalse (fun ⟨_, h, _⟩ => by cases h)
  | some x =>
    if h : P x then isTrue ⟨x, rfl, h⟩
    else isFalse (fun ⟨d, e, hd⟩ => by cases e; exact h hd)

def noRoles : Roles := fun _ _ => none

def dEmpty : DCtx where
  ctx := VLean.Core.Admission.empty
  term := "(ctx-empty)"
  ct _ _ _ _ := by dsimp only [VLean.Core.Admission.empty]; infer_instance
  cvl _ _ _ := by dsimp only [VLean.Core.Admission.empty]; infer_instance
  rd _ _ _ _ := by dsimp only [VLean.Core.Admission.empty]; infer_instance
  co _ _ _ := by dsimp only [VLean.Core.Admission.empty, RecursorRows.emptyDeclarations]; infer_instance
  idt _ _ _ _ _ := by dsimp only [VLean.Core.Admission.empty, RecursorRows.emptyDeclarations]; infer_instance
  cd _ _ _ _ := by dsimp only [VLean.Core.Admission.empty, RecursorRows.emptyDeclarations]; infer_instance
  rk _ _ _ := by dsimp only [VLean.Core.Admission.empty, RecursorRows.emptyDeclarations]; infer_instance
  ri _ _ _ _ _ := by dsimp only [VLean.Core.Admission.empty, RecursorRows.emptyDeclarations]; infer_instance

def dWithTypes (g : DCtx) (b : Block) (es : List Entry) (term : String) : DCtx where
  ctx := withTypes g.ctx b noRoles es
  term := term
  ct c n t q := by haveI := g.ct c n t q; dsimp only [withTypes]; infer_instance
  cvl c v q := by haveI := g.cvl c v q; dsimp only [withTypes]; infer_instance
  rd c p i q := by haveI := g.rd c p i q; dsimp only [withTypes]; infer_instance
  co k c j := by haveI := g.co k c j; dsimp only [withTypes]; infer_instance
  idt c p i nc r := by haveI := g.idt c p i nc r; dsimp only [withTypes]; infer_instance
  cd k p nf q := by haveI := g.cd k p nf q; dsimp only [withTypes]; infer_instance
  rk c p q := by haveI := g.rk c p q; dsimp only [withTypes]; infer_instance
  ri c j nf k rhs := by haveI := g.ri c j nf k rhs; dsimp only [withTypes]; infer_instance

def dPublished (g : DCtx) (b : Block) : DCtx where
  ctx := published noRoles g.ctx b
  term := sp "ctx-published" [kblock b, g.term]
  ct c n t q := by haveI := g.ct c n t q; dsimp only [published, withTypes]; infer_instance
  cvl c v q := by haveI := g.cvl c v q; dsimp only [published, withTypes]; infer_instance
  rd c p i q := by haveI := g.rd c p i q; dsimp only [published, withTypes]; infer_instance
  co k c j := by haveI := g.co k c j; dsimp only [published, withTypes]; infer_instance
  idt c p i nc r := by haveI := g.idt c p i nc r; dsimp only [published, withTypes]; infer_instance
  cd k p nf q := by haveI := g.cd k p nf q; dsimp only [published, withTypes]; infer_instance
  rk c p q := by haveI := g.rk c p q; dsimp only [published, withTypes]; infer_instance
  ri c j nf k rhs := by haveI := g.ri c j nf k rhs; dsimp only [published, withTypes]; infer_instance

def dAux (g : DCtx) (p : PublicBlock) (typed : Bool) (term : String) : DCtx where
  ctx := p.auxTypes g.ctx typed
  term := term
  ct c n t q := by haveI := g.ct c n t q; dsimp only [PublicBlock.auxTypes]; infer_instance
  cvl c v q := by haveI := g.cvl c v q; dsimp only [PublicBlock.auxTypes]; infer_instance
  rd c p i q := by haveI := g.rd c p i q; dsimp only [PublicBlock.auxTypes]; infer_instance
  co k c j := by haveI := g.co k c j; dsimp only [PublicBlock.auxTypes]; infer_instance
  idt c p i nc r := by haveI := g.idt c p i nc r; dsimp only [PublicBlock.auxTypes]; infer_instance
  cd k p nf q := by haveI := g.cd k p nf q; dsimp only [PublicBlock.auxTypes]; infer_instance
  rk c p q := by haveI := g.rk c p q; dsimp only [PublicBlock.auxTypes]; infer_instance
  ri c j nf k rhs := by haveI := g.ri c j nf k rhs; dsimp only [PublicBlock.auxTypes]; infer_instance

/-- `PublicBlock.published`, whose decidability is that of `auxTypes` over `Families.published`
with `before`'s `recData`/`recItem` extended. -/
def dPubNested (g : DCtx) (p : PublicBlock) : DCtx where
  ctx := p.published g.ctx noRoles
  term := sp "ctx-pub-nested" [kpub p, g.term]
  ct c n t q := by
    haveI := g.ct c n t q
    dsimp only [PublicBlock.published, PublicBlock.auxTypes, published, withTypes]; infer_instance
  cvl c v q := by
    haveI := g.cvl c v q
    dsimp only [PublicBlock.published, PublicBlock.auxTypes, published, withTypes]; infer_instance
  rd c pr i q := by
    haveI := g.rd c pr i q
    dsimp only [PublicBlock.published]; infer_instance
  co k c j := by
    haveI := g.co k c j
    dsimp only [PublicBlock.published, PublicBlock.auxTypes, published, withTypes]; infer_instance
  idt c pr i nc r := by
    haveI := g.idt c pr i nc r
    dsimp only [PublicBlock.published, PublicBlock.auxTypes, published, withTypes]; infer_instance
  cd k pr nf q := by
    haveI := g.cd k pr nf q
    dsimp only [PublicBlock.published, PublicBlock.auxTypes, published, withTypes]; infer_instance
  rk c pr q := by
    haveI := g.rk c pr q
    dsimp only [PublicBlock.published, PublicBlock.auxTypes, published, withTypes]; infer_instance
  ri c j nf k rhs := by
    haveI := g.ri c j nf k rhs
    dsimp only [PublicBlock.published]; infer_instance

/-- The stage contexts of a public block over `g`, with their builders' names. -/
def stages (g : DCtx) (p : PublicBlock) (pt : String) : List (String × DCtx) :=
  let b := p.original
  let t (f : String) := sp f [pt, g.term]
  [("formerStage", { dWithTypes g b b.formers (t "formerStage") with ctx := formerStage g.ctx p noRoles }),
   ("ctorStage", { dWithTypes g b (b.formers ++ b.constructors) (t "ctorStage") with
      ctx := ctorStage g.ctx p noRoles }),
   ("ruleStage", { dAux (dWithTypes g b b.entries "") p true (t "ruleStage") with
      ctx := ruleStage g.ctx p noRoles }),
   ("columns", { dAux (dWithTypes g b [] "") p false (t "columns") with
      ctx := p.columns g.ctx noRoles
      ct := fun c n t' q => by
        haveI := g.ct c n t' q
        dsimp only [PublicBlock.columns, PublicBlock.auxTypes, withColumns]; infer_instance }),
   ("withTypesNone", dWithTypes g b [] (t "withTypesNone")),
   ("published", { dPubNested g p with term := sp "ctx-pub-nested" [pt, g.term] })]

/-- The columns of a context at slot `c`. -/
def columnsAt (g : Context) (c : Nat) : String :=
  sp "cols" [kkind (g.1.kind c), na (g.1.natOpClass c), bo (g.1.eliminator c), bo (g.1.eagerReduce c),
    bo (g.1.natAddress c), op bo (g.1.natCtorAddress c), op bo (g.1.boolCtorAddress c),
    op kpin (g.1.stringAddress c), op kqpin (g.1.quotAddress c), vex (g.1.slotType c),
    bo (g.1.slotPrivate c), na (g.2.universeCount c), bo (g.2.isInd c)]

/-- Every relation fact of a context at the probes built from the blocks' constants. -/
def probeRelations (name : String) (g : DCtx) (bs : List Block) (aux : List RecursorRecord)
    (pres : List Nat) : IO Unit := do
  let consts : List (Nat × Nat × VLean.Expr) :=
    bs.flatMap (fun b => b.entries.map fun e => (e.constant.index, e.universes, e.constant.type)) ++
    aux.map (fun a => (a.constant.index, 1, a.constant.type))
  for (c, n, t) in consts do
    for n' in [n, n + 1] do
      for q in [0, 5] do
        haveI := g.ct c n' t q
        emit "V21" "constType" [g.term, na c, na n', vex t, na q] (bo (decide (g.ctx.1.constType c n' t q)))
  for b in bs do
    let rp := b.recPrefix
    for m in b.members do
      for (c, p, i) in ([rp, rp + 1] ++ pres).map (fun p => (m.recursor.index, p, m.numIndices)) do
        haveI := g.rd c p i 0
        emit "V21" "recData" [g.term, na c, na p, na i, "0"] (bo (decide (g.ctx.1.recData c p i 0)))
      for r in [0, 1] do
        let f := (m.former.index, b.numParams, m.numIndices, m.ctors.length, r)
        haveI := g.idt f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2
        emit "V21" "indData" [g.term, na f.1, na f.2.1, na f.2.2.1, na f.2.2.2.1, na f.2.2.2.2]
          (bo (decide (g.ctx.2.indData f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2)))
      for p in [b.numParams, b.numParams + 1] do
        haveI := g.rk m.recursor.index p 0
        emit "V21" "recK" [g.term, na m.recursor.index, na p, "0"] (bo (decide (g.ctx.2.recK m.recursor.index p 0)))
      for (d, j) in m.ctors.zipIdx do
        for j' in [j, j + 1] do
          haveI := g.co d.index m.former.index j'
          emit "V21" "ctorOf" [g.term, na d.index, na m.former.index, na j']
            (bo (decide (g.ctx.2.ctorOf d.index m.former.index j')))
          haveI := g.ri m.recursor.index j' d.numFields d.index d.rhs
          emit "V21" "recItem" [g.term, na m.recursor.index, na j', na d.numFields, na d.index, vex d.rhs]
            (bo (decide (g.ctx.2.recItem m.recursor.index j' d.numFields d.index d.rhs)))
        for nf in [d.numFields, d.numFields + 1] do
          haveI := g.cd d.index b.numParams nf 3
          emit "V21" "ctorData" [g.term, na d.index, na b.numParams, na nf, "3"]
            (bo (decide (g.ctx.2.ctorData d.index b.numParams nf 3)))
  for a in aux do
    for pr in 0 :: pres do
      haveI := g.rd a.constant.index pr a.numIndices 0
      emit "V21" "recData" [g.term, na a.constant.index, na pr, na a.numIndices, "0"]
        (bo (decide (g.ctx.1.recData a.constant.index pr a.numIndices 0)))
    for (row, j) in a.rules.zipIdx do
      haveI := g.ri a.constant.index j row.numFields row.ctor row.rhs
      emit "V21" "recItem" [g.term, na a.constant.index, na j, na row.numFields, na row.ctor, vex row.rhs]
        (bo (decide (g.ctx.2.recItem a.constant.index j row.numFields row.ctor row.rhs)))
  let _ := name

/-! ## A deterministic generator of vlean terms -/

abbrev M := StateT Nat IO

def rnd (n : Nat) : M Nat := modifyGet fun s =>
  let s' := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  ((s' / 8589934592) % (max n 1), s')

def gLevel : Nat → M VLean.Level
  | 0 => do
    match ← rnd 4 with
    | 0 => pure .zero
    | 1 => pure (.succ .zero)
    | _ => pure (.param (← rnd 4))
  | d + 1 => do
    match ← rnd 7 with
    | 0 => pure .zero
    | 1 => pure (.param (← rnd 4))
    | 2 | 3 => pure (.succ (← gLevel d))
    | 4 => pure (.max (← gLevel d) (← gLevel d))
    | _ => pure (.imax (← gLevel d) (← gLevel d))

def gExpr : Nat → M VLean.Expr
  | 0 => do
    match ← rnd 7 with
    | 0 => pure (.bvar (← rnd 3))
    | 1 => pure (.fvar (← rnd 3) (.sort .zero))
    | 2 => pure (.sort (← gLevel 1))
    | 3 => do
      let c ← rnd 6
      let k ← rnd 2
      let u ← gLevel 1
      pure (.const c (if k == 0 then [] else [u]))
    | 4 => pure (.natLit (← rnd 1000))
    | 5 => pure (.strLit "s")
    | _ => pure (.const (← rnd 6) [])
  | d + 1 => do
    match ← rnd 9 with
    | 0 => pure (.app (← gExpr d) (← gExpr d))
    | 1 => pure (.lam (← gExpr d) (← gExpr d))
    | 2 | 3 => pure (.pi (← gExpr d) (← gExpr d))
    | 4 => pure (.letE (← gExpr d) (← gExpr d) (← gExpr d))
    | 5 => pure (.proj (← rnd 6) (← rnd 2) (← gExpr d))
    | 6 => pure (.fvar (← rnd 4) (← gExpr d))
    | _ => gExpr 0

/-! ## Cases -/

def termCases (e : VLean.Expr) : IO Unit := do
  emit "V1" "lbr" [vex e] (na e.lbr)
  emit "V2" "fvb" [vex e] (na e.fvb)
  emit "V4" "exprLpb" [vex e] (na (exprLpb e))
  for a in [0, 1, 2, 4] do
    have : Decidable (Syntax a e) := by unfold Syntax; infer_instance
    emit "V5" "syntax" [na a, vex e] (bo (decide (Syntax a e)))
  for ps in [formals 0, formals 2, formals 4, motiveName :: formals 3] do
    emit "V6" "encode" [ls nm ps, vex e] (ex (encode ps e))
  emit "V17" "mentionsAny" ["[0 3]", vex e] (bo (mentionsAny [0, 3] e))
  emit "V25" "endsInSort" [ex (encode (formals 2) e)] (bo (endsInSort (encode (formals 2) e)))
  emit "V17" "piDomainsMention" ["[1 4]", vex e] (bo (piDomainsMention [1, 4] e))
  emit "V13" "fieldPiSpine" [vex e] (t2 (ls vex) vex (fieldPiSpine e))

def randomCases (n : Nat) : M Unit := do
  for _ in [0:n] do
    let e ← gExpr ((← rnd 4) + 1)
    termCases e
    let u ← gLevel 3
    emit "V3" "lpb" [vlv u] (na (lpb u))
    emit "V3" "encodeLevel" ["[0 1 motive]", vlv u]
      (lv (VLean.CoreSoundness.level (VLean.CoreSoundness.declarationNames indexNames [cn 0, cn 1, motiveName]) u))
where cn (k : Nat) : ConLeche.Name := .num .anonymous k

def entryCases (src : List SourceEntry) : IO Unit := do
  for e in src do
    emit "V8" "entryIndex" [kentry e] (na e.index)
    emit "V8" "entryArity" [kentry e] (na e.arity)
    emit "V8" "entryType" [kentry e] (vex e.type)
    emit "V8" "entryValue" [kentry e] (cv e.value)
    emit "V8" "entryRecord" [kentry e] (ci e.record)

def blockCases (b : Block) (bt : String) : IO Unit := do
  emit "V10" "formers" [bt] (ls kent b.formers)
  emit "V10" "constructors" [bt] (ls kent b.constructors)
  emit "V10" "recursors" [bt] (ls kent b.recursors)
  emit "V10" "entries" [bt] (ls kent b.entries)
  emit "V10" "recPrefix" [bt] (na b.recPrefix)
  emit "V10" "entryKinds" [bt] (ls (fun e => kkind e.kind) b.entries)
  emit "V10" "eta" [bt] (ls (fun m => bo (m.eta b)) b.members)
  emit "V11" "ofBlock" [bt] (kgroup (SourceGroup.ofBlock b))
  emit "V14" "recursorFormals" [bt] (ls nm (recursorFormals b))
  emit "V17" "syntacticRecursive" [bt] (bo (syntacticRecursive b))
  for e in b.entries do
    termCases e.constant.type
    for ps in [formals b.numUniverses, recursorFormals b] do
      emit "V14" "encodeConstant" [ls nm ps, kc e.constant] (cv (encodeConstant ps e.constant))

/-- The stage bundles of an example, with the terms that build them from the defined values. -/
def bundles {before : Context} {groups : List SourceGroup} (id : String) (src : Sources before groups)
    (p : PublicBlock) (w : RelaxedWitness) : List (String × StageBundle) :=
  let t (k : String) := sp "bundle" [k, sp "ref" [s!"pb-{id}"], sp "ref" [s!"src-{id}"],
    sp "ref" [s!"ctx-{id}"], sp "ref" [s!"w-{id}"]]
  [(t "before", beforeBundle src p), (t "former", formerBundle noRoles src p),
   (t "ctorRow", ctorRowBundle noRoles src p), (t "ctorRec", ctorRecBundle noRoles src p),
   (t "rules", rulesBundle noRoles src p w)]

open VLean.FamilySoundness.NestedPublicInferCertificate VLean.FamilySoundness.NestedPublicCompareCertificate
  VLean.FamilySoundness.NestedPublicNormalCertificate VLean.FamilySoundness.NestedPublicStreamCertificate
  VLean.FamilySoundness.NestedPublicTailCertificate VLean.FamilySoundness.NestedPublicIotaCertificate in
/-- The group-1 producers on the example's stored and generated terms at every bundle. -/
def producerCases {before : Context} {groups : List SourceGroup} (id : String)
    (prior : List VLean.Core.Admission.Declaration) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) (extra : List ConLeche.Expr) :
    IO Unit := do
  let sh := shape p w.sort
  let terms : List ConLeche.Expr :=
    sh.members.map (·.cvT.type) ++ sh.members.flatMap (·.ctors.map (·.1.type)) ++
      sh.recs.map (·.cvR.type) ++ w.gtys ++ w.gens.flatten ++ extra
  let named := terms.zipIdx.map fun (e, k) => (e, sp "ref" [s!"t-{id}-{k}"])
  for (e, k) in terms.zipIdx do define s!"t-{id}-{k}" (ex e)
  let gtys := (sh.recs.map (·.cvR.type)).zip w.gtys |>.map fun (x, y) => ((x, ex x), (y, ex y))
  for (bt, b) in bundles id src p w do
    for (e, er) in named do
      emit "V27" "inferAtTypeG" [bt, "16", "16", "0", er]
        (op ex (inferAtTypeG none none b.stage b.view b.formals 16 16 0 e))
      emit "V29" "headNormAt" [bt, "16", er] (op ex (headNormAt b.stage b.view b.formals 16 e))
      emit "V26" "nonProofHead" [bt, er] (bo (nonProofHead b.view e))
    for ((x, xr), (y, yr)) in gtys ++ named.zip named ++ named.zip named.reverse do
      emit "V28" "compareAtB" [bt, "0", xr, yr] (bo (compareAtB b.stage b.view b.formals 0 x y))
  -- Group 2: readings at the constructors' view, stream comparisons at the rules bundle, iota.
  let S := sp "ref" [s!"src-{id}"]
  let P := sp "ref" [s!"pb-{id}"]
  let W := sp "ref" [s!"w-{id}"]
  let cview := ctorView src p
  for (e, er) in named do
    emit "V30" "resolvesAtB" [S, P, er] (bo (resolvesAtB none none cview e))
  for t in w.tables ++ w.tables.map (fun t => { t with numFields := t.numFields + 1 }) ++
      w.tables.map (fun t => { t with structName := .num .anonymous 99 }) do
    emit "V31" "projectionAtB" [S, P, tbl t] (bo (projectionAtB none none cview t))
  let rb := rulesBundle noRoles src p w
  let rbt := sp "bundle" ["rules", P, S, sp "ref" [s!"ctx-{id}"], W]
  let rhs := sh.recs.flatMap (·.rules.map (·.rhs))
  let pairs := (sh.recs.map (·.cvR.type)).zip w.gtys ++ rhs.zip w.gens.flatten ++
    rhs.zip rhs.reverse ++ w.gtys.zip (sh.recs.map (·.cvR.type)).reverse
  for (x, y) in pairs do
    emit "V32" "streamCompareAtB" [rbt, "16", "16", "0", ex x, ex y]
      (bo (streamCompareAtB none none rb.stage rb.view rb.formals 16 16 0 x y))
  let F := (src.environment.pushDelta (ConLeche.blockConstants sh) w.tables).find?
  let ann := VLean.Core.Admission.Reserved.annotations (VLean.Core.Admission.canonical prior)
  for rc in sh.recs do
    for (rl, i) in rc.rules.zipIdx do
      let rl' := { rl with fire := ConLeche.recFire sh rc }
      for (an, atm) in [(ann, sp "ref" [s!"ann-{id}"]), ((fun _ => none : Nat → Option Nat), "[]")] do
        for (j, r) in [(i, rl'), (i + 1, rl'), (i, { rl' with nfields := rl'.nfields + 1 })] do
          emit "V33" "rulePartsAtB" [atm, S, P, W, cv rc.cvR, na rc.mI, na rc.rP, na j, rule r]
            (bo (rulePartsAtB an 8 F rc.cvR rc.mI rc.rP j r))

/-- Group 3: the classes' majors, the generator input and row selection, against the gate. -/
def selectionCases {before : Context} {groups : List SourceGroup} (id : String)
    (G : VLean.FamilySoundness.NestedRelaxedGate.GateCfg) (src : Sources before groups)
    (p : PublicBlock) (w : RelaxedWitness) : IO Unit := do
  let S := sp "ref" [s!"src-{id}"]
  let P := sp "ref" [s!"pb-{id}"]
  let W := sp "ref" [s!"w-{id}"]
  let sh := shape p w.sort
  let fe := ConLeche.mkFEnv src.environment
  emit "V34" "pubMajors" [S, P, W] (op (ls maj) (pubMajors fe sh w.params w.read))
  emit "V35" "pubGenWithData" [S, P, W, ls (ls ex) w.data] (op gen (pubGenWithData fe sh w.params w.read w.data))
  emit "V35" "pubGenWithData" [S, P, W, ls (ls ex) w.data.reverse]
    (op gen (pubGenWithData fe sh w.params w.read w.data.reverse))
  let rows : List ConLeche.NestCtorNf := (w.gen.ctors.zip w.classes).flatMap fun (xs, M) =>
    xs.map fun x => ⟨x.cv.name, M.lvls, M.ds, x.tyN⟩
  let swapped : List ConLeche.NestCtorNf := (w.gen.ctors.zip w.classes.reverse).flatMap fun (xs, M) =>
    xs.map fun x => ⟨x.cv.name, M.lvls, M.ds, x.tyN⟩
  let other : List ConLeche.NestCtorNf := rows.map fun e => { e with ty := e.ty.eraseFVarTys, lvls := [] }
  let tyD : List ConLeche.NestCtorNf := (w.gen.ctors.zip w.classes).flatMap fun (xs, M) =>
    xs.map fun x => ⟨x.cv.name, M.lvls, M.ds, x.tyD⟩
  let flat : List ConLeche.NestCtorNf := rows.map fun e => { e with ty := .sort .zero }
  -- Group 4: the root, the seeds and the sites, on the witness and two mutations of it.
  define s!"G-{id}" (sp "gate" [na G.nfuel, na G.ifuel, na G.wfuel, na G.tfuel, na G.afuel, na G.gas,
    na G.mfuel, na G.siteFuel, na G.iotaFuel])
  let wHoles := { w with holes := w.holes.map fun _ => .sort .zero }
  let wSort := { w with sort := .zero }
  define s!"wh-{id}" (kwit wHoles)
  define s!"ws-{id}" (kwit wSort)
  for (wt, w') in [(W, w), (sp "ref" [s!"wh-{id}"], wHoles), (sp "ref" [s!"ws-{id}"], wSort)] do
    let args := [S, P, sp "ref" [s!"ctx-{id}"], wt, sp "ref" [s!"G-{id}"]]
    emit "V37" "rootB" args (bo (VLean.FamilySoundness.NestedRelaxedGate.rootB noRoles p src w' G))
    emit "V38" "seedsB" args (bo (VLean.FamilySoundness.NestedRelaxedGate.seedsB noRoles p src w' G))
    emit "V39" "rootSitesB" args (bo (VLean.FamilySoundness.NestedRelaxedGate.rootSitesB p src w' G))
  for sf in [0, 1, 2] do
    let G' := { G with siteFuel := sf }
    let gt := sp "gate" [na G'.nfuel, na G'.ifuel, na G'.wfuel, na G'.tfuel, na G'.afuel, na G'.gas,
      na G'.mfuel, na G'.siteFuel, na G'.iotaFuel]
    emit "V39" "rootSitesB" [S, P, sp "ref" [s!"ctx-{id}"], W, gt]
      (bo (VLean.FamilySoundness.NestedRelaxedGate.rootSitesB p src w G'))
  for e in rows ++ swapped ++ other ++ tyD ++ flat do
    emit "V36" "rowsGateB" [S, P, sp "ref" [s!"ctx-{id}"], W, na G.nfuel, na G.tfuel, na G.afuel, nf e]
      (bo (VLean.FamilySoundness.NestedRelaxedGate.rowsGateB noRoles p src w G [e]))

open VLean.FamilySoundness.NestedRelaxedGeometry VLean.FamilySoundness.NestedRelaxedPure
  VLean.FamilySoundness.NestedRelaxedGate in
/-- The gate's items and its computable hypotheses, in the order of the certificate's fields; the
first false one, or `ok`. Hypotheses compare by their printed values. -/
def gateFirst {before : Context} {groups : List SourceGroup} (ann : Nat → Option Nat)
    (cd : Nat → Nat → Nat → Bool) (G : GateCfg) (p : PublicBlock) (src : Sources before groups)
    (w : RelaxedWitness) (gs : List SourceGroup := groups) : String :=
  let sh := shape p w.sort
  let fe := ConLeche.mkFEnv src.environment
  let hread := op cread (ConLeche.classRead sh.nP (ConLeche.classNPcOf sh fe) sh.recs) == op cread (some w.read)
  let hgen := op gen (pubGenWithData fe sh w.params w.read w.data) == op gen (some w.gen)
  let hagree := ls maj (w.classes.map stripM) == ls maj (w.gen.cls.map stripM)
  let htab := op (ls tbl) (ConLeche.blockTables sh sh.members) == op (ls tbl) (some w.tables)
  let items : List (String × (Unit → Bool)) :=
    [("structure", fun _ => structureB p), ("indexNodup", fun _ => indexNodupB p),
     ("names", fun _ => namesB p), ("originalNames", fun _ => originalNamesB p),
     ("auxNames", fun _ => auxNamesB p), ("bounds", fun _ => boundsB p),
     ("formerTelescopes", fun _ => formerTelescopesB p), ("recursiveFlag", fun _ => recursiveFlagB p),
     ("ctorHeads", fun _ => ctorHeadsB p), ("originalMajors", fun _ => originalMajorsB p),
     ("auxRules", fun _ => auxRulesB p gs cd), ("ruleKeys", fun _ => ruleKeysB p),
     ("formersTyped", fun _ => formersTypedB p src w G), ("formersSort", fun _ => formersSortB p w),
     ("parameters", fun _ => parametersB p w), ("opened", fun _ => openedB p w),
     ("indices", fun _ => indicesB noRoles p src w G), ("ctors", fun _ => ctorsB noRoles p src w G),
     ("classRead", fun _ => hread), ("classScopes", fun _ => classScopesB p w),
     ("classCount", fun _ => classCountB w), ("classes", fun _ => classesB noRoles p src w G),
     ("memberClasses", fun _ => memberClassesB p w), ("rootSites", fun _ => rootSitesB p src w G),
     ("root", fun _ => rootB noRoles p src w G), ("seeds", fun _ => seedsB noRoles p src w G),
     ("generated", fun _ => hgen), ("nestedClass", fun _ => nestedClassB p w),
     ("largeAllowed", fun _ => largeAllowedB p w), ("agree", fun _ => hagree),
     ("slots", fun _ => slotsB w), ("kinds", fun _ => kindsB w), ("minors", fun _ => minorsB w),
     ("records", fun _ => recordsB p w), ("generatedLengths", fun _ => generatedLengthsB p w),
     ("streamTyped", fun _ => streamTypedB noRoles p src w G),
     ("generatedTypes", fun _ => generatedTypesB noRoles p src w G),
     ("generatedRules", fun _ => generatedRulesB noRoles p src w G),
     ("recursorK", fun _ => recursorKB p w), ("ruleShapes", fun _ => ruleShapesB p w),
     ("majorsFire", fun _ => majorsFireB p w), ("ruleBinders", fun _ => ruleBindersB p w),
     ("streamTypes", fun _ => streamTypesB noRoles p src w G),
     ("streamRules", fun _ => streamRulesB noRoles p src w G), ("tables", fun _ => htab),
     ("projections", fun _ => projectionsB p src w G), ("iota", fun _ => iotaB p src w G ann)]
  match items.find? (fun x => !x.2 ()) with
  | some (n, _) => n
  | none => "ok"

def mapFirst {α : Type} (f : α → α) : List α → List α
  | [] => []
  | x :: xs => f x :: xs

/-- Mutations of an example's block and witness, each aimed at one field. -/
def mutations (p : PublicBlock) (w : RelaxedWitness) : List (String × PublicBlock × RelaxedWitness) :=
  let b := p.original
  [("none", p, w),
   ("noAux", { p with auxiliary := [] }, w),
   ("auxName", { p with auxiliary := mapFirst (fun a => { a with constant := { a.constant with name := .str .anonymous "zz" } }) p.auxiliary }, w),
   ("isK", { p with original := { b with members := mapFirst (fun m => { m with isK := true }) b.members } }, w),
   ("recFlag", { p with original := { b with recursive := !b.recursive } }, w),
   ("auxRhs", { p with auxiliary := mapFirst (fun a => { a with rules := mapFirst (fun r => { r with rhs := .bvar 7 }) a.rules }) p.auxiliary }, w),
   ("ctorFields", { p with original := { b with members := mapFirst (fun m => { m with ctors := mapFirst (fun c => { c with numFields := c.numFields + 1 }) m.ctors }) b.members } }, w),
   ("auxIdx", { p with auxiliary := mapFirst (fun a => { a with numIndices := a.numIndices + 1 }) p.auxiliary }, w),
   ("params", p, { w with params := w.params ++ [.sort .zero] }),
   ("sort", p, { w with sort := .zero }),
   ("holes", p, { w with holes := w.holes.map fun _ => .sort .zero }),
   ("gty", p, { w with gtys := mapFirst (fun _ => .sort .zero) w.gtys }),
   ("gen", p, { w with gens := mapFirst (mapFirst fun _ => .sort .zero) w.gens }),
   ("classMember", p, { w with classes := mapFirst (fun M => { M with nIdx := M.nIdx + 1 }) w.classes }),
   ("readRecs", p, { w with read := { w.read with recCls := w.read.recCls.reverse ++ [0] } })]

/-- The blocks of the examples' histories, whose facts the relation probes read. -/
def hist : List Block :=
  [VLean.FamilySoundness.NestedRose.listBlock, VLean.FamilySoundness.NestedBox.block.original]
def histAux : List RecursorRecord := VLean.FamilySoundness.NestedBox.block.auxiliary
def histPres : List Nat := [VLean.FamilySoundness.NestedBox.block.recPrefix]

def exampleCases {before : Context} {groups : List SourceGroup} (id : String) (g : DCtx)
    (prior : List VLean.Core.Admission.Declaration) (G : VLean.FamilySoundness.NestedRelaxedGate.GateCfg)
    (cd : Nat → Nat → Nat → Bool)
    (p : PublicBlock) (src : Sources before groups) (w : RelaxedWitness) : IO Unit := do
  define s!"groups-{id}" (ls kgroup groups)
  define s!"prior-{id}" (ls (fun (x : Nat × ConLeche.Name) => sp "t" [na x.1, dn x.2])
    (prior.flatMap VLean.Core.Admission.Declaration.constants))
  let ann := VLean.Core.Admission.Reserved.annotations (VLean.Core.Admission.canonical prior)
  define s!"ann-{id}" (ls (fun (i : Nat) => sp "t" [na i, op na (ann i)]) (List.range 32))
  define s!"pb-{id}" (kpub p)
  have : Decidable (VLean.Core.Admission.NewNames prior (.nested p)) := by
    unfold VLean.Core.Admission.NewNames; infer_instance
  emit "V23" "newNames" [sp "ref" [s!"prior-{id}"], sp "ref" [s!"pb-{id}"]]
    (bo (decide (VLean.Core.Admission.NewNames prior (.nested p))))
  have : Decidable (VLean.Core.Admission.NewNames [.nested p] (.nested p)) := by
    unfold VLean.Core.Admission.NewNames; infer_instance
  emit "V23" "newNames" [sp "ref" [s!"pb-{id}"], sp "ref" [s!"pb-{id}"]]
    (bo (decide (VLean.Core.Admission.NewNames [.nested p] (.nested p))))
  emit "V24" "unprotected" [sp "ref" [s!"pb-{id}"]]
    (bo (decide (∀ c ∈ p.constants, c.name ∉ VLean.Core.Admission.Reserved.protectedNames)))
  define s!"src-{id}" (ls kentry src.entries)
  define s!"w-{id}" (kwit w)
  define s!"ctx-{id}" g.term
  let g := { g with term := sp "ref" [s!"ctx-{id}"] }
  let P := sp "ref" [s!"pb-{id}"]
  let S := sp "ref" [s!"src-{id}"]
  let W := sp "ref" [s!"w-{id}"]
  define s!"b-{id}" (kblock p.original)
  blockCases p.original (sp "ref" [s!"b-{id}"])
  for a in p.auxiliary do termCases a.constant.type
  emit "V12" "recursors" [P] (ls krec p.recursors)
  emit "V12" "recPrefix" [P] (na p.recPrefix)
  emit "V12" "constants" [P] (ls kc p.constants)
  entryCases src.entries
  emit "V9" "environment" [S] (envS src.environment)
  emit "V15" "shape" [P, lv w.sort] (blk (shape p w.sort))
  for s in [ConLeche.Level.zero, .succ .zero, .param (.num .anonymous 0)] do
    emit "V15" "shape" [P, lv s] (blk (shape p s))
  emit "V16" "formerView" [S, P] (envS (formerView src p))
  emit "V16" "ctorView" [S, P] (envS (ctorView src p))
  for e in p.original.entries do
    emit "V16" "typedEntry" ["[0 1]", kc e.constant] (ci (typedEntry [.num .anonymous 0, .num .anonymous 1] e.constant))
  emit "V19" "generatedConsts" [P, W] (ls cv (generatedConsts (shape p w.sort).recs w.gtys))
  emit "V19" "rulesView" [S, P, W]
    (envS (generatedView (ctorView src p) (generatedConsts (shape p w.sort).recs w.gtys)))
  let c := relaxedCtx src p w
  emit "V20" "relaxedCtx" [S, P, W] (ctxS c)
  for e in src.entries ++ p.original.entries.map (fun e => SourceEntry.typeOnly e.constant.index 0 e.constant.type) do
    emit "V20" "relaxedCtxFind" [S, P, W, na e.index] (op ci (c.find? (.num .anonymous e.index)))
  for mi in [0, 3, p.recPrefix + 1] do
    emit "V18" "leadingParams" [na p.original.numParams, na mi] (ls vex (leadingParams p.original.numParams mi))
  for (f, s) in stages g p P do
    define s!"{f}-{id}" s.term
    let s := { s with term := sp "ref" [s!"{f}-{id}"] }
    let slots := (List.range 16)
    for c in slots do
      emit "V21" "columns" [s.term, na c] (columnsAt s.ctx c)
    probeRelations f s (p.original :: hist) (p.auxiliary ++ histAux) (p.recPrefix :: histPres)
  for c in List.range 16 do
    emit "V21" "columns" [g.term, na c] (columnsAt g.ctx c)
  producerCases id prior src p w []
  selectionCases id G src p w
  let ann := VLean.Core.Admission.Reserved.annotations (VLean.Core.Admission.canonical prior)
  for (name, p', w') in mutations p w do
    define s!"mpb-{id}-{name}" (kpub p')
    define s!"mw-{id}-{name}" (kwit w')
    emit "V40" "gateFirst" [id, name] (gateFirst ann cd G p' src w')
  -- `ruleKeys`: an extra group whose member repeats its first constructor, read by the first
  -- auxiliary's rules (the sources are unchanged; their proofs do not run).
  match p.auxiliary.head? with
  | some a =>
    let hit := groups.findSome? fun g => (g.members.find? fun m =>
      m.ctors.map (·.index) == a.rules.map (·.ctor)).map (g, ·)
    match hit with
    | some (g, m) =>
      match m.ctors.head?, a.rules.head? with
      | some k0, some r0 =>
        if m.ctors.length ≥ 2 then
          let m' : SourceMember := { m with ctors := m.ctors.map fun _ => k0 }
          let g' : SourceGroup := { g with members := g.members.map fun x => if x == m then m' else x }
          let a' := { a with rules := a.rules.map fun r => { r with ctor := k0.index, numFields := r0.numFields } }
          let p' := { p with auxiliary := a' :: p.auxiliary.tail }
          emit "V41" "gateRuleKeys" [id] (gateFirst ann cd G p' src w (groups ++ [g']))
          -- `ruleShapes`: the context also records the last rule's constructor with one more
          -- field, and that auxiliary rule claims it.
          match a.rules.getLast?, m.ctors.getLast? with
          | some rl, some kl =>
            let a2 := { a with rules := a.rules.map fun r =>
              if r.ctor == rl.ctor then { r with numFields := r.numFields + 1 } else r }
            let cd' : Nat → Nat → Nat → Bool := fun i np nf =>
              cd i np nf || (i == kl.index && np == g.numParams && nf == rl.numFields + 1)
            emit "V42" "gateRuleShapes" [id]
              (gateFirst ann cd' G { p with auxiliary := a2 :: p.auxiliary.tail } src w)
          | _, _ => pure ()
      | _, _ => pure ()
    | none => pure ()
  | none => pure ()
  probeRelations "before" g (p.original :: hist) (p.auxiliary ++ histAux) (p.recPrefix :: histPres)

/-- Hand-built entries the examples lack: a type-only slot, an alias and a definition. -/
def extraEntries : List SourceEntry :=
  [.typeOnly 7 2 (.pi (.sort (.param 1)) (.sort (.param 0))),
   .alias 8 3 (.succ .zero),
   .definition 9 1 (.sort (.succ (.param 0))) (.sort (.param 0))]


/-! ## Block shapes the six examples do not reach

The shapes are Lean declarations elaborated here; each kernel block (formers, constructors,
recursors and their rules) is read as a vlean block over a history of families and definitions,
the witness is computed by the Lean functions and producers the gate uses, and the gate decides. -/

def shapesSrc : String := "
set_option genSizeOfSpec false
inductive MyUnit : Type where
  | star : MyUnit
inductive MyList (α : Type u) : Type u where
  | nil : MyList α
  | cons : α → MyList α → MyList α
inductive MyPair (α β : Type) : Type where
  | mk : α → β → MyPair α β
inductive MyPBox (p : Prop) : Prop where
  | mk : p → MyPBox p
def MyU : Type := MyUnit
def MyOpt (α : Sort u) (d : α) : Sort u := α
inductive SIdx : MyUnit → Type where
  | mk : MyList (SIdx MyUnit.star) → SIdx MyUnit.star
inductive SProp : Prop where
  | a : SProp
  | b : MyPBox SProp → SProp
inductive SFields : Type where
  | mk : MyUnit → (MyUnit → SFields) → MyList SFields → SFields
inductive SApart : Type where
  | mk : MyList SApart → MyList (MyList SApart) → SApart
inductive SAlias : Type where
  | mk : MyList (MyPair MyUnit SAlias) → MyList (MyPair MyU SAlias) → SAlias
inductive SAnn : Type where
  | mk : MyOpt MyUnit MyUnit.star → MyList SAnn → SAnn
inductive SOpt : Type where
  | mk : optParam MyUnit MyUnit.star → MyList SOpt → SOpt
"

/-- The history: its families and definitions in order. -/
def shapeHistory : List (Lean.Name × Bool) :=
  [(`MyUnit, true), (`MyList, true), (`MyPair, true), (`MyPBox, true), (`MyU, false), (`MyOpt, false), (`optParam, false)]

def shapeHeads : List Lean.Name := [`SIdx, `SProp, `SFields, `SApart, `SAlias, `SAnn, `SOpt]

def lnm : Lean.Name → ConLeche.Name
  | .anonymous => .anonymous
  | .str p s => .str (lnm p) s
  | .num p k => .num (lnm p) k

structure Slots where
  map : Std.HashMap Lean.Name Nat := {}

def Slots.slot (s : Slots) (n : Lean.Name) : Except String Nat :=
  match s.map[n]? with
  | some k => .ok k
  | none => .error s!"no slot for {n}"

def vlev (lps : List Lean.Name) : Lean.Level → Except String VLean.Level
  | .zero => .ok .zero
  | .succ u => return .succ (← vlev lps u)
  | .max a b => return .max (← vlev lps a) (← vlev lps b)
  | .imax a b => return .imax (← vlev lps a) (← vlev lps b)
  | .param n => match lps.idxOf? n with
    | some i => .ok (.param i)
    | none => .error s!"level {n}"
  | _ => .error "level mvar"

def vexp (s : Slots) (lps : List Lean.Name) : Lean.Expr → Except String VLean.Expr
  | .bvar i => .ok (.bvar i)
  | .sort u => return .sort (← vlev lps u)
  | .const n us => return .const (← s.slot n) (← us.mapM (vlev lps))
  | .app f a => return .app (← vexp s lps f) (← vexp s lps a)
  | .lam _ t b _ => return .lam (← vexp s lps t) (← vexp s lps b)
  | .forallE _ t b _ => return .pi (← vexp s lps t) (← vexp s lps b)
  | .letE _ t v b _ => return .letE (← vexp s lps t) (← vexp s lps v) (← vexp s lps b)
  | .lit (.natVal n) => .ok (.natLit n)
  | .lit (.strVal x) => .ok (.strLit x)
  | .mdata _ e => vexp s lps e
  | .proj n i e => return .proj (← s.slot n) i (← vexp s lps e)
  | e => .error s!"unexpected {e}"

def vconst (env : Lean.Environment) (s : Slots) (n : Lean.Name) : Except String Constant := do
  let some c := env.find? n | .error s!"missing {n}"
  return ⟨← s.slot n, lnm n, ← vexp s c.levelParams c.type⟩

/-- A kernel inductive block as a vlean block, with its auxiliary recursors. -/
def vblock (env : Lean.Environment) (s : Slots) (head : Lean.Name) :
    Except String (Block × List RecursorRecord) := do
  let some (.inductInfo iv) := env.find? head | .error s!"no block {head}"
  let mut members : List Member := []
  let mut large := false
  for m in iv.all do
    let some (.inductInfo mv) := env.find? m | .error "member"
    let some (.recInfo rv) := env.find? (m ++ `rec) | .error "rec"
    large := rv.levelParams.length > iv.levelParams.length
    let mut ctors : List Constructor := []
    for c in mv.ctors do
      let some (.ctorInfo cv) := env.find? c | .error "ctor"
      let some rule := rv.rules.find? (·.ctor == c) | .error "rule"
      ctors := ctors ++ [⟨← vconst env s c, cv.numFields, ← vexp s rv.levelParams rule.rhs⟩]
    members := members ++ [⟨← vconst env s m, mv.numIndices, ctors, ← vconst env s (m ++ `rec), rv.k⟩]
  let b : Block := ⟨iv.levelParams.length, iv.numParams, members, iv.isRec, large⟩
  let mut aux : List RecursorRecord := []
  for i in [0:iv.numNested] do
    let n := iv.all.head! ++ Lean.Name.mkSimple s!"rec_{i + 1}"
    let some (.recInfo rv) := env.find? n | .error s!"no {n}"
    let rules ← rv.rules.mapM fun r => do
      return (⟨← s.slot r.ctor, r.nfields, ← vexp s rv.levelParams r.rhs⟩ : RuleRecord)
    aux := aux ++ [⟨← vconst env s n, rv.numIndices, rules⟩]
  return (b, aux)

/-- The names a block declares, in slot order. -/
def blockNames (env : Lean.Environment) (head : Lean.Name) : List Lean.Name :=
  match env.find? head with
  | some (.inductInfo iv) =>
    let ctors := iv.all.flatMap fun m => match env.find? m with
      | some (.inductInfo mv) => mv.ctors
      | _ => []
    iv.all ++ ctors ++ iv.all.map (· ++ `rec) ++
      (List.range iv.numNested).map fun i => iv.all.head! ++ Lean.Name.mkSimple s!"rec_{i + 1}"
  | _ => [head]

def dPoint (g : DCtx) (i n : Nat) (t v : VLean.Expr) : DCtx where
  ctx := VLean.Core.Admission.publish g.ctx i n t (some v) .definition 0 false false none none
  term := sp "ctx-point" [na i, na n, vex t, vex v, g.term]
  ct c n' t' q := by
    haveI := g.ct c n' t' q; dsimp only [VLean.Core.Admission.publish]; infer_instance
  cvl c v' q := by
    haveI := g.cvl c v' q; dsimp only [VLean.Core.Admission.publish]; infer_instance
  rd := g.rd
  co := g.co
  idt := g.idt
  cd := g.cd
  rk := g.rk
  ri := g.ri

def shapeGate : VLean.FamilySoundness.NestedRelaxedGate.GateCfg :=
  ⟨none, none, 32, 32, 16, 16, 8, 16, 1024, 16, 8⟩

open VLean.FamilySoundness.NestedRelaxedGate VLean.FamilySoundness.NestedPublicRootProducer in
/-- The witness the gate's producers compute for a block, or the first step that fails. -/
def buildWitness {before : Context} {groups : List SourceGroup} (G : GateCfg) (p : PublicBlock)
    (src : Sources before groups) : Except String RelaxedWitness := do
  let b := p.original
  let some m0 := b.members.head? | .error "members"
  let some (_, res) := ConLeche.Expr.stripPis (b.numParams + m0.numIndices)
    (encode (formals b.numUniverses) m0.former.type) | .error "former telescope"
  let .sort sort := res | .error "former sort"
  let sh0 := shape p sort
  let some cv0 := sh0.formers.head? | .error "former"
  let some (params, _) := ConLeche.openPisAtFvars sh0.nP cv0.type 0 | .error "params"
  let fe := ConLeche.mkFEnv src.environment
  let some read := ConLeche.classRead sh0.nP (ConLeche.classNPcOf sh0 fe) sh0.recs | .error "classRead"
  let some classes := pubMajors fe sh0 params read | .error "pubMajors"
  let w0 : RelaxedWitness := ⟨⟨sort, params, [], read, classes, ⟨0, [], [], [], [], [], .zero, []⟩, []⟩, [], [], []⟩
  let ctx := relaxedCtx src p w0
  let some holes := ConLeche.nestHoles ctx | .error "nestHoles"
  let w1 := { w0 with holes := holes }
  let cfg := walkCfg noRoles p src w1 G
  let some rootRows := rootCertB cfg G.gas G.mfuel (nselOf sh0 params holes) sh0 params holes
    | .error "root walk"
  let seedRows ← (ConLeche.classSeeds ctx holes classes).mapM fun s =>
    match seedB cfg G.gas (seedFuelOf s) s with
    | some rows => .ok rows
    | none => .error "seed walk"
  let rows := rootRows ++ seedRows.flatten
  let data := classes.map fun M => M.ctors.map fun c =>
    ((rows.find? fun e => e.ctor == c.1.name && e.ds == M.ds && e.lvls == M.lvls).map (·.ty)).getD default
  let some gen := pubGenWithData fe sh0 params read data | .error "generator"
  let gtys ← read.recCls.mapM fun c => match ConLeche.classGenRecTy gen c with
    | some t => .ok t
    | none => .error "classGenRecTy"
  let cvs := generatedConsts sh0.recs gtys
  let gens ← (sh0.recs.zip read.recCls).mapM fun (rc, c) =>
    (gen.ctors.getD c []).mapM fun x =>
      match ConLeche.classGenRule gen (ConLeche.classRecOf read.recCls cvs)
          (rc.cvR.levelParams.map .param) c x with
      | some g => .ok g
      | none => .error "classGenRule"
  let tables := (ConLeche.blockTables sh0 sh0.members).getD []
  return ⟨⟨sort, params, holes, read, classes, gen, tables⟩, data, gtys, gens⟩

/-- A shape's cases: its definitions, the gate's verdict on it and on its aimed mutations. -/
def shapeCases {before : Context} {groups : List SourceGroup} (id : String) (g : DCtx)
    (priorConsts : List (Nat × ConLeche.Name)) (ann : Nat → Option Nat)
    (cd : Nat → Nat → Nat → Bool) (p : PublicBlock) (src : Sources before groups)
    (muts : RelaxedWitness → List (String × PublicBlock × RelaxedWitness × (Nat → Option Nat))) :
    IO Unit := do
  let G := shapeGate
  define s!"pb-{id}" (kpub p)
  match buildWitness G p src with
  | .error step => define s!"built-{id}" (sp "failed" [step])
  | .ok w =>
    define s!"built-{id}" "built"
    define s!"groups-{id}" (ls kgroup groups)
    define s!"prior-{id}" (ls (fun (x : Nat × ConLeche.Name) => sp "t" [na x.1, dn x.2]) priorConsts)
    define s!"ann-{id}" (ls (fun (i : Nat) => sp "t" [na i, op na (ann i)]) (List.range 32))
    define s!"src-{id}" (ls kentry src.entries)
    define s!"w-{id}" (kwit w)
    define s!"ctx-{id}" g.term
    define s!"G-{id}" (sp "gate" [na G.nfuel, na G.ifuel, na G.wfuel, na G.tfuel, na G.afuel, na G.gas,
      na G.mfuel, na G.siteFuel, na G.iotaFuel])
    for (name, p', w', ann') in ("none", p, w, ann) :: muts w do
      define s!"mpb-{id}-{name}" (kpub p')
      define s!"mw-{id}-{name}" (kwit w')
      define s!"mann-{id}-{name}" (ls (fun (i : Nat) => sp "t" [na i, op na (ann' i)]) (List.range 32))
      emit "V40" "gateFirst" [id, name] (gateFirst ann' cd G p' src w')

open VLean.FamilySoundness.NestedRelaxedGate in
unsafe def shapes : IO Unit := do
  Lean.enableInitializersExecution
  Lean.initSearchPath (← Lean.findSysroot)
  let inputCtx := Lean.Parser.mkInputContext ("import Init\n" ++ shapesSrc) "<shapes>"
  let (header, parserState, messages) ← Lean.Parser.parseHeader inputCtx
  let (lenv, messages) ← Lean.Elab.processHeader header {} messages inputCtx
  let st ← Lean.Elab.IO.processCommands inputCtx parserState (Lean.Elab.Command.mkState lenv messages {})
  for m in st.commandState.messages.toList do
    if m.severity == .error then throw (IO.userError (← m.toString))
  let env := st.commandState.env
  -- Slots: the history's names, then each shape's.
  let names := shapeHistory.flatMap (fun (n, fam) => if fam then blockNames env n else [n]) ++
    shapeHeads.flatMap (blockNames env)
  let slots : Slots := ⟨names.zipIdx.foldl (fun m (n, i) => m.insert n i) {}⟩
  let ok {α} (x : Except String α) : IO α := match x with
    | .ok a => pure a
    | .error e => throw (IO.userError e)
  -- The history's context, sources, groups and constants.
  let mut g := dEmpty
  let mut entries : List SourceEntry := []
  let mut groups : List SourceGroup := []
  let mut consts : List (Nat × ConLeche.Name) := []
  let mut ctorData : List (Nat × Nat × Nat) := []
  for (n, fam) in shapeHistory do
    if fam then
      let (b, _) ← ok (vblock env slots n)
      g := dPublished g b
      let grp := SourceGroup.ofBlock b
      groups := grp :: groups
      for m in grp.members do
        entries := entries ++ [.former grp m]
      for (m, sm) in b.members.zip grp.members do
        for (c, j) in m.ctors.zipIdx do
          entries := entries ++ [.ctor grp sm c.toConstant j c.numFields]
          ctorData := ctorData ++ [(c.index, b.numParams, c.numFields)]
      consts := consts ++ b.entries.map fun e => (e.constant.index, e.constant.name)
    else
      let some (.defnInfo dv) := env.find? n | throw (IO.userError s!"no def {n}")
      let i ← ok (slots.slot n)
      let t ← ok (vexp slots dv.levelParams dv.type)
      let v ← ok (vexp slots dv.levelParams dv.value)
      g := dPoint g i dv.levelParams.length t v
      entries := entries ++ (match t, v with
        | .sort s, .const tgt [] => if dv.levelParams.isEmpty then [.alias i tgt s] else [.definition i dv.levelParams.length t v]
        | _, _ => [.definition i dv.levelParams.length t v])
      consts := consts ++ [(i, lnm n)]
  let src : Sources g.ctx groups := ⟨entries, unsafeCast (), unsafeCast (), unsafeCast ()⟩
  let cd : Nat → Nat → Nat → Bool := fun i np nf => ctorData.contains (i, np, nf)
  let optSlot ← ok (slots.slot `MyOpt)
  let optParamSlot ← ok (slots.slot `optParam)
  let ann : Nat → Option Nat := fun i => if i == optSlot || i == optParamSlot then some 2 else none
  let none' : Nat → Option Nat := fun _ => none
  for head in shapeHeads do
    let (b, aux) ← ok (vblock env slots head)
    let p : PublicBlock := ⟨b, aux⟩
    let id := s!"s-{head}"
    let muts : RelaxedWitness → List (String × PublicBlock × RelaxedWitness × (Nat → Option Nat)) :=
      fun w =>
        [("noAnn", p, w, none'),
         ("large", { p with original := { p.original with large := !p.original.large } },
            match pubGenWithData (ConLeche.mkFEnv src.environment)
                (shape { p with original := { p.original with large := !p.original.large } } w.sort)
                w.params w.read w.data with
            | some gen => { w with gen := gen }
            | none => w, ann)]
    shapeCases id g consts ann cd p src muts

end NFx

open NFx VLean.Core.Families VLean.Core.Families.Nested.PublicCheck VLean.FamilySoundness in
unsafe def main : IO Unit := do
  shapes
  let _ ← (randomCases 400).run 20261210
  entryCases extraEntries
  emit "V22" "protectedNames" [] (ls dn VLean.Core.Admission.Reserved.protectedNames)
  for n in [0, 1, 3] do emit "V7" "formals" [na n] (ls nm (formals n))
  let user := dPublished dEmpty NestedRose.listBlock
  let kb : Block := { NestedRose.listBlock with
    members := NestedRose.listBlock.members.map fun m => { m with isK := true } }
  probeRelations "k" (dPublished dEmpty kb) [kb] [] []
  let box := dPubNested user NestedBox.block
  exampleCases "rose" user NestedRose.rprior NestedRose.rG NestedRose.rcd NestedRose.block NestedRose.roseSources NestedRose.rw
  exampleCases "syntax" user NestedRose.rprior NestedSyntax.rG NestedRose.rcd NestedSyntax.block NestedRose.roseSources NestedSyntax.rw
  exampleCases "box" user NestedRose.rprior NestedBox.rG NestedRose.rcd NestedBox.block NestedRose.roseSources NestedBox.rw
  exampleCases "mutual" user NestedRose.rprior NestedMutual.rG NestedRose.rcd NestedMutual.block NestedRose.roseSources NestedMutual.rw
  exampleCases "layers" user NestedRose.rprior NestedLayers.rG NestedRose.rcd NestedLayers.block NestedRose.roseSources NestedLayers.rw
  exampleCases "throughbox" box NestedBox.hist2 NestedThroughBox.rG NestedThroughBox.rcd2 NestedThroughBox.block NestedBox.sources2 NestedThroughBox.rw
