import Proof.AdmissionSoundness.Install
import ConLeche.Model.BasisQuot
import ConLeche.Model.BasisEq

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.AdmissionRules VLean.CoreSoundness
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem

-- Four circuit roles. Quot.sound is an axiom and has no quotient admission row.
inductive Part where | former | ctor | lift | ind deriving DecidableEq

def kind : Part → Cell | .former => 7 | .ctor => 8 | .lift => 9 | .ind => 10
def qkind : Part → ConLeche.QuotKind | .former => .type | .ctor => .ctor | .lift => .lift | .ind => .ind
def pin (k : Part) := ConLeche.quotPin (qkind k)

def typeHash (s : Store) : Part → Digest
  | .former => s.quot0Type | .ctor => s.quot1Type | .lift => s.quot2Type | .ind => s.quot3Type
def address (s : Store) : Part → Digest
  | .former => s.quot0Address | .ctor => s.quot1Address | .lift => s.quot2Address | .ind => s.quot3Address

-- The type digests computed by vlean_hash::quotient::package() at c192d6dd.
def rustType : Part → Digest
  | .former => #v[0x4afc9ac2, 0x239e6091, 0x6265f39d, 0x4cebaece,
      0x23319169, 0x3e69ce1d, 0x330a1cf8, 0x6bfb7b27]
  | .ctor => #v[0x392fba3d, 0x5e365a18, 0x23e7a0de, 0x3ca09c8e,
      0x1810fd7a, 0x47b2e589, 0x1bf32cf9, 0x311dba55]
  | .lift => #v[0x73e27d27, 0x72956054, 0x13d414c5, 0x31f48861,
      0x6c5eea4b, 0x02fcd525, 0x31de82cd, 0x45f1d55a]
  | .ind => #v[0x02444cce, 0x0639bb85, 0x286f97c2, 0x5dfccad6,
      0x3fd1b088, 0x07b60a90, 0x502d85a1, 0x2f500abe]

def publication (s : Store) (i : Cell) (core : Digest) : List Publication :=
  let c := s.slot i
  [⟨1,.free,.address i c.address⟩,⟨1,.free,.exportCore i core⟩,
   ⟨1,.free,.constType i c.u c.ty c.rank⟩,⟨1,.free,.admitted i c.rank⟩]

set_option maxHeartbeats 1500000 in
theorem quotientReads {s : Store} {j : Inputs s} (k : Part) (i : Cell) {core : Digest}
    (role : (s.slot i).kind = kind k) (row : Admission s j (publication s i core)) :
    j.available (.exprHash (s.slot i).ty (typeHash s k)) ∧ (s.slot i).address = address s k ∧
    (s.slot i).u.val = (pin k).toConstantVal.levelParams.length ∧
    (s.axiomSet (s.slot i).axioms).digest = s.emptyAxioms ∧
    (s.axiomSet (s.expr (s.slot i).ty).axioms).digest = s.emptyAxioms ∧
    ∃ eq q, (s.slot eq).kind = 4 ∧ j.available (.address eq s.eqAddress) ∧
      j.available (.exprHash (s.slot eq).ty s.eqType) ∧ j.available (.constType eq 1 (s.slot eq).ty q) ∧
      Lt28 q (s.slot i).rank := by
  have head : (publication s i core).head?.map Publication.fact = some (.address i (s.slot i).address) := rfl
  generalize he : publication s i core = pubs at row head
  cases row <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
    expose_names
    first | rw [‹(s.slot c).kind = 0›] at role
          | rw [‹(s.slot c).kind = 1›] at role
          | rw [‹(s.slot c).kind = 2›] at role
          | rw [‹(s.slot c).kind = 3›] at role
          | rw [‹(s.slot c).kind = 7›] at role
          | rw [‹(s.slot c).kind = 8›] at role
          | rw [‹(s.slot c).kind = 9›] at role
          | rw [‹(s.slot c).kind = 10›] at role
    cases k <;> try (exact (of_decide_eq_false rfl role).elim)
  all_goals
    expose_names
    refine ⟨(‹j.read (.exprHash (s.slot c).ty _)›).1,?_,?_,by assumption,by assumption,
      eq,premise0Rank,by assumption,(‹j.read (.address eq _)›).1,(‹j.read (.exprHash (s.slot eq).ty _)›).1,
      (‹j.read (.constType eq ..)›).1,?_⟩
    · assumption
    · rw [‹(s.slot c).u = _›]; rfl
    · rwa [‹(s.slot c).rank = rank›]

-- The basis Eq installer consumes three freshness checks. Its result exposes the
-- actual stored indexed family, including the recursor's rule and the fixed point.
theorem installEqPins {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (fresh : ∀ c ∈ [ConLeche.eqI, ConLeche.eqReflA, ConLeche.eqRecA], E.find? c.name = none) :
    ∃ m' : EnvModel V (eqEnv₃ E), m'.M = eqM₃ m.M ∧
      m'.lfpBlocks = eqDatum V :: m.lfpBlocks ∧
      ∀ c ∈ [ConLeche.eqI, ConLeche.eqReflA, ConLeche.eqRecA], (eqEnv₃ E).find? c.name = some c := by
  have h1 := fresh ConLeche.eqI (by simp)
  have h2 : (eqEnv₁ E).find? ConLeche.eqReflA.name = none :=
    (find?_consC_ne (c₀ := ConLeche.eqI) (by decide)).trans (fresh _ (by simp))
  have h3 : (eqEnv₂ E).find? ConLeche.eqRecA.name = none :=
    (find?_consC_ne (c₀ := ConLeche.eqReflA) (by decide)).trans
      ((find?_consC_ne (c₀ := ConLeche.eqI) (by decide)).trans (fresh _ (by simp)))
  obtain ⟨_,m',hm,hl⟩ := declBasisEq consTransport m (env₃ := eqEnv₃ E)
    ⟨Option.isNone_iff_eq_none.mpr h1,Option.isNone_iff_eq_none.mpr h2,
      Option.isNone_iff_eq_none.mpr h3,rfl⟩
  refine ⟨m',hm,hl,?_⟩
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> rfl

-- Which predecessor lookups are forced by resolution of the declared template?
-- The lift type contains Eq and Quot. Its equation also requires Quot.mk.
private theorem predecessors (E : ConLeche.Env) (k : Part)
    (resolved : (pin k).toConstantVal.type.constsResolve E)
    (eq : (E.find? ConLeche.eqName).isSome)
    (mk : k = .lift → (E.find? ConLeche.quotMkName).isSome) :
    ConLeche.quotPredsOk E.find? (qkind k) := by
  open ConLeche ConLeche.BasisDSL in
    cases k with
    | former => exact eq
    | ctor =>
      change (E.find? quotName).isSome = true
      change quotMkA.toConstantVal.type.constsResolve E = true at resolved
      simpa [quotMkA, quotRel, piI, pi, piA, ap2, cnst, srt, prop, bv,
        ConstantInfo.toConstantVal, Expr.constsResolve] using resolved
    | lift =>
      change quotLiftA.toConstantVal.type.constsResolve E = true at resolved
      change ((E.find? eqName).isSome && (E.find? quotName).isSome && (E.find? quotMkName).isSome) = true
      simp [quotLiftA, quotRel, quotLiftF, quotLiftH, piI, pi, piA, ap2, ap3, cnst, srt, prop, bv,
        ConstantInfo.toConstantVal, Expr.constsResolve, eq] at resolved
      simp [eq,resolved,mk rfl]
    | ind =>
      change quotIndA.toConstantVal.type.constsResolve E = true at resolved
      simp [quotIndA, quotRel, quotIndMk, quotIndMotive, piI, pi, piA, ap2, ap3, cnst, srt, prop, bv,
        ConstantInfo.toConstantVal, Expr.constsResolve] at resolved
      exact Bool.and_eq_true_iff.mpr ⟨resolved.1,resolved.2.1⟩

theorem installQuotientMember {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    {s : Store} {j : Inputs s} (k : Part) (i : Cell) (names : Names)
    (mapping : names.constant i.val = (pin k).name)
    (role : (s.slot i).kind = kind k) (row : ∃ core, Admission s j (publication s i core))
    (pins : typeHash s k = rustType k)
    (binds : j.available (.exprHash (s.slot i).ty (rustType k)) → (s.slot i).address = address s k →
      term (declarationNames names (pin k).toConstantVal.levelParams) id (s.term (s.slot i).ty) =
        (pin k).toConstantVal.type)
    (resolves : (term (declarationNames names (pin k).toConstantVal.levelParams) id
      (s.term (s.slot i).ty)).constsResolve E)
    (priorType : ∀ t u rank, j.available (.constType t u (s.slot t).ty rank) → Lt28 rank (s.slot i).rank →
      (E.find? (names.constant t.val)).isSome)
    (eqName : ∀ t, (s.slot t).kind = 4 → j.available (.address t s.eqAddress) →
      j.available (.exprHash (s.slot t).ty s.eqType) → names.constant t.val = ConLeche.eqName)
    (mkName : ∀ t, (s.slot t).kind = 8 → j.available (.address t s.quot1Address) →
      names.constant t.val = ConLeche.quotMkName)
    (mkRead : k = .lift → ∃ t rank, (s.slot t).kind = 8 ∧ j.available (.address t s.quot1Address) ∧
      j.available (.constType t 1 (s.slot t).ty rank) ∧ Lt28 rank (s.slot i).rank)
    (fresh : E.find? (names.constant i.val) = none) :
    ∃ m' : EnvModel V (E.consC (pin k)), m'.M = MWith m.M (names.constant i.val) (quotLeafK V (qkind k)) ∧
      m'.lfpBlocks = m.lfpBlocks ∧ (E.consC (pin k)).find? (names.constant i.val) = some (pin k) ∧
      (s.slot i).u.val = (pin k).toConstantVal.levelParams.length ∧
      term (declarationNames names (pin k).toConstantVal.levelParams) id (s.term (s.slot i).ty) =
        (pin k).toConstantVal.type := by
  have reads := quotientReads k i role row.choose_spec
  have decoded := binds (pins ▸ reads.1) reads.2.1
  obtain ⟨e,q,ei,ea,eh,et,er⟩ := reads.2.2.2.2.2
  have he := eqName e ei ea eh ▸ priorType e 1 q et er
  have hm (h : k = .lift) : (E.find? ConLeche.quotMkName).isSome := by
    obtain ⟨t,r,tk,ta,ty,tr⟩ := mkRead h
    exact mkName t tk ta ▸ priorType t 1 r ty tr
  obtain ⟨m',val,blocks⟩ := declQuot consTransport m (predecessors E k (decoded ▸ resolves) he hm)
    (Option.isNone_iff_eq_none.mpr (mapping ▸ fresh))
  exact ⟨m',mapping ▸ val,blocks,mapping ▸ ConLeche.Env.find?_cons_self _ _,reads.2.2.1,decoded⟩

def installed (E : ConLeche.Env) : ConLeche.Env :=
  (((E.consC (pin .former)).consC (pin .ctor)).consC (pin .lift)).consC (pin .ind)

-- A prefix containing Eq supports installation in package order. Existing
-- batch-wide lookups determine the arities and type digests. The hash
-- assumption binds only these four observed digests to their decoded types.
theorem installQuotientPackage {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    {s : Store} {j : Inputs s} (slot : Part → Cell) (names : Names)
    (mapping : ∀ k, names.constant (slot k).val = (pin k).name)
    (trace : ∀ k, (s.slot (slot k)).kind = kind k ∧ ∃ core, Admission s j (publication s (slot k) core))
    (pins : ∀ k, typeHash s k = rustType k)
    (binds : ∀ k i, j.available (.exprHash (s.slot i).ty (rustType k)) →
      (s.slot i).address = address s k →
      term (declarationNames names (pin k).toConstantVal.levelParams) id (s.term (s.slot i).ty) =
        (pin k).toConstantVal.type)
    (eqPrefix : ∀ i q, (s.slot i).kind = 4 → j.available (.address i s.eqAddress) →
      j.available (.exprHash (s.slot i).ty s.eqType) → j.available (.constType i 1 (s.slot i).ty q) →
      Lt28 q (s.slot (slot .former)).rank → (E.find? ConLeche.eqName).isSome)
    (fresh : ∀ k, E.find? (pin k).name = none) :
    ∃ m' : EnvModel V (installed E), AgreeOn E m.M m'.M ∧ m'.lfpBlocks = m.lfpBlocks ∧
      ∀ k, (installed E).find? (names.constant (slot k).val) = some (pin k) ∧
        (s.slot (slot k)).u.val = (pin k).toConstantVal.levelParams.length ∧
        term (declarationNames names (pin k).toConstantVal.levelParams) id (s.term (s.slot (slot k)).ty) =
          (pin k).toConstantVal.type ∧ m'.M (pin k).name = quotLeafK V (qkind k) := by
  have reads k := quotientReads k (slot k) (trace k).1 (trace k).2.choose_spec
  obtain ⟨eq,q,role,addr,hash,typed,rank⟩ := (reads .former).2.2.2.2.2
  have eqFound := eqPrefix eq q role addr hash typed rank
  let e1 := E.consC (pin .former)
  let e2 := e1.consC (pin .ctor)
  let e3 := e2.consC (pin .lift)
  have f1 := fresh .former
  have f2 : e1.find? (pin .ctor).name = none :=
    (find?_consC_ne (c₀ := pin .former) (by decide)).trans (fresh .ctor)
  have f3 : e2.find? (pin .lift).name = none := by
    unfold e2 e1
    rw [find?_consC_ne (c₀ := pin .ctor) (by decide),find?_consC_ne (c₀ := pin .former) (by decide),fresh]
  have f4 : e3.find? (pin .ind).name = none := by
    unfold e3 e2 e1
    rw [find?_consC_ne (c₀ := pin .lift) (by decide),find?_consC_ne (c₀ := pin .ctor) (by decide),
      find?_consC_ne (c₀ := pin .former) (by decide),fresh]
  have q1 : e1.find? ConLeche.quotName = some (pin .former) := ConLeche.Env.find?_cons_self _ _
  have q2 : e2.find? ConLeche.quotMkName = some (pin .ctor) := ConLeche.Env.find?_cons_self _ _
  obtain ⟨m1,hm1,hl1⟩ := declQuot consTransport (k := .type) m eqFound (Option.isNone_iff_eq_none.mpr f1)
  obtain ⟨m2,hm2,hl2⟩ := declQuot consTransport (k := .ctor) m1 (congrArg Option.isSome q1)
    (Option.isNone_iff_eq_none.mpr f2)
  have qIn2 : (e2.find? ConLeche.quotName).isSome := by
    unfold e2; rw [find?_consC_ne (c₀ := pin .ctor) (by decide),q1]; rfl
  have eqIn2 : (e2.find? ConLeche.eqName).isSome := by
    unfold e2 e1
    rw [find?_consC_ne (c₀ := pin .ctor) (by decide),find?_consC_ne (c₀ := pin .former) (by decide)]
    exact eqFound
  obtain ⟨m3,hm3,hl3⟩ := declQuot consTransport (k := .lift) m2
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨eqIn2,qIn2⟩,congrArg Option.isSome q2⟩)
    (Option.isNone_iff_eq_none.mpr f3)
  have preInd : ConLeche.quotPredsOk e3.find? .ind = true := by
    change ((e3.find? ConLeche.quotName).isSome && (e3.find? ConLeche.quotMkName).isSome) = true
    unfold e3
    rw [find?_consC_ne (c₀ := pin .lift) (n := ConLeche.quotName) (by decide),
      find?_consC_ne (c₀ := pin .lift) (n := ConLeche.quotMkName) (by decide),qIn2,q2]; rfl
  obtain ⟨m4,hm4,hl4⟩ := declQuot consTransport (k := .ind) m3 preInd (Option.isNone_iff_eq_none.mpr f4)
  refine ⟨m4,?_,hl4.trans (hl3.trans (hl2.trans hl1)),?_⟩
  · intro n hn
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp hn
    have ne (k : Part) : n ≠ (pin k).name := by rintro rfl; rw [fresh] at hc; contradiction
    rw [hm4,hm3,hm2,hm1]
    exact ((MWith_ne _ _ (ne .ind)).trans ((MWith_ne _ _ (ne .lift)).trans
      ((MWith_ne _ _ (ne .ctor)).trans (MWith_ne _ _ (ne .former))))).symm
  · intro k
    rw [mapping]
    refine ⟨?_,(reads k).2.2.1,binds k _ (pins k ▸ (reads k).1) (reads k).2.1,?_⟩
    · cases k <;> rfl
    · rw [hm4,hm3,hm2,hm1]
      cases k <;> rfl

end VLean.AdmissionSoundness.QuotientPackage
