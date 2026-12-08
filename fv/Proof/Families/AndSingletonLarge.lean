import Proof.Families.IndexedFrame
import Proof.Families.IndexedSyntax
import Proof.Families.SingletonNamedReplay
import Proof.Families.MutualConstructorFields
import Proof.CoreSoundness.LegacyInversion
import Proof.TermAdmission.ListReplayShape
import Proof.TermAdmission.NatLeReplayShape

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model
open VLean.TermAdmission.ReservedListShape
open VLean.TermAdmission.ReservedNatLeShape (PlainLevels linstId)

/-- A local whose type is `Prop` itself has a proof-valued type. -/
private theorem propLocalSort {Γ : Context} {d : Nat} {l : Level}
    (typed : HasSort Γ (.fvar d (.sort .zero)) l) : l = .zero := by
  obtain ⟨a, checked, sorts⟩ := typed
  cases checked with
  | step inputs rule premises =>
    cases rule with
    | core row =>
      cases row with
      | base row =>
        cases row with
        | check_fvar _ _ output =>
          rcases sorts with eq | red
          · cases Expr.sort.inj eq; rfl
          · exact False.elim (VLean.Core.Examples.Inversion.noSort red)

private theorem getElem?_exists {α : Type _} : ∀ (xs : List α) (i : Nat),
    i < xs.length → ∃ x, xs[i]? = some x
  | [], i, h => by cases i <;> simp at h
  | x :: xs, 0, _ => ⟨x, rfl⟩
  | x :: xs, i + 1, h => by
    have hi : i < xs.length := by simpa using h
    obtain ⟨y, hy⟩ := getElem?_exists xs i hi
    exact ⟨y, by simpa using hy⟩

/-- The `visible` half of a genuine indexed field certificate forces its
flag when every opened field domain is a proposition local. -/
theorem IndexedFieldSorts.twoPropDomainsErasable
    {ΓF : Context} {fields domains resultIndices : List Expr}
    {blockLevel : Level} {sorts : List Level} {erased : Bool}
    (certificate : IndexedFieldSorts ΓF fields domains resultIndices blockLevel sorts erased)
    (domainCount : domains.length = fields.length)
    (domainsProp : ∀ (i : Nat) (d : Expr), domains[i]? = some d →
      ∃ depth, d = Expr.fvar depth (.sort .zero)) :
    erased = true := by
  apply certificate.visible.mpr
  intro i x l fieldAt sortAt
  have iFields : i < fields.length := (List.getElem?_eq_some_iff.mp fieldAt).1
  have iDomains : i < domains.length := by simpa [domainCount] using iFields
  obtain ⟨d, domainAt⟩ := getElem?_exists domains i iDomains
  obtain ⟨depth, domainEq⟩ := domainsProp i d domainAt
  have typed := (certificate.formed i d l domainAt sortAt).1
  rw [domainEq] at typed
  have levelZero := propLocalSort typed
  left
  simp [levelZero, Level.isZero]

/-- With the exact one-constructor erasure vector, the checked elimination
choice makes the block large as soon as its sole flag is true. -/
theorem IndexedElimination.singletonLargeOfErased
    {b : Block} {m : Member} {blockLevel : Level} {erasure : List Bool}
    (choice : IndexedElimination b m blockLevel erasure)
    (one : m.ctors.length = 1) (erasureCount : erasure.length = 1)
    (flag : erasure[0]? = some true) : b.large = true := by
  have vector : erasure = [true] := by
    obtain ⟨x, eq⟩ := List.length_eq_one_iff.mp erasureCount
    have atZero : erasure[0]? = some x := by simp [eq]
    have xTrue : x = true := Option.some.inj (atZero.symm.trans flag)
    rw [eq, xTrue]
  rw [choice.large, one, vector]
  simp


/-- The part of an indexed constructor row needed to identify all its field
sorts as `Prop`. -/
def PropDomainEvidence {ann : Nat → Option Nat} {ΓF ΓR : Context}
    {b : Block} {m : Member} {c : Constructor} {params prefixVars : List Expr}
    {motive minor : Expr} {blockLevel : Level} {erased : Bool}
    (cert : IndexedConstructor ann ΓF ΓR b m c params prefixVars motive minor blockLevel erased) : Prop :=
  ∃ shifted fields paramDomains domains resultIndices minorDepth minorType sorts,
    IndexedConstructorOpening ann ΓF b m c params fields prefixVars paramDomains domains resultIndices shifted ∧
    IndexedFieldSorts ΓF fields domains resultIndices blockLevel sorts erased ∧
    IndexedMinor fields prefixVars resultIndices motive minor
      (apps (.const c.index (universes b.numUniverses b.large.toNat)) (params ++ fields))
      minorDepth minorType c.rhs ∧
    IndexedEquation ΓR (b.numUniverses+b.large.toNat) prefixVars fields resultIndices
      (.const m.recursor.index (universes (b.numUniverses+b.large.toNat) 0))
      (apps (.const c.index (universes b.numUniverses b.large.toNat)) (params ++ fields)) c.rhs ∧
    ∀ (i : Nat) (d : Expr), domains[i]? = some d →
      ∃ depth, d = Expr.fvar depth (.sort .zero)

/-- For the genuine indexed member certificate, a singleton And row with
proposition-local field domains is large. The erasure-vector length comes
from the source family certificate itself. -/
theorem IndexedMember.singletonPropFieldsLarge {roles ann Γ b m c}
    (family : IndexedMember roles ann Γ b m) (one : m.ctors = [c])
    (propDomains : ∀ {params prefixVars : List Expr} {motive minor : Expr}
      {blockLevel : Level} {flag : Bool}
      (_cert : IndexedConstructor ann (withTypes Γ b roles b.formers)
        (withTypes Γ b roles b.entries) b m c params prefixVars motive minor blockLevel flag),
      PropDomainEvidence _cert) : b.large = true := by
  obtain ⟨result, blockLevel, params, indices, paramDomains, indexDomains, minors,
    motiveDepth, majorDepth, shifted, terminal, motiveType, erasure, former, choice,
    minorCount, erasureCount, rows, recursor⟩ := family.shape
  have ctorCount : m.ctors.length = 1 := by rw [one]; rfl
  have erasureCountOne : erasure.length = 1 := erasureCount.trans ctorCount
  obtain ⟨minor, hm⟩ := getElem?_exists minors 0 (by rw [minorCount, ctorCount]; omega)
  obtain ⟨flag, hf⟩ := getElem?_exists erasure 0 (by rw [erasureCountOne]; omega)
  have ctorAt : m.ctors[0]? = some c := by simp [one]
  let motive := Expr.fvar motiveDepth motiveType
  let prefixVars := params ++ motive :: minors
  have cert := rows 0 c minor flag ctorAt hm hf
  obtain ⟨shiftedCtor, fields, paramDomainsCtor, fieldDomains, resultIndices, depth, minorType, sorts,
    opening, sortCheck, minorShape, equation, domainsProp⟩ := propDomains cert
  have domainCount : fieldDomains.length = fields.length := by
    have count := opening.telescope.domainCount
    simp only [List.length_append, opening.paramCount] at count
    omega
  have flagTrue : flag = true := sortCheck.twoPropDomainsErasable domainCount domainsProp
  have flagAt : erasure[0]? = some true := by rw [← flagTrue]; exact hf
  exact choice.singletonLargeOfErased ctorCount erasureCountOne flagAt

/-- The preceding result applies to the actual frame extracted from the
member certificate, whose erasure vector has the checked constructor count. -/
theorem IndexedMember.frameLarge {roles ann Γ b m c}
    (family : IndexedMember roles ann Γ b m) (one : m.ctors = [c])
    (propDomains : ∀ {params prefixVars : List Expr} {motive minor : Expr}
      {blockLevel : Level} {flag : Bool}
      (_cert : IndexedConstructor ann (withTypes Γ b roles b.formers)
        (withTypes Γ b roles b.entries) b m c params prefixVars motive minor blockLevel flag),
      PropDomainEvidence _cert) : ∃ frame : IndexedFrame roles ann Γ b m, b.large = true := by
  obtain ⟨frame⟩ := family.frame
  exact ⟨frame, family.singletonPropFieldsLarge one propDomains⟩

private def andTypeAt (f : Nat) : Expr :=
  .pi (.sort .zero) (.pi (.sort .zero)
    (.pi (.bvar 1) (.pi (.bvar 1)
      (apps (.const f []) [.bvar 3, .bvar 2]))))

private def andFormerType : Expr := .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))

private theorem andFormerPlain : PlainLevels andFormerType := by
  simp [andFormerType, PlainLevels]

private theorem andCtorPlain (f : Nat) : PlainLevels (andTypeAt f) := by
  simp [andTypeAt, PlainLevels, apps]

private def andFormerCode : ConLeche.Expr :=
  .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))

private def andCtorCode (key : ConLeche.Name) : ConLeche.Expr :=
  .forallE (.sort .zero) (.forallE (.sort .zero)
    (.forallE (.bvar 1) (.forallE (.bvar 1)
      (.app (.app (.const key []) (.bvar 3)) (.bvar 2)))))

private theorem readSortCode {ns : Names} {e : Expr}
    (h : term ns id e = .sort .zero) : e = .sort .zero := by
  cases e <;> simp [term] at h
  case sort l => cases l <;> simp [level] at h ⊢ <;> rfl

private theorem readPiCode {ns : Names} {e : Expr} {a b : ConLeche.Expr}
    (h : term ns id e = .forallE a b) :
    ∃ x y, e = .pi x y ∧ term ns id x = a ∧ term ns id y = b := by
  cases e <;> simp [term] at h
  case pi x y => exact ⟨x,y,rfl,h.1,h.2⟩

private theorem readBvarCode {ns : Names} {e : Expr} {i : Nat}
    (h : term ns id e = .bvar i) : e = .bvar i := by
  cases e <;> simp [term] at h ⊢
  all_goals exact h

private theorem readAppCode {ns : Names} {e : Expr} {a b : ConLeche.Expr}
    (h : term ns id e = .app a b) :
    ∃ x y, e = .app x y ∧ term ns id x = a ∧ term ns id y = b := by
  cases e <;> simp [term] at h
  case app x y => exact ⟨x,y,rfl,h.1,h.2⟩

private theorem readConstCode {ns : Names} {e : Expr} {k : ConLeche.Name}
    (h : term ns id e = .const k []) :
    ∃ i, e = .const i [] ∧ ns.constant i = k := by
  cases e <;> simp [term] at h
  case const i us => exact ⟨i,by rw [h.2],h.1⟩

theorem translatedAndTypes {b : Block} {m : Member} {c : Constructor} {n : Names}
    (universes : b.numUniverses = 0)
    (formerCode : term (declarationNames n (familyFormals b.numUniverses)) id m.former.type = andFormerCode)
    (ctorCode : term (declarationNames n (familyFormals b.numUniverses)) id c.type =
      andCtorCode (n.constant m.former.index))
    (injective : Function.Injective n.constant) :
    m.former.type = andFormerType ∧ c.type = andTypeAt m.former.index := by
  have f := formerCode
  have cty := ctorCode
  rw [universes] at f cty
  constructor
  · obtain ⟨a₁,b₁,he₁,ha₁,hb₁⟩ := readPiCode f
    obtain ⟨a₂,b₂,he₂,ha₂,hb₂⟩ := readPiCode hb₁
    rw [he₁,he₂,readSortCode ha₁,readSortCode ha₂,readSortCode hb₂]
    rfl
  · obtain ⟨a₁,b₁,he₁,ha₁,hb₁⟩ := readPiCode cty
    obtain ⟨a₂,b₂,he₂,ha₂,hb₂⟩ := readPiCode hb₁
    obtain ⟨a₃,b₃,he₃,ha₃,hb₃⟩ := readPiCode hb₂
    obtain ⟨a₄,b₄,he₄,ha₄,hb₄⟩ := readPiCode hb₃
    obtain ⟨x₁,y₁,he₅,hx₁,hy₁⟩ := readAppCode hb₄
    obtain ⟨x₂,y₂,he₆,hx₂,hy₂⟩ := readAppCode hx₁
    obtain ⟨idx,he₇,nameEq⟩ := readConstCode hx₂
    have idxEq : idx = m.former.index := by
      apply injective
      simpa [declarationNames] using nameEq
    rw [he₁,he₂,he₃,he₄,readSortCode ha₁,readSortCode ha₂,
      readBvarCode ha₃,readBvarCode ha₄,he₅,he₆,he₇,idxEq,
      readBvarCode hy₁,readBvarCode hy₂]
    rfl

open Core.Families.Example (plug) in
private theorem opensAndFormer {ann : Nat → Option Nat} {Γ : Context}
    {xs ds : List Expr} {z : Expr}
    (opening : Opens ann Γ false 0 andFormerType xs ds z) (two : xs.length = 2) :
    ∃ d₁ d₂, xs = [.fvar d₁ (.sort .zero), .fvar d₂ (.sort .zero)] ∧
      ds = [.sort .zero, .sort .zero] ∧ z = .sort .zero := by
  cases opening with
  | nil _ =>
    have impossible : False := by simpa using two
    exact impossible.elim
  | pi h₁ strip₁ _ _ _ _ _ inst₁ tail₁ =>
    rcases h₁ with h₁ | ⟨_, red₁⟩
    · obtain ⟨rfl, rfl⟩ := Expr.pi.inj h₁
      rw [stripsSort (strip₁ rfl)] at inst₁ ⊢
      rw [instPlug inst₁] at tail₁
      cases tail₁ with
      | pi h₂ strip₂ _ _ _ _ _ inst₂ tail₂ =>
        rcases h₂ with h₂ | ⟨_, red₂⟩
        · obtain ⟨rfl, rfl⟩ := Expr.pi.inj h₂
          rw [stripsSort (strip₂ rfl)] at inst₂ ⊢
          rw [instPlug inst₂] at tail₂
          cases tail₂ with
          | nil => exact ⟨_,_,rfl,rfl,rfl⟩
          | pi h₃ =>
            rcases h₃ with h₃ | ⟨raw₃, red₃⟩
            · cases h₃
            · exact (Core.Examples.Inversion.noSort (by simpa [plug] using red₃)).elim
        · exact (ReservedListShape.noPiRed red₂).elim
      | nil => simp at two
    · exact (ReservedListShape.noPiRed red₁).elim

open Core.Families.Example (plug) in
private theorem opensAndFields {ann : Nat → Option Nat} {Γ : Context} {f : Nat}
    {xs ds : List Expr} {z : Expr}
    (opening : Opens ann Γ true 2 (andTypeAt f) xs ds z)
    (ends : z.isPi = false) :
    ∃ d₁ X₁ d₂ X₂ d₃ X₃ d₄,
      xs = [.fvar d₁ X₁, .fvar d₂ X₂, .fvar d₃ X₃, .fvar d₄ (.fvar d₂ X₂)] ∧
      ds = [.sort .zero, .sort .zero, .fvar d₁ X₁, .fvar d₂ X₂] := by
  cases opening with
  | pi h₁ strip₁ _ _ _ _ _ inst₁ tail₁ =>
    rcases h₁ with h₁ | ⟨raw₁, red₁⟩
    · obtain ⟨rfl, rfl⟩ := Expr.pi.inj h₁
      rw [instPlug inst₁] at tail₁
      simp only [plug, andTypeAt, apps] at tail₁
      cases tail₁ with
      | pi h₂ strip₂ _ _ _ _ _ inst₂ tail₂ =>
        rcases h₂ with h₂ | ⟨raw₂, red₂⟩
        · obtain ⟨rfl, rfl⟩ := Expr.pi.inj h₂
          rw [instPlug inst₂] at tail₂
          simp only [plug, andTypeAt, apps] at tail₂
          cases tail₂ with
          | pi h₃ strip₃ _ _ _ _ _ inst₃ tail₃ =>
            rcases h₃ with h₃ | ⟨raw₃, red₃⟩
            · obtain ⟨rfl, rfl⟩ := Expr.pi.inj h₃
              rw [stripsFvar (strip₃ rfl)] at inst₃ ⊢
              rw [instPlug inst₃] at tail₃
              simp only [plug, andTypeAt, apps] at tail₃
              cases tail₃ with
              | pi h₄ strip₄ _ _ _ _ _ inst₄ tail₄ =>
                rcases h₄ with h₄ | ⟨raw₄, red₄⟩
                · obtain ⟨rfl, rfl⟩ := Expr.pi.inj h₄
                  rw [stripsFvar (strip₄ rfl)] at inst₄ ⊢
                  rw [instPlug inst₄] at tail₄
                  cases tail₄ with
                  | nil => simp [plug, andTypeAt, apps]
                  | pi h₅ =>
                    rcases h₅ with h₅ | ⟨raw₅, bad₅⟩
                    · cases h₅
                    · cases raw₅
                · cases raw₄
              | nil => simp [Expr.isPi] at ends
            · cases raw₃
          | nil => simp [Expr.isPi] at ends
        · cases raw₂
    · cases raw₁

theorem IndexedMember.andSingletonLarge {roles ann Γ b m c n}
    (family : IndexedMember roles ann Γ b m) (one : m.ctors = [c])
    (universesZero : b.numUniverses = 0) (paramsTwo : b.numParams = 2)
    (indicesZero : m.numIndices = 0)
    (formerCode : term (declarationNames n (familyFormals b.numUniverses)) id m.former.type = andFormerCode)
    (ctorCode : term (declarationNames n (familyFormals b.numUniverses)) id c.type =
      andCtorCode (n.constant m.former.index))
    (injective : Function.Injective n.constant) : b.large = true := by
  obtain ⟨formerRaw, ctorRaw⟩ := translatedAndTypes universesZero formerCode ctorCode injective
  obtain ⟨result, blockLevel, params, indices, paramDomains, indexDomains, minors,
    motiveDepth, majorDepth, shifted, terminal, motiveType, erasure, former, choice,
    minorCount, erasureCount, rows, recursor⟩ := family.shape
  have paramsLength : params.length = 2 := former.paramCount.trans paramsTwo
  have indicesNil : indices = [] := List.length_eq_zero_iff.mp (former.indexCount.trans indicesZero)
  have formerShift : LInst andFormerType [] shifted := by
    simpa [formerRaw, universesZero, universes] using former.shift
  have formerShiftEq : shifted = andFormerType := linstId formerShift andFormerPlain
  have formerTele := former.telescope
  rw [formerShiftEq] at formerTele
  have formerTeleLength : (params ++ indices).length = 2 := by simp [paramsLength, indicesNil]
  obtain ⟨dA, dB, paramsOpen, formerDomains, formerEnd⟩ :=
    opensAndFormer formerTele (by simpa [indicesNil] using formerTeleLength)
  have paramsFromFormer : params = [.fvar dA (.sort .zero), .fvar dB (.sort .zero)] := by
    simpa [indicesNil] using paramsOpen
  have ctorCount : m.ctors.length = 1 := by rw [one]; rfl
  have erasureCountOne : erasure.length = 1 := erasureCount.trans ctorCount
  obtain ⟨minor, minorAt⟩ := getElem?_exists minors 0 (by rw [minorCount, ctorCount]; omega)
  obtain ⟨flag, flagAt⟩ := getElem?_exists erasure 0 (by rw [erasureCountOne]; omega)
  have ctorAt : m.ctors[0]? = some c := by simp [one]
  let motive := Expr.fvar motiveDepth motiveType
  let prefixVars := params ++ motive :: minors
  have cert := rows 0 c minor flag ctorAt minorAt flagAt
  obtain ⟨shiftedCtor, fields, paramDomainsCtor, domains, resultIndices, minorDepth, minorType,
    sorts, opening, sortCertificate, minorCertificate, equation⟩ := cert.shape
  have ctorShift : LInst (andTypeAt m.former.index) [] shiftedCtor := by
    simpa [ctorRaw, universesZero, universes] using opening.shift
  have ctorShiftEq : shiftedCtor = andTypeAt m.former.index :=
    linstId ctorShift (andCtorPlain m.former.index)
  have resultIndicesNil : resultIndices = [] := List.length_eq_zero_iff.mp (opening.indexCount.trans indicesZero)
  obtain ⟨pA, paramsTail, rfl⟩ : ∃ a ps, params = a :: ps := by
    cases params with
    | nil => simp at paramsLength
    | cons a ps => exact ⟨a, ps, rfl⟩
  have paramsTailLength : paramsTail.length = 1 := by simp at paramsLength; omega
  obtain ⟨pB, rfl⟩ := List.length_eq_one_iff.mp paramsTailLength
  have ctorTele := opening.telescope
  rw [ctorShiftEq] at ctorTele
  have terminalNoPi :
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat))
        ([pA, pB] ++ resultIndices)).isPi = false := by
    simp [universesZero, resultIndicesNil, apps, Expr.isPi]
  obtain ⟨d₁, X₁, d₂, X₂, d₃, X₃, d₄, paramsFieldsOpen, domainsOpen⟩ :=
    opensAndFields ctorTele terminalNoPi
  have paramsFromCtor : [pA, pB] = [.fvar d₁ X₁, .fvar d₂ X₂] := by
    have parts : pA = .fvar d₁ X₁ ∧ pB = .fvar d₂ X₂ ∧
        fields = [.fvar d₃ X₃, .fvar d₄ (.fvar d₂ X₂)] := by
      simpa using paramsFieldsOpen
    rw [parts.1, parts.2.1]
  have paramAgreement := paramsFromFormer.symm.trans paramsFromCtor
  have firstAgreement := List.cons.inj paramAgreement
  have firstType := Expr.fvar.inj firstAgreement.1
  have secondAgreement := List.cons.inj firstAgreement.2
  have secondType := Expr.fvar.inj secondAgreement.1
  have paramsDomainsLength : paramDomainsCtor.length = 2 := by
    rw [opening.paramCount, paramsLength]
  have domainsOpenTail := congrArg (List.drop 2) domainsOpen
  have domainsEq : domains = [.fvar d₁ X₁, .fvar d₂ X₂] := by
    simpa [List.drop_append, paramsDomainsLength] using domainsOpenTail
  have x₁Prop : X₁ = .sort .zero := firstType.2.symm
  have x₂Prop : X₂ = .sort .zero := secondType.2.symm
  have domainsProp : ∀ (i : Nat) (d : Expr), domains[i]? = some d →
      ∃ depth, d = Expr.fvar depth (.sort .zero) := by
    intro i d hAt
    cases i with
    | zero =>
      simp [domainsEq] at hAt
      subst d
      exact ⟨d₁, by rw [x₁Prop]⟩
    | succ i =>
      cases i with
      | zero =>
        simp [domainsEq] at hAt
        subst d
        exact ⟨d₂, by rw [x₂Prop]⟩
      | succ i => simp [domainsEq] at hAt
  have domainCount : domains.length = fields.length := by
    have count := opening.telescope.domainCount
    simp only [List.length_append, opening.paramCount] at count
    omega
  have flagTrue : flag = true :=
    sortCertificate.twoPropDomainsErasable domainCount domainsProp
  have erasureAt : erasure[0]? = some true := by rw [← flagTrue]; exact flagAt
  exact choice.singletonLargeOfErased ctorCount erasureCountOne erasureAt

end VLean.Core.Families
