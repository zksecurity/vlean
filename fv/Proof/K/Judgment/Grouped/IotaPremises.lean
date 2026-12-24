import Proof.K.Judgment.Stuck.Premises
import Proof.K.Judgment.Constants

/-! Unit reads of the `red-iota-eta` member of AIR 234 whose providers are
not interpreted in this directory.

Each statement is about a unit request that is present in the evaluated
events and gives the Core relation of its decoded message. None of them
mentions a Red or DefEq conclusion of AIR 234.

| read | bus | relation |
| --- | --- | --- |
| `ReadsRules.constructorSlot` | 7, 85 | a slot record of kind 5 is a constructor |
| `ReadsRules.universeCount` | 7, 81 | the universe arity field of a recursor |
| `ReadsRules.publicExpr` | 128 | the expression mentions no private slot |
| `ReadsRules.ctorOf` | 86 | constructor, family and ordinal |
| `ReadsRules.recItem` | 28, 29, 2, 82 | the authenticated recursor rule |
| `ReadsFiring.formerPositive` | 157 | the positive former of `IotaData` |
| `ReadsFiring.certificate` | 160, 7 | the certificate part of `IotaCertificate` |

The five fields of `ReadsRules` are declaration tables. The two fields of
`ReadsFiring` are ranked: their providers, AIR 183 and AIRs 190 and 191,
conclude from judgments at smaller ranks, so each is stated below the rank
of its request. A slot record alone says nothing about the context, so the
slot reads are stated at a slot whose recursor or constructor data is read
as well. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions

/-- Unranked reads of the declaration tables. -/
structure ReadsRules (Γ : Context) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop where
  constructorSlot : ∀ {i : F} {tail fields : List F}, ((7, i :: 5 :: tail), (1 : F)) ∈ events →
    ((85, i :: fields), (1 : F)) ∈ events → Γ.1.kind (d.slot i) = .ctorSlot
  universeCount : ∀ {i kind u : F} {tail fields : List F},
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ events → ((81, i :: fields), (1 : F)) ∈ events →
    Γ.2.universeCount (d.slot i) = u.val
  publicExpr : ∀ {e : F}, ((128, [e, 0]), (1 : F)) ∈ events →
    Γ.2.exprPrivate (readExpr d traces e) = false
  ctorOf : ∀ {i family ordinal : F}, ((86, [i, family, ordinal]), (1 : F)) ∈ events →
    Γ.2.ctorOf (d.slot i) (d.slot family) ordinal.val
  /-- The item of a recursor at a position is the hash of tag 71 with the
  field count, extended by the constructor's address and by the hash of
  the rule. Each compression request carries its output minus its left
  input. -/
  recItem : ∀ {recursor item count ctor rhs : F} {address hash first second digest : List F},
    address.length = 8 → hash.length = 8 → first.length = 8 → second.length = 8 →
    digest.length = 8 →
    ((28, ctor :: address), (1 : F)) ∈ events →
    ((29, rhs :: hash), (1 : F)) ∈ events →
    ((2, List.replicate 8 0 ++ (71 :: count :: List.replicate 6 0) ++ first), (1 : F)) ∈ events →
    ((2, first ++ address ++ List.zipWith (· - ·) second first), (1 : F)) ∈ events →
    ((2, second ++ hash ++ List.zipWith (· - ·) digest second), (1 : F)) ∈ events →
    ((82, recursor :: item :: digest), (1 : F)) ∈ events →
    Γ.2.recItem (d.slot recursor) item.val count.val (d.slot ctor) (readExpr d traces rhs)

/-- What an iota certificate establishes about its key: the conjuncts of
`Recursive.IotaCertificate` after the four lookups that the iota row
makes itself. `rt` is the recursor type, `before` the arguments in front
of the major premise, and `q` the rank shared with the constructor data. -/
def Certified (Γ : Context) (rt : VLean.Expr) (levels : List Level) (before : List VLean.Expr)
    (ctorSlot family : Nat) (ctorLevels : List Level)
    (ctorPrefix ctorArgs indices : List VLean.Expr) (q : Nat) : Prop :=
  ∃ (recInstance dom body ct ctorInstance residual : VLean.Expr) (vs : List Level)
    (params domIndices residualParams residualIndices : List VLean.Expr) (h : VLean.Expr),
    LInst rt levels recInstance ∧
    Recursive.PeelArgs (fun _ _ => True) recInstance before (.pi dom body) ∧
    Spine dom (.const family vs) (params ++ domIndices) ∧ params.length = ctorPrefix.length ∧
    (ctorLevels = vs ∨ LevelEqArray ctorLevels vs) ∧
    Recursive.ParameterPairs (fun x y => ∃ mode, DefEq Γ.1 Γ.2 x y mode) ctorPrefix params ∧
    Γ.1.constType ctorSlot vs.length ct q ∧ LInst ct vs ctorInstance ∧
    Recursive.PeelArgs (fun x a => ∃ t, Check Γ.1 Γ.2 x t ∧
      (t ≠ a → ∃ mode, DefEq Γ.1 Γ.2 t a mode)) ctorInstance ctorArgs residual ∧
    (indices ≠ [] → Spine residual h (residualParams ++ residualIndices) ∧
      residualParams.length = ctorPrefix.length ∧
      Recursive.ParameterPairs (fun x y => ∃ mode, DefEq Γ.1 Γ.2 x y mode)
        residualIndices indices)

/-- The two ranked premises of the firing case, each with the range of
its rank. A certificate is read together with a slot record of its
recursor, whose type field it instantiates. -/
structure ReadsFiring (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context)
    (limit : Nat) : Prop where
  formerPositive : ∀ {family rank : F}, ((157, [family, rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧
    (rank.val ≤ limit → Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
      ∃ (arity provider count : Nat) (ft : VLean.Expr) (u : Level),
        Γ.1.constType (d.slot family) arity ft provider ∧ PiTail ft count (.sort u) ∧ Pos u)
  certificate : ∀ {recursor us before ctor family ctorLevels ctorPrefix ctorArgs indices q rank
      kind u ty : F} {tail : List F},
    ((160, [recursor, us, before, ctor, family, ctorLevels, ctorPrefix, ctorArgs, indices, q,
      rank]), (1 : F)) ∈ events →
    ((7, recursor :: kind :: u :: ty :: tail), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧
    (rank.val ≤ limit → Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
      Certified Γ (readExpr d traces ty) (d.readLevels us) (Arrays.readArray d traces before)
        (d.slot ctor) (d.slot family) (d.readLevels ctorLevels)
        (Arrays.readArray d traces ctorPrefix) (Arrays.readArray d traces ctorArgs)
        (Arrays.readArray d traces indices) q.val)

theorem ReadsFiring.mono {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event} {d : Decoders} {Γ : Context}
    {limit smaller : Nat} (h : ReadsFiring key params pvs traces events d Γ limit)
    (le : smaller ≤ limit) : ReadsFiring key params pvs traces events d Γ smaller where
  formerPositive sent :=
    ⟨(h.formerPositive sent).1, fun within => (h.formerPositive sent).2 (within.trans le)⟩
  certificate sent slot :=
    ⟨(h.certificate sent slot).1, fun within => (h.certificate sent slot).2 (within.trans le)⟩

end VLean.K.Judgment.Grouped
