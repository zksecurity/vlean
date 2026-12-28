import Proof.K.Judgment.Stuck.Premises
import Proof.K.Judgment.Constants
import Proof.K.Shape

/-! Unit reads of the iota rows.

Each statement is about a unit request that is actually present in the
evaluated events, and gives the Core relation of its decoded message.
None of them mentions a Red conclusion.

| read | bus | relation | status |
| --- | --- | --- | --- |
| `ReadsRules.constructorSlot` | 7, 85 | a slot record of kind 5 is a constructor | open |
| `ReadsRules.universeCount` | 7, 81 | the universe arity field of a recursor | open |
| `ReadsRules.successor` | 147, 85 | a record of class 15 is the successor | open |
| `ReadsRules.publicExpr` | 128 | the expression mentions no private slot | open |
| `ReadsRules.ctorOf` | 86 | constructor, family and ordinal | open |
| `ReadsRules.recItem` | 28, 29, 2, 82 | the authenticated recursor rule | open |
| `ReadsLInst` | 12 | `LInst` of a declared type | `Projection.LInst` |
| `ReadsApps` | 61 | left-nested application to an array | `Quotient.Apps` |
| `ReadsPiTail` | 105 | `PiTail` | `Projection.Tail` |
| `ReadsNatSafe` | 149 | `NatSafe` | `Iota.NatSafe` |
| `ReadsFiring.formerPositive` | 157 | the positive former of `IotaData` | `Iota.Former` |
| `ReadsCertificate` | 160, 7 | the certificate part of `IotaCertificate` | `Iota.Certificate` |
| `ReadsFiring.certificate` | 160, 7 | the same with the range of its rank | `Iota.Certificate` |

A certificate reads ParameterPairs, bus 156, and PeelArgs, bus 161. Their
statements and providers are in `Iota.Pairs` and `Iota.Peel`.

A slot record alone says nothing about the context: the slot can belong
to a declaration that has yet to be admitted. The slot reads are stated
at a slot whose recursor or constructor data is read as well. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions

/-- Unranked reads of the declaration tables. The rows of `Iota` take the
ranked form, `RankedRules` of `Iota.Ranked`. -/
structure ReadsRules (Γ : Context) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop where
  constructorSlot : ∀ {i np nf rank : F} {tail : List F}, ((7, i :: 5 :: tail), (1 : F)) ∈ events →
    ((85, [i, np, nf, rank]), (1 : F)) ∈ events → Γ.1.kind (d.slot i) = .ctorSlot
  universeCount : ∀ {i kind u : F} {tail fields : List F},
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ events → ((81, i :: fields), (1 : F)) ∈ events →
    Γ.2.universeCount (d.slot i) = u.val
  successor : ∀ {i elim : F} {fields : List F}, ((147, [i, 15, elim]), (1 : F)) ∈ events →
    ((85, i :: fields), (1 : F)) ∈ events → Γ.1.natOpClass (d.slot i) = 15
  publicExpr : ∀ {e : F}, ((128, [e, 0]), (1 : F)) ∈ events →
    Γ.2.exprPrivate (readExpr d traces e) = false
  ctorOf : ∀ {i family ordinal : F}, ((86, [i, family, ordinal]), (1 : F)) ∈ events →
    Γ.2.ctorOf (d.slot i) (d.slot family) ordinal.val
  /-- The item of a recursor at a position is the hash of tag 71 with the
  field count, extended by the constructor's address and by the hash of
  the rule. Each compression request carries its output minus its left
  input. -/
  recItem : ∀ {recursor item count ctor rhs : F} {address hash first second digest : J0.Digest},
    address.length = 8 → hash.length = 8 → first.length = 8 → second.length = 8 →
    digest.length = 8 →
    ((28, ctor :: address), (1 : F)) ∈ events →
    ((29, rhs :: hash), (1 : F)) ∈ events →
    ((2, List.replicate 8 0 ++ (71 :: count :: List.replicate 6 0) ++ first), (1 : F)) ∈ events →
    ((2, first ++ address ++ List.zipWith (· - ·) second first), (1 : F)) ∈ events →
    ((2, second ++ hash ++ List.zipWith (· - ·) digest second), (1 : F)) ∈ events →
    ((82, recursor :: item :: digest), (1 : F)) ∈ events →
    Γ.2.recItem (d.slot recursor) item.val count.val (d.slot ctor) (readExpr d traces rhs)

/-- Apps applies its head to the entries of its array, from the left. -/
def ReadsApps (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {head args out : F}, ((61, [head, args, out]), (1 : F)) ∈ events →
    readExpr d traces out =
      (Arrays.readArray d traces args).foldl VLean.Expr.app (readExpr d traces head)

def ReadsPiTail (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {ty depth tail : F}, ((105, [ty, depth, tail]), (1 : F)) ∈ events →
    PiTail (readExpr d traces ty) depth.val (readExpr d traces tail)

/-- Bus 12: the substitution of level arguments into a declared type. The
bus carries no rank. -/
def ReadsLInst (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {ty us result : F}, ((12, [ty, us, result]), (1 : F)) ∈ events →
    LInst (readExpr d traces ty) (d.readLevels us) (readExpr d traces result)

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

/-- The meaning of an iota certificate. Its providers conclude from
judgments at smaller ranks, so it is stated below its own rank. The
certificate is read together with a slot record of its recursor, whose
type field it instantiates. -/
def ReadsCertificate (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) (limit : Nat) : Prop :=
  ∀ {recursor us before ctor family ctorLevels ctorPrefix ctorArgs indices q rank
      kind u ty : F} {tail : List F},
    ((160, [recursor, us, before, ctor, family, ctorLevels, ctorPrefix, ctorArgs, indices, q,
      rank]), (1 : F)) ∈ events →
    ((7, recursor :: kind :: u :: ty :: tail), (1 : F)) ∈ events →
    rank.val ≤ limit → Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    Certified Γ (readExpr d traces ty) (d.readLevels us) (Arrays.readArray d traces before)
      (d.slot ctor) (d.slot family) (d.readLevels ctorLevels)
      (Arrays.readArray d traces ctorPrefix) (Arrays.readArray d traces ctorArgs)
      (Arrays.readArray d traces indices) q.val

/-- The two ranked premises of the firing case, each with the range of
its rank. -/
structure ReadsFiring (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) (limit : Nat) : Prop where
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

/-- `NatSafe` at the rank of its unit request. Its two providers conclude
from a reduction or from a stuck term at a smaller rank. -/
def ReadsNatSafe (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {e safe rank : F}, ((149, [e, safe, rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧
    (Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
      Normal.StuckBelow (d.reading traces) Γ events rank.val →
      Recursive.NatSafe (Recursive.Full Γ.1 Γ.2) (readExpr d traces e) (readExpr d traces safe))

end VLean.K.Judgment.Iota
