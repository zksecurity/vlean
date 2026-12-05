/-
soundness interprets every scoped derivation of the core in a
con-leche set model. Check gives membership in the type. For a well-denoted
subject Infer gives IORelN, including proof points and hereditary function
behavior. Reduction and conversion preserve denotation under their
well-denotedness and nonproof hypotheses. The scoped claims use a frame and typed free-variable assignments.

The hypotheses are EnvModel, nine agreements identifying source lookups with
the model's declarations and rules, and an order-preserving free-variable map
below the target depth. The agreements cover constants and reserved names,
quotients (lift and ind), projections (tables and field bodies), structure eta,
and recursors (rules, major domain and K). SetTheory V is supplied by the caller.

Rust mirror by inspection of PR #62 (checked-rule-premises) at e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845.
Spec/Rules cites the corresponding functions in crates/vlean-circuit/src,
the reserved values in crates/vlean-hash/src and the certificate syntax in
crates/vlean-cert/src/lib.rs. Lean works on decoded terms and catalog rule names
without bus numbering, batch imports, digest comparisons or all circuit range
bounds. verify.py checks the Lean statements with comparator. The core mirror
has no differential CI check. Con-leche is pinned at
f619b39396be03e2a51ee96aa9ff20f9df6f3b78 (Kernel.Expr, Kernel.Basis.Names,
Model.Rules.Motive and Model.Rules.Inputs and their imports).

Term premises implemented in PR #62 (Lean permits either mode at some optional comparisons)
Rule                           Check
red-nat-succ-lit               Read the typed zero constructor for packing.
check/infer-nat                Read typed zero and succ.
check/infer-string             Also read typed ofList, listNil, listCons and charOfNat.
defeq-lam                      Check unequal opened bodies and compare their types.
defeq-eta                      Check the opened body, instantiate the function codomain and compare the types.
red-proj, red-proj-string      Match constructor ordinal zero and arities for an unindexed one-constructor family.
check/infer-proj               Read the unindexed former's type. Expose a non-Prop sort or certify the selected
                               and earlier dependent proof fields using a plain universe instantiation.
defeq-struct                   Expose the major's family spine and compare its arity, universes and parameters.
defeq-unit                     Check the lambda in the lambda/Pi corner.
red-iota{,-succ,-string,-eta}  Read constructor arities and recursor Pi prefix. Require a positive former or open
                               the recursor and constructor telescopes, check arguments and compare universes,
                               parameters and result indices at the major domain.
eta-major                      Check the fabricated constructor's universe arity.
red-iota-k                     Read constructor arities and recursor Pi prefix. Infer the major type's sort
                               (with optional reduction) and require level zero.
red-quot-lift                  Require a positive carrier universe or check the representative at the carrier.

The core abstraction omits axiom sets. Rust checks emptiness at implicit pin
reads. The locality challenge treats that eligibility separately.

Circuit restrictions. Projections exclude indexed one-constructor families.
Data projections and their eta uses can fail when the former's terminal sort
is only exposed by reduction, as with a structure declared in an alias of Type.

Catalog reachability (docs/rule-fields.json at e26f0ca3, not the pre-#62 catalog)
Core soundness, semantic conclusion                 81
Core soundness, premise only                       156
Independent level comparison                         8
Point admission soundness                            4
Term admission witnesses (quotient and family)      44
Structural rules outside the challenges            24
No Lean rule                                       70
Total                                             387
Family counts include the term cases combined in FamilyStep. See
Proof/CoreSoundness/Solution.lean for the rule groups.
-/
import Spec.CoreSoundness.RecursiveRecursor
import Spec.CoreSoundness.Quotient
import Spec.CoreSoundness.Structure
import Spec.CoreSoundness.ProjectionTyping
import Spec.CoreSoundness.QuotientLiftExample
import Spec.CoreExamples.NaturalExamples
import Spec.CoreExamples.StringExamples
import Spec.CoreExamples.QuotientExamples
import Spec.CoreSoundness.Recursor
import Spec.CoreSoundness.RecursorK
import ConLeche.Model.Rules.Inputs

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core

-- Interpret all four judgments under any compatible reindexing.
theorem soundness (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (φ : ConLeche.Name → Nat) (facts : Recursive.Agreements source ds names env) (r : Reindexing) :
    Recursive.FullClaims V source ds names env m φ r := by sorry

-- No closed term proves every proposition, even with all recursive rows available.
theorem noUniversalRecursiveProof (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (facts : Recursive.Agreements source ds names env) (e : Expr) (noFree : e.fvb = 0) :
    ¬ Recursive.Full source ds (.check e (.pi (.sort .zero) (.bvar 0))) := by
  sorry

-- Comparison implies the corresponding inequality of evaluated levels.
theorem levelComparison (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : Leq u v) : (level names u).eval φ ≤ (level names v).eval φ := by
  sorry

theorem quotientIndWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements Examples.quotEnv RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      QuotientRows.Induction Examples.quotEnv (Core.Recursive.Red (Recursive.Base Examples.quotEnv)) (Core.Recursive.DefEq (Recursive.Base Examples.quotEnv))
        Examples.quotIndCall (.app Examples.identity Examples.typeSort) ∧
      (∀ ds : RecursorRows.Declarations, Recursive.Full Examples.quotEnv ds
        (.red Examples.quotIndCall (.app Examples.identity Examples.typeSort))) := by sorry

-- An application consumes a conversion through a universe-zero Quot.lift and beta.
theorem quotientConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (ds : RecursorRows.Declarations),
      let s := Examples.Lift.source
      let n := Examples.Lift.names
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      let call := Examples.Lift.typedCall
      let p := Examples.Lift.carrier
      let app := Expr.app (.fvar 4 (.pi p (.sort .zero))) (.fvar 3 call)
      Recursive.Full s ds (.red call (.app Examples.Lift.fn Examples.Lift.proofArg)) ∧
      Recursive.Full s ds (.defeq call p true) ∧ StoreScoped (fun i => i < 5) app ∧
      Recursive.Full s ds (.check app (.sort .zero)) := by sorry

-- One model supports the representative check at zero and the positivity branch at successor zero.
theorem quotientLiftWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (_m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements Examples.Lift.source RecursorRows.emptyDeclarations Examples.Lift.names env ∧
      Recursive.LiftStep Examples.Lift.source (Recursive.Base Examples.Lift.source) Examples.Lift.checkedCall
        (.app Examples.Lift.fn Examples.Lift.proofArg) ∧
      Recursive.LiftStep Examples.Lift.source (Recursive.Base Examples.Lift.source) Examples.Lift.positiveCall Examples.Lift.reduct := by sorry

-- Replacing the constructor major by an open Nat variable activates a stuck guard.
theorem recursorGuardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env), Nonempty (ConLeche.Model.EnvModel V env) ∧
      Recursive.Agreements source ds names env ∧
      names.constant 0 = ConLeche.natName ∧ names.constant 3 = ConLeche.natName.str "rec" ∧
      let nat := Expr.const 0 []
      let call := [Expr.lam nat nat, .const 1 [], Expr.lam nat (.lam nat (.bvar 0)), .fvar 0 nat].foldl
        Expr.app (.const 3 [.succ .zero])
      Recursive.UsesGuard source ds .many call true ∧ Recursive.Full source ds (.stuck call true) := by sorry

-- An installed structure recursor fires on the eta expansion of an open variable.
theorem recursorEtaWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      let u := Expr.const 0 []
      let call := [Expr.lam u u,.const 1 [],.fvar 0 u].foldl Expr.app (.const 2 [.succ .zero])
      StoreScoped (fun i => i < 1) call ∧ Recursive.UsesIota source ds .eta call out ∧ call ≠ out ∧
      Recursive.Full source ds (.red call out) ∧ Recursive.UsesStructure source ds .unit (.fvar 0 u) (.fvar 1 u) true ∧
      Recursive.Full source ds (.defeq (.fvar 0 u) (.fvar 1 u) true) := by sorry

-- Fire the installed Eq.rec at an open proof, with Eq.refl as the fabricated major.
theorem recursorKWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (args : List Expr) (ty out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧
      Recursive.Agreements source ds names env ∧
      names.constant 2 = ConLeche.eqName.str "rec" ∧
      names.constant 1 = ConLeche.eqReflName ∧ args.length = 5 ∧
      let call := (args ++ [Expr.fvar 0 ty]).foldl Expr.app (.const 2 [.succ .zero,.succ .zero])
      StoreScoped (fun i => i < 1) call ∧ Recursive.UsesIota source ds .k call out ∧ call ≠ out ∧
      Recursive.UsesGuard source ds .opaqueHead call true ∧ Recursive.Full source ds (.stuck call true) ∧ Recursive.Full source ds (.red call out) := by sorry

-- Fire the zero rule of the installed Nat.rec with a constant Nat motive.
theorem recursorWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      names.constant 3 = ConLeche.natName.str "rec" ∧
      names.constant 1 = ConLeche.natZeroName ∧
      let nat := Expr.const 0 []
      let zero := Expr.const 1 []
      let call := [Expr.lam nat nat, zero, Expr.lam nat (.lam nat (.bvar 0)), zero].foldl
        Expr.app (.const 3 [.succ .zero])
      Recursive.UsesIota source ds .ordinary call out ∧ call ≠ out ∧ Recursive.Full source ds (.red call out) := by sorry

-- At the installed successor, the nonliteral major must use the NatSafe branch.
theorem recursorSuccessorWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      names.constant 3 = ConLeche.natName.str "rec" ∧
      names.constant 2 = ConLeche.natSuccName ∧ source.natOpClass 2 = 15 ∧
      let nat := Expr.const 0 []
      let major := Expr.app (.const 2 []) (.fvar 0 nat)
      let call := [Expr.lam nat nat,.const 1 [],Expr.lam nat (.lam nat (.bvar 0)),major].foldl
        Expr.app (.const 3 [.succ .zero])
      let pred := [Expr.lam nat nat,.const 1 [],Expr.lam nat (.lam nat (.bvar 0)),.fvar 0 nat].foldl
        Expr.app (.const 3 [.succ .zero])
      Recursive.UsesIota source ds .succ call out ∧ call ≠ out ∧
        Recursive.Full source ds (.red call pred) ∧ Recursive.Full source ds (.defeq call pred true) := by sorry

-- One declaration stream supplies data projections, structure eta, both string reductions,
-- and checked conversions through the indexed Acc and class-like NatDefault recursors.
-- The two projected proposition values distinguish the constructor applications in the chosen model.
theorem dataStructureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env)
      (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements s ds n env ∧
      (∀ nm ∈ [ConLeche.natName,ConLeche.eqName,ConLeche.listName,ConLeche.charName,
        ConLeche.stringName,n.constant 9,n.constant 10,n.constant 12,n.constant 13,n.constant 14,
        n.constant 15,n.constant 16,n.constant 17], (env.find? nm).isSome = true) ∧
      n.constant 0 = ConLeche.stringName ∧ n.constant 1 = ConLeche.stringOfListName ∧
      n.constant 8 = ConLeche.stringName.str "rec" ∧
      n.constant 12 = ConLeche.Name.anonymous.str "Acc" ∧ n.constant 13 = (n.constant 12).str "intro" ∧
      n.constant 14 = (n.constant 12).str "rec" ∧ n.constant 15 = ConLeche.Name.anonymous.str "NatDefault" ∧
      n.constant 16 = (n.constant 15).str "mk" ∧ n.constant 17 = (n.constant 15).str "rec" ∧
      let prop := Expr.sort .zero
      let pp := Expr.app (.app (.const 9 []) prop) prop
      let x := Expr.fvar 0 pp
      let y := Expr.fvar 1 (.app (.app (.const 9 []) pp) prop)
      let ctor := [prop,prop,.proj 9 0 x,.proj 9 1 x].foldl Expr.app (.const 10 [])
      let field := Expr.app (.const 7 [.zero]) (.const 4 [])
      let chars := Examples.charCons 'λ' Examples.charNil
      let stringCall := [Expr.lam (.const 0 []) field,Expr.lam field (.bvar 0),.strLit "λ"].foldl Expr.app
        (.const 8 [.succ .zero])
      StoreScoped (fun i => i < 2) x ∧ StoreScoped (fun i => i < 2) y ∧
      StoreScoped (fun i => i < 2) (.lam pp (.proj 9 1 (.bvar 0))) ∧
      StoreScoped (fun i => i < 2) ctor ∧ StoreScoped (fun _ => False) (.proj 0 0 (.strLit "λ")) ∧
      StoreScoped (fun _ => False) stringCall ∧
      Recursive.Full s ds (.check (.proj 9 1 x) prop) ∧
      Recursive.Full s ds (.check (.proj 9 0 (.proj 9 0 y)) prop) ∧
      Recursive.Full s ds (.check (.lam pp (.proj 9 1 (.bvar 0))) (.pi pp prop)) ∧
      Recursive.UsesStructure s ds .struct x ctor true ∧ Recursive.Full s ds (.defeq x ctor true) ∧
      Recursive.UsesProjection s ds .string (.proj 0 0 (.strLit "λ")) chars ∧
      Recursive.Full s ds (.red (.proj 0 0 (.strLit "λ")) chars) ∧
      (∃ out, Recursive.UsesIota s ds .string stringCall out) ∧
      Recursive.Full s ds (.red stringCall chars) ∧
      let u := Level.succ .zero
      let v := Level.succ u
      let alpha := Expr.fvar 0 (.sort u)
      let rel := Expr.fvar 1 (.pi alpha (.pi alpha prop))
      let idx := Expr.fvar 2 alpha
      let fam := fun y => [alpha,rel,y].foldl Expr.app (.const 12 [u])
      let below := fun y => Expr.pi alpha (.pi (.app (.app rel (.bvar 0)) y) (fam (.bvar 1)))
      let h := Expr.fvar 3 (below idx)
      let major := [alpha,rel,idx,h].foldl Expr.app (.const 13 [u])
      let motive := Expr.lam alpha (.lam (fam (.bvar 0)) (.sort u))
      let minor := Expr.lam alpha (.lam (below (.bvar 1)) (.lam
        (.pi alpha (.pi (.app (.app rel (.bvar 0)) (.bvar 2)) (.sort u))) prop))
      let accCall := [alpha,rel,motive,minor,idx,major].foldl Expr.app (.const 14 [v,u])
      let nat := Expr.const 6 []
      let clsMajor := Expr.app (.const 16 []) (.fvar 0 nat)
      let clsCall := [Expr.lam (.const 15 []) (.sort u),Expr.lam nat prop,clsMajor].foldl Expr.app (.const 17 [v])
      let consume := fun e => Expr.app (.fvar 5 (.pi prop prop)) (.fvar 4 e)
      Recursive.Full s ds (.red accCall prop) ∧ Recursive.Full s ds (.red clsCall prop) ∧
      StoreScoped (fun i => i < 6) (consume accCall) ∧ StoreScoped (fun i => i < 6) (consume clsCall) ∧
      Recursive.Full s ds (.check (consume accCall) prop) ∧ Recursive.Full s ds (.check (consume clsCall) prop) ∧
      let U := (ConLeche.SetTheory.univ 0 : V)
      ConLeche.SetModel.appList (m.M (n.constant 10) []) [U,U,ConLeche.SetTheory.unitSet,ConLeche.SetTheory.unitSet] ≠
        ConLeche.SetModel.appList (m.M (n.constant 10) []) [U,U,ConLeche.SetTheory.unitSet,ConLeche.SetTheory.empty] := by sorry

-- An indexed Acc constructor and its recursor have different index syntax. The
-- two-argument primitive-delta row supplies their comparison only at regular mode.
theorem regularIndexWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      n.constant 6 = ConLeche.natName ∧ n.constant 12 = ConLeche.Name.anonymous.str "Acc" ∧
      n.constant 13 = (n.constant 12).str "intro" ∧ n.constant 14 = (n.constant 12).str "rec" ∧
      n.constant 20 = ConLeche.natAddName ∧ s.natOpClass 20 = 1 ∧ s.constValue 20 (.const 21 []) 1 ∧
      let nat := Expr.const 6 []
      let x := Expr.fvar 0 nat
      let y := Expr.fvar 1 nat
      let left := [x,y].foldl Expr.app (.const 20 [])
      let right := [x,y].foldl Expr.app (.const 21 [])
      let u := Level.succ .zero
      let relation := Expr.fvar 2 (.pi nat (.pi nat (.sort .zero)))
      let fam := fun z => [nat,relation,z].foldl Expr.app (.const 12 [u])
      let below := Expr.pi nat (.pi (.app (.app relation (.bvar 0)) left) (fam (.bvar 1)))
      let major := [nat,relation,left,.fvar 3 below].foldl Expr.app (.const 13 [u])
      left ≠ right ∧ Recursive.Full s ds (.defeq left right false) ∧
      (∀ strict : Bool, ([x,y].length = 2 → strict = false) → ¬ DefEqOutput left right strict true) ∧
      ∃ (motive minor out : Expr),
        let call := [nat,relation,motive,minor,right,major].foldl Expr.app (.const 14 [.succ u,u])
        let use := Expr.app (.fvar 5 (.pi (.sort .zero) (.sort .zero))) (.fvar 4 call)
        Recursive.UsesIota s ds .ordinary call out ∧ Recursive.Full s ds (.red call (.sort .zero)) ∧
        StoreScoped (fun i => i < 6) use ∧ Recursive.Full s ds (.check use (.sort .zero)) := by sorry

-- And.rec eliminates into Type, the result is Prop itself, and the second proof field projects.
theorem andEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      n.constant 0 = ConLeche.andName ∧ n.constant 1 = ConLeche.andIntroName ∧ n.constant 2 = ConLeche.andRecName ∧
      let prop := Expr.sort .zero
      let a := Expr.fvar 0 prop
      let b := Expr.fvar 1 prop
      let l := Expr.fvar 2 a
      let r := Expr.fvar 3 b
      let family := Expr.app (.app (.const 0 []) a) b
      let x := Expr.fvar 4 family
      let major := [a,b,l,r].foldl Expr.app (.const 1 [])
      let pre := [a,b,Expr.lam family (.sort (.succ .zero)),Expr.lam a (.lam b prop)]
      let recHead := Expr.const 2 [.succ (.succ .zero)]
      Recursive.Full s ds (.red ((pre ++ [major]).foldl Expr.app recHead) prop) ∧
      Recursive.Full s ds (.check (.proj 0 1 x) b) ∧
      let stuckCall := (pre ++ [x]).foldl Expr.app recHead
      let wrapped := Expr.app (.lam a stuckCall) l
      let app := Expr.app (.fvar 6 (.pi stuckCall prop)) (.fvar 5 wrapped)
      Recursive.UsesGuard s ds .one stuckCall true ∧ Recursive.Full s ds (.stuck stuckCall true) ∧ Recursive.Full s ds (.defeq wrapped stuckCall true) ∧
      StoreScoped (fun i => i < 7) app ∧ Recursive.Full s ds (.check app prop) := by sorry

-- Reducing Nat.rec and its beta redexes exposes the function type needed by Check.
theorem recursorConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      n.constant 3 = ConLeche.natName.str "rec" ∧
      n.constant 1 = ConLeche.natZeroName ∧ n.constant 0 = ConLeche.natName ∧
      let nat := Expr.const 0 []
      let field := Expr.pi nat nat
      let args := [Expr.lam nat (.sort (.succ .zero)),field,Expr.lam nat (.lam (.sort (.succ .zero)) (.bvar 0)),.const 1 []]
      let call := args.foldl Expr.app (.const 3 [.succ (.succ .zero)])
      let app := Expr.app (.fvar 0 call) (.fvar 1 nat)
      let zero := Expr.const 1 []
      let inner := [Expr.lam nat nat,zero,Expr.lam nat (.lam nat (.bvar 0)),zero].foldl Expr.app (.const 3 [.succ .zero])
      let nested := (args.take 3 ++ [inner]).foldl Expr.app (.const 3 [.succ (.succ .zero)])
      Recursive.Full s ds (.red inner zero) ∧ Recursive.Full s ds (.red nested field) ∧
      ∃ mid, call ≠ mid ∧ mid ≠ field ∧ Recursive.Full s ds (.red call mid) ∧
        Recursive.Full s ds (.red mid field) ∧ Recursive.Full s ds (.defeq call field true) ∧
        StoreScoped (fun i => i < 2) app ∧ Recursive.Full s ds (.check app nat) := by sorry

-- The typed String former participates in full checking before String.ofList is installed.
theorem stringPrefixWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (n : Names) (env : ConLeche.Env) (caps : ConLeche.IndCaps),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s RecursorRows.emptyDeclarations n env ∧
      s.stringAddress 0 = some .stringType ∧ s.constType 0 0 Examples.typeSort 1 ∧
      n.constant 0 = ConLeche.stringName ∧ env.find? ConLeche.stringName =
        some (.indInfo ⟨ConLeche.stringName,[],.sort (.succ .zero)⟩ caps) ∧
      env.find? ConLeche.stringOfListName = none ∧
      Core.Check s RecursorRows.emptyDeclarations (.const 0 []) Examples.typeSort := by sorry

-- The typed Nat former participates in full checking before either constructor is installed.
theorem natPrefixWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (n : Names) (env : ConLeche.Env) (caps : ConLeche.IndCaps),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s RecursorRows.emptyDeclarations n env ∧
      s.natAddress 0 = true ∧ s.constType 0 0 Examples.typeSort 1 ∧ n.constant 0 = ConLeche.natName ∧
      env.find? ConLeche.natName = some (.indInfo ⟨ConLeche.natName,[],.sort (.succ .zero)⟩ caps) ∧
      env.find? ConLeche.natZeroName = none ∧ env.find? ConLeche.natSuccName = none ∧
      Core.Check s RecursorRows.emptyDeclarations (.const 0 []) Examples.typeSort := by sorry

-- One model exercises declaration reads, binder conversion and an open-term frame.
theorem modelWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧
      Core.Red source RecursorRows.emptyDeclarations (.const 0 []) (.sort .zero) ∧
      Core.Check source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Core.Infer source RecursorRows.emptyDeclarations (.const 0 []) (.sort (.succ .zero)) ∧
      Core.DefEq source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.letE (.sort .zero) (.bvar 0) (.bvar 0)))
        (.lam (.sort .zero) (.bvar 0)) true ∧
      Core.Check source RecursorRows.emptyDeclarations (.fvar 0 (.sort .zero)) (.sort .zero) ∧
      StoreScoped (fun i => i < 1) (.fvar 0 (.sort .zero)) ∧
      ConLeche.Sem.Frame 1 (term names id (.fvar 0 (.sort .zero))) := by sorry

-- One model satisfies both environment agreements, distinguishes the Boolean values,
-- and supports derivations for carry addition, a false comparison, successor packing
-- and a delta fallback. The binary classes witnessed are 1 and 8. The current proof
-- stores Nat.beq and the Bool declarations as axioms, which con-leche's checker would
-- reject at those names, and interprets the helper to which Nat.add unfolds as addition.
theorem primitiveOperationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements Examples.primitiveEnv RecursorRows.emptyDeclarations names env ∧ Recursive.Agreements Examples.fallbackEnv RecursorRows.emptyDeclarations names env ∧
      Core.Red Examples.fallbackEnv RecursorRows.emptyDeclarations (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
        (.app (.app Examples.fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      m.M (names.constant 6) [] ≠ m.M (names.constant 7) [] ∧
      Core.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) ∧
      Core.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) ∧
      Core.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) := by sorry

-- The source and model environments satisfy EnvironmentAgreement, and the typed
-- class-4 slot names a stored Nat.div. The source reduces 7 / 2 to 3, and the
-- model's function gives the same value. The statement asserts neither RulesInputs
-- nor checker admission.
theorem divisionOperationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
      (slot provider : Nat) (ty : Expr),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧ source.natOpClass slot = 4 ∧
      source.constType slot 0 ty provider ∧ names.constant slot = ConLeche.natDivName ∧
      (env.find? ConLeche.natDivName).isSome = true ∧
      Core.Red source RecursorRows.emptyDeclarations (Primitive.app₂ slot (.natLit 7) (.natLit 2)) (.natLit 3) ∧
      ConLeche.SetTheory.app (ConLeche.SetTheory.app (m.M (names.constant slot) [])
        (ConLeche.SetTheory.vnat 7)) (ConLeche.SetTheory.vnat 2) = ConLeche.SetTheory.vnat 3 := by sorry

-- The installed Nat basis supports both typing grades, zero expansion and successor packing.
theorem naturalLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Core.Check source RecursorRows.emptyDeclarations (.natLit 16777216) (.const 0 []) ∧ Core.Infer source RecursorRows.emptyDeclarations (.natLit 0) (.const 0 []) ∧
      Core.Red source RecursorRows.emptyDeclarations (.natLit 0) (.const 1 []) ∧ Core.Red source RecursorRows.emptyDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) := by sorry

-- The witness gives package lookup, literal typing and expansion. The current proof
-- extends the Nat basis with seven axioms with trivial values, so all strings denote
-- the same value in that model.
theorem stringLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Core.Check source RecursorRows.emptyDeclarations (.strLit "λ") (.const 0 []) ∧
      ∃ arg, Core.DefEq source RecursorRows.emptyDeclarations (.strLit "λ") (.app (.const 1 []) arg) true := by sorry

-- One installed structure supports field reduction, both typing grades and eta.
theorem projectionStructureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      let t := Expr.pi Examples.propSort (.pi (.bvar 0) (.bvar 1))
      let a := Expr.fvar 0 (.const 10 [])
      let x := Expr.fvar 0 t
      let p := Expr.proj 10 0 a
      let b := Expr.app (.const 9 []) p
      Recursive.UsesProjection source ds .field (.proj 10 0 (.app (.const 9 []) x)) x ∧
      Recursive.Full source ds (.red (.proj 10 0 (.app (.const 9 []) x)) x) ∧
      (∀ full : Bool, Recursive.UsesProjectionTyping source ds full 10 0 a t ∧
        Recursive.Full source ds (if full then .check p t else .infer p t)) ∧
      Recursive.UsesStructure source ds .struct a b true ∧ Recursive.Full source ds (.defeq a b true) := by sorry

end VLean.CoreSoundness
