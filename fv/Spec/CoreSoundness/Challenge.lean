/-
A finite derivation of the core rules has its con-leche interpretation.
Check gives membership in the reported type. Infer gives the function or
proof classification for well-denoted inputs. Reduction and conversion
preserve meanings under their well-denotedness and nonproof hypotheses.
TermAdmission states the point-history consistency corollary.

The caller supplies set theory and an EnvModel. The agreements identify
constant lookups, reserved names, projections, recursors and quotients in
that model. Reindexing embeds the available free variables in a target
context while respecting their order. The semantic conclusions retain
con-leche's frame and typed-assignment premises. Term admission constructs
these agreements for point histories only. The specialized literal,
primitive, projection typing and reduction, iota, quotient and structure
cases have conditional soundness. A point history never publishes their
required declaration facts.

Spec/Rules mirrors the core rule set of Rust PR #62 (checked-rule-premises)
by inspection at e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845. It compares decoded
terms, not identifiers or digests, and abstracts away range checks, trace
provenance and axiom-set accounting. Some optional conversions allow either
mode where Rust asks for regular mode. Batch imports and hashing are outside
the claim. verify.py checks the Lean statements with comparator. There is no
differential check against the circuit. The con-leche pin is
f619b39396be03e2a51ee96aa9ff20f9df6f3b78.

Two limitations of the circuit rules matter here. Projection excludes indexed
one-constructor families. In data projection, a former with a result sort
visible only by reduction can fail the syntactic telescope guard.

Catalog reachability (docs/rule-fields.json at e26f0ca3)
Expression rules usable in admitted point histories 33
Expression rules conditional on extra declarations  48
Core soundness, premise relations and inline guards 156
Core premises realized by list functions              4
Independent level comparison                         8
Point admission soundness                            4
Stated as Lean rules without a challenge             0
No Lean counterpart                                134
Total                                              387

Count each catalog name once, assigning expression rules with a semantic
conclusion first, then rules appearing only in their premises (including the
14 projection and iota guard cases introduced by PR #62), then the eight
level-geq cases. Of the 81 expression cases, point contexts can supply the
five ordinary reductions, eight Check, eight Infer and twelve DefEq cases,
including projection congruence without a projection table. The other
38 reductions, three Check, three Infer and four DefEq cases read declarations
not supplied by point admission. The four point rules are counted separately.
concat-nil and concat-snoc use List.append, and apps-nil and apps-snoc
use List.foldl Expr.app, as in RecursorRows.Prefix and Fire. The
ctor-parent authentication rule is outside the claim: CtorOf is a
supplied declaration premise. Other names without counterparts include
the lz-* tests, family, nested and quotient admission, reserved-declaration
scaffolding and digests. Normal, stuck and natural safety count as premises.
Outside their own recursion, Rust's geq-* rules are read by ctor-field and
family-fields-snoc. Neither admission rule is present here. The standalone
levelComparison states their semantic inequality ahead of those rules.
Rooted and Uses* select witness roots only. The kind indices identify row
variants, and ProjectionType gives the typing witness its name. The
abbreviations Core.Red and Core.DefEq are used only by modelWitness.

The witnesses guard model lookup, framing, projection and structure eta,
K and eta iota, quotient lift at zero and quotient ind, and both literal
checks. specialRulesWitness shares a target but uses a different source
in each branch. The agreements are not shown jointly for a single source.
No witness with a model exercises primitiveLookup, boolCtorLookup or
primitive definitionLookup. Conditional primitive rules are red-nat-add,
red-nat-ble-{true,false}, red-nat-beq-{true,less,greater},
red-nat-{sub,sub-trunc,mul,div,div-zero,mod,mod-zero,gcd-left,gcd-right,
land,lor,xor,pow-base,pow,shift-left,shift-right,shift-left-zero,shift-right-zero},
red-delta-nat-{left,right} and defeq-delta-nat. Other unwitnessed
cases include the ordinary, successor and string iota rules (red-iota,
red-iota-succ, red-iota-string), red-nat-zero, red-nat-succ, red-nat-succ-lit,
red-proj-string, infer-nat, infer-string, defeq-unit and defeq-string. The two
inference rules have the premises of check-nat and check-string, which are
witnessed.
Arithmetic support is proved inside the conditional core proof. The rule
mirror is inspected, not tested here by a separate example challenge.
-/
import Spec.CoreSoundness.Claims

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

-- Interpret all four judgments under any compatible reindexing.
theorem soundness (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (declarations : RecursorRows.Declarations) (names : Names) (target : ConLeche.Env) (model : ConLeche.Model.EnvModel V target)
    (levels : ConLeche.Name → Nat) (agreements : CoreSoundness.Agreements source declarations names target) (reindexing : Reindexing) :
    CoreSoundness.FullClaims V source declarations names target model levels reindexing := by sorry

-- Comparison implies the corresponding inequality of evaluated levels.
-- The level-geq judgment has its own conclusion outside the expression claims.
theorem levelComparison (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : Leq u v) : (level names u).eval φ ≤ (level names v).eval φ := by
  sorry

-- One model exercises declaration reads, binder conversion and an open-term frame.
theorem modelWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source RecursorRows.emptyDeclarations names env ∧
      Core.Red source RecursorRows.emptyDeclarations (.const 0 []) (.sort .zero) ∧
      Core.Check source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Recursive.Full source RecursorRows.emptyDeclarations (.infer (.const 0 []) (.sort (.succ .zero))) ∧
      Core.DefEq source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.letE (.sort .zero) (.bvar 0) (.bvar 0)))
        (.lam (.sort .zero) (.bvar 0)) true ∧
      Core.Check source RecursorRows.emptyDeclarations (.fvar 0 (.sort .zero)) (.sort .zero) ∧
      ConLeche.Sem.Frame 1 (term names id (.fvar 0 (.sort .zero))) := by sorry

theorem projectionStructureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source ds names env ∧
      let t := Expr.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
      let a := Expr.fvar 0 (.const 10 [])
      let x := Expr.fvar 0 t
      let p := Expr.proj 10 0 a
      let b := Expr.app (.const 9 []) p
      Recursive.UsesProjection source ds .field (.proj 10 0 (.app (.const 9 []) x)) x ∧
      Recursive.Full source ds (.red (.proj 10 0 (.app (.const 9 []) x)) x) ∧
      (∀ full : Bool, Recursive.UsesProjectionTyping source ds full 10 0 a t ∧
        Recursive.Full source ds (if full then .check p t else .infer p t)) ∧
      Recursive.UsesStructure source ds .struct a b true ∧ Recursive.Full source ds (.defeq a b true) := by sorry

/-- One target environment has a model and supports a K reduction with an
opaque-head guard, neutral eta, a checked quotient representative at zero,
quotient induction and literal typing. The stuck guard and the K reduction
are different judgments. Each branch has its own source indices. -/
theorem specialRulesWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env), Nonempty (ConLeche.Model.EnvModel V env) ∧
      (∃ s ds names e out, CoreSoundness.Agreements s ds names env ∧
        Recursive.UsesGuard s ds .opaqueHead e true ∧ Recursive.UsesIota s ds .k e out) ∧
      (∃ s ds names e out, CoreSoundness.Agreements s ds names env ∧
        Recursive.UsesIota s ds .eta e out) ∧
      (∃ s ds names e out c v args, CoreSoundness.Agreements s ds names env ∧
        Spine e (.const c [.zero,v]) args ∧
        Recursive.Rooted (Recursive.FullRow s ds) (fun reads => Recursive.LiftStep s reads e out)) ∧
      (∃ s ds names e out, CoreSoundness.Agreements s ds names env ∧
        Recursive.Rooted (Recursive.FullRow s ds) (fun reads =>
          QuotientRows.Induction s (Recursive.Red reads) (Recursive.DefEq reads) e out)) ∧
      (∃ s ds names nat str, CoreSoundness.Agreements s ds names env ∧
        Core.Check s ds (.natLit 0) (.const nat []) ∧ Core.Check s ds (.strLit "") (.const str [])) := by sorry

end VLean.CoreSoundness
