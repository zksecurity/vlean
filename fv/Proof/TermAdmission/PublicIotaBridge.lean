/-
The public ι equation of a stored recursor rule has a member, without con-leche's `ruleReadsB`.

`ConLeche.Model.iotaEqOf_holdsE` reads the statement's ι equation through the checker's rule
`ruleReadsB`, whose field-domain clause (`fits_rule_transfer`) is too strong for annotation-stripped
fields whose shared constructor parameter domains are only convertible to the family's.  Here the
rule is replaced by its explicit pieces: the stored recursor and constructor lookups, the
statement's parts `iotaPartsOf` and the proofs' parts `iotaPartsAt`, equal indices, levels and
parameters, and one semantic transfer: every fit of the public telescope `pre ++ p'.fieldDoms`
is a fit of the internal telescope `pre ++ p.fieldDoms`.  Everything else is con-leche's
(`ruleEq_sides`, `iotaEqAt_of`, `iotaEqMk_sides`, `foldr_forallE_app_inj`, `iotaEqOf_inv`,
`fitsS_foldr_append`, `pt_mem_eval_foldr`).

`IotaRead` packages the pieces for one rule; `ruleHolds_of_storedAs` turns a stored recursor, whose
rules read, into the `RuleHolds` of the public record it stores (`StoredAs`), and
`modelOf_rec_of_storedAs` into its `ModelOf`.
-/
import ConLeche.IsModel
import ConLeche.Model.IsModelBridge
import ConLeche.Model.IotaReadSem
import ConLeche.Model.Install
import ConLeche.Model.RuleEqsSound
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Inductives.IotaRead

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.PublicIotaBridge
open ConLeche
open SetTheory ConLeche.SetModel ConLeche.Sem ConLeche.Model
open ConLeche.SetTheory.Tower (FitsS)

universe w

variable {V : Type w} [SetTheory V]

/-- **The semantic transfer**: at the model `M`, every fit of the telescope `pre ++ ds'` (whatever
its body) is a fit of the telescope `pre ++ ds`. -/
def FieldTransfer (M : Name → List Nat → V) (pre ds' ds : List Expr) : Prop :=
  ∀ (B : Expr) (φ : LevelParam → Nat) (vs : List V),
    FitsS (evalTele M φ σ₀ (pre ++ ds').length ρ₀ ((pre ++ ds').foldr .forallE B)) vs →
    FitsS (evalTele M φ σ₀ (pre ++ ds).length ρ₀ ((pre ++ ds).foldr .forallE B)) vs

/-- **One rule reads, semantically**: the statement's parts `p'` (`iotaPartsOf`) and the proofs'
parts `p` (`iotaPartsAt`, through the stored constructor) agree on indices, levels and parameters,
and the fields' domains transfer (`FieldTransfer`) under the recursor's rule prefix. -/
def IotaRead (M : Name → List Nat → V) (find? : Name → Option ConstantInfo)
    (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule) : Prop :=
  ∃ (p' p : IotaParts) (cvj : ConstantVal) (cnP nF : Nat) (T : Name),
    iotaPartsOf cv mI rP i rl = some p' ∧
    find? rl.ctor = some (.ctorInfo cvj cnP nF T) ∧
    iotaPartsAt cvj cnP mI rP rl = some p ∧
    p'.idx = p.idx ∧ p'.us = p.us ∧ p'.params = p.params ∧
    ∀ pre rest, cv.type.stripPis rP = some (pre, rest) →
      FieldTransfer M pre p'.fieldDoms p.fieldDoms

/-- **A rule's ι equation has a member**, from the explicit pieces of its reading: the stored
recursor and constructor, the two readings' parts (equal indices, levels and parameters) and the
semantic transfer of the fields' domains; `Eq` reads as equality. -/
theorem iotaEqOf_holds_of_transfer {env : Env} (m : EnvModel V env) (heqR : EqReads m.M)
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hf : env.find? cv.name = some (.recInfo cv mI rP isK rules))
    {i : Nat} {rl : RecRule} (hrl : rules[i]? = some rl)
    {p' p : IotaParts} {cvj : ConstantVal} {cnP nF0 : Nat} {T0 : Name}
    (hp' : iotaPartsOf cv mI rP i rl = some p')
    (hfj : env.find? rl.ctor = some (.ctorInfo cvj cnP nF0 T0))
    (hp : iotaPartsAt cvj cnP mI rP rl = some p)
    (hidx : p'.idx = p.idx) (hus : p'.us = p.us) (hps : p'.params = p.params)
    (htr : ∀ pre rest, cv.type.stripPis rP = some (pre, rest) →
      FieldTransfer m.M pre p'.fieldDoms p.fieldDoms)
    {e' : Expr} (he' : iotaEqOf cv mI rP i rl = some e') (φ : LevelParam → Nat) :
    ∃ x, x ∈ˢ Expr.eval m.M φ σ₀ ρ₀ e' := by
  have hmem := Env.find?_mem hf
  have hrlm : rl ∈ rules := List.mem_of_getElem? hrl
  obtain ⟨pre, doms, body, u, p'', hfr, hp'', rfl⟩ := iotaEqOf_inv he'
  rw [hp'] at hp''
  cases hp''
  have heAt := iotaEqAt_of (cvj := cvj) (cnP := cnP) hfr hp
  obtain ⟨ty, lhs, rhs, he'B, heB⟩ := iotaEqMk_sides cv rP (mI - rP) pre body u rl hidx hus hps
  rw [heB] at heAt
  have hin : (pre ++ p.fieldDoms).foldr .forallE
      (.app (.app (.app (.const eqName [u]) ty) lhs) rhs) ∈ ruleEqs env := by
    unfold ruleEqs
    refine List.mem_flatMap.mpr ⟨_, hmem, ?_⟩
    rw [show env.find? (ConstantInfo.recInfo cv mI rP isK rules).name =
      some (.recInfo cv mI rP isK rules) from hf]
    refine List.mem_filterMap.mpr ⟨rl, hrlm, ?_⟩
    unfold iotaEq
    rw [hfj]
    exact heAt
  obtain ⟨ds', u', ty', lhs', rhs', he1, H⟩ := ruleEq_sides m hin
  unfold eqApp at he1
  obtain ⟨rfl, h1, rfl⟩ := foldr_forallE_app_inj he1
  injection h1 with h2 h3
  subst h3
  injection h2 with h4 h5
  subst h5
  injection h4 with h6 h7
  injection h7 with h8
  subst h8
  obtain ⟨rest, hpre⟩ : ∃ rest, cv.type.stripPis rP = some (pre, rest) := by
    unfold iotaFrame at hfr
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hfr
    obtain ⟨⟨pre0, rest⟩, h, _, _, _, _, he⟩ := hfr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨rest, h⟩
  rw [he'B]
  refine ⟨pt, pt_mem_eval_foldr _ fun vs hvf => ?_⟩
  obtain ⟨hTu, hLT, hRL⟩ := H φ vs (htr pre rest hpre _ φ vs hvf)
  have hbody : Expr.eval m.M φ σ₀ (pushList vs ρ₀)
      (.app (.app (.app (.const eqName [u]) ty) lhs) rhs) =
      eqv (Expr.eval m.M φ σ₀ (pushList vs ρ₀) lhs) (Expr.eval m.M φ σ₀ (pushList vs ρ₀) rhs) := by
    simp only [eval_app, eval_const, List.map_cons, List.map_nil]
    exact heqR _ _ _ _ hTu hLT (hRL ▸ hLT)
  rw [hbody, hRL]
  exact ⟨IsTy_eqv _ _, pt_mem_eqv_self _⟩

/-- **Con-leche's rule gives the reading**: a rule that `ruleReadsB` accepts reads semantically at
every environment model, so the explicit hypotheses are weaker than the checker's rule. -/
theorem iotaRead_of_ruleReadsB {env : Env} (m : EnvModel V env)
    {cv : ConstantVal} {mI rP i : Nat} {rl : RecRule}
    (hread : ruleReadsB env.find? cv mI rP i rl = true) :
    IotaRead m.M env.find? cv mI rP i rl := by
  obtain ⟨p', cvj, cnP, nF0, T0, p, hp', hfj, hp, hidx, hus, hps, hfd⟩ := ruleReadsB_inv hread
  refine ⟨p', p, cvj, cnP, nF0, T0, hp', hfj, hp, hidx, hus, hps, ?_⟩
  intro pre rest hpre B φ vs hvf
  exact fits_rule_transfer m hfj hpre hp hfd hvf

/-- `iotaEqOf_holds_of_transfer` from a packaged `IotaRead` at the stored lookups. -/
theorem iotaEqOf_holds_of_read {env : Env} (m : EnvModel V env) (heqR : EqReads m.M)
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hf : env.find? cv.name = some (.recInfo cv mI rP isK rules))
    {i : Nat} {rl : RecRule} (hrl : rules[i]? = some rl)
    (hread : IotaRead m.M env.find? cv mI rP i rl) {e' : Expr}
    (he' : iotaEqOf cv mI rP i rl = some e') (φ : LevelParam → Nat) :
    ∃ x, x ∈ˢ Expr.eval m.M φ σ₀ ρ₀ e' := by
  obtain ⟨p', p, cvj, cnP, nF, T, hp', hfj, hp, hidx, hus, hps, htr⟩ := hread
  exact iotaEqOf_holds_of_transfer m heqR hf hrl hp' hfj hp hidx hus hps htr he' φ

/-- **A rule's `RuleHolds`** from the explicit pieces of its reading. -/
theorem ruleHolds_of_transfer {env : Env} (m : EnvModel V env) (heqR : EqReads m.M)
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hf : env.find? cv.name = some (.recInfo cv mI rP isK rules))
    {i : Nat} {rl : RecRule} (hrl : rules[i]? = some rl)
    {p' p : IotaParts} {cvj : ConstantVal} {cnP nF0 : Nat} {T0 : Name}
    (hp' : iotaPartsOf cv mI rP i rl = some p')
    (hfj : env.find? rl.ctor = some (.ctorInfo cvj cnP nF0 T0))
    (hp : iotaPartsAt cvj cnP mI rP rl = some p)
    (hidx : p'.idx = p.idx) (hus : p'.us = p.us) (hps : p'.params = p.params)
    (htr : ∀ pre rest, cv.type.stripPis rP = some (pre, rest) →
      FieldTransfer m.M pre p'.fieldDoms p.fieldDoms)
    (φ : LevelParam → Nat) : RuleHolds V m.M φ cv mI rP i rl :=
  fun _ he' => iotaEqOf_holds_of_transfer m heqR hf hrl hp' hfj hp hidx hus hps htr he' φ

/-- **A stored recursor's rule holds as the public record's** (`StoredAs`): the record's rule
`i` is the stored one up to its firing mode, which the statement's reading does not read, so the
stored rule's `IotaRead` gives the record's `RuleHolds`. -/
theorem ruleHolds_of_storedAs {env : Env} (m : EnvModel V env) (heqR : EqReads m.M)
    {ci : ConstantInfo} {cv : ConstantVal} {mI rP : Nat} {isK' : Bool}
    {rules rules' : List RecRule}
    (hf : env.find? cv.name = some ci) (hci : ci = .recInfo cv mI rP isK' rules')
    (hrules : rules'.map RecRule.unfired = rules.map RecRule.unfired)
    (hreads : ∀ i rl', rules'[i]? = some rl' → IotaRead m.M env.find? cv mI rP i rl')
    (φ : LevelParam → Nat) :
    ∀ i rl, rules[i]? = some rl → RuleHolds V m.M φ cv mI rP i rl := by
  subst hci
  intro i rl hrl e' he'
  have hi := congrArg (·[i]?) hrules
  simp only [List.getElem?_map, hrl, Option.map_some] at hi
  obtain ⟨rl', hrl', hu⟩ : ∃ rl', rules'[i]? = some rl' ∧ rl'.unfired = rl.unfired := by
    cases h : rules'[i]? with
    | none => rw [h] at hi; exact nomatch hi
    | some rl' => rw [h] at hi; exact ⟨rl', rfl, Option.some.inj hi⟩
  have he'' : iotaEqOf cv mI rP i rl' = some e' := by
    rw [← iotaEqOf_unfired, show { rl' with fire := .plain } = rl'.unfired from rfl, hu]
    exact he'
  exact iotaEqOf_holds_of_read m heqR hf hrl' (hreads i rl' hrl') he'' φ

/-- **A recursor record has a model** where it is stored (`StoredAs`), `Eq` reads as equality and
each stored rule reads semantically (`IotaRead`). -/
theorem modelOf_rec_of_storedAs {env : Env} (m : EnvModel V env) (heqR : EqReads m.M)
    {ci c : ConstantInfo} (hf : env.find? c.name = some ci) (hst : StoredAs ci c)
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hc : c = .recInfo cv mI rP isK rules)
    (hreads : ∀ isK' rules', ci = .recInfo cv mI rP isK' rules' →
      ∀ i rl', rules'[i]? = some rl' → IotaRead m.M env.find? cv mI rP i rl') :
    ModelOf m.M c := by
  obtain ⟨hcv, -, hrc, -⟩ := hst
  obtain ⟨isK', rules', hci, hrules⟩ := hrc cv mI rP isK rules hc
  intro vals hl
  refine ⟨?_, ?_⟩
  · have := (m.const_ty c.name ci hf vals (by rw [hcv]; exact hl)).2
    rw [hcv] at this
    exact this
  · subst hc
    have hcn : cv.name = (ConstantInfo.recInfo cv mI rP isK rules).name := rfl
    rw [← hcn] at hf
    exact ruleHolds_of_storedAs m heqR hf hci hrules (hreads isK' rules' hci) _


end VLean.TermAdmission.PublicIotaBridge
