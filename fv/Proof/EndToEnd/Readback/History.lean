import Proof.EndToEnd.Readback.Table
import Proof.EndToEnd.PointHistory

/-! The declaration table may contain more entries than the target type
mentions. A closed type checked in an earlier history refers only to
slots already published in that history. It is enough to agree on the
intersection of the two sets of slots. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Core.Admission Core.Families TermAdmission CoreSoundness
open Encoder (ClaimExecution addressName digestAt)
open private resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder

def ContextAddress (log : J0.Log) (claim : Claim) (address : J0.Digest) : Prop :=
  ∃ a i schedule ds addr info order table before n record,
    ClaimExecution log claim a i schedule ds addr info ∧
    resolveClaim claim = some order ∧
    (order.foldlM encodeDeclaration []).run {} = some (table, before) ∧
    table.lookup n = some record ∧ digestAt ds record.digest = address

def SharedNames (log : J0.Log) (claim : Claim) (slot : J0.Digest → Nat)
    (prior : List Declaration) (names : ConLeche.Name → ConLeche.Name) : Prop :=
  ∀ {d n}, (slot d, n) ∈ historyEntries prior → ContextAddress log claim d →
    names n = addressName log d

variable {log : J0.Log} {c : Claim} {slot : J0.Digest → Nat}
  {prior : List Declaration} {names : ConLeche.Name → ConLeche.Name}
  {Γ : Context} {point : Point}

private noncomputable def fillNames (log : J0.Log) (slot : J0.Digest → Nat)
    (prior : List Declaration) (base : Names) : Names := by
  classical
  exact { base with constant := fun i =>
    if ∃ n, (i, n) ∈ historyEntries prior then base.constant i
    else addressName log (Function.invFun slot i) }

private theorem filled_table (good : ¬J0.Bad log) (inj : Function.Injective slot)
    (same : SharedNames log c slot prior names) (before : Admits prior Γ)
    (fresh : Fresh Γ point.index) :
    Encoder.ContextNames log c slot (fillNames log slot prior
      (consumerNames (.point point :: prior) names)) := by
  intro a i schedule ds addr info order table start run resolved built n record found
  let d := digestAt ds record.digest
  have reached : ContextAddress log c d :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, run, resolved, built, found, rfl⟩
  have encoded : addressName log d = n := (run.table_named good resolved built).lookup found
  change (fillNames log slot prior _).constant (slot d) = n
  unfold fillNames
  dsimp only
  split
  · rename_i old
    obtain ⟨key, mem⟩ := old
    have ne : slot d ≠ point.index := by
      intro eq
      obtain ⟨u, t, rank, declared⟩ := (typeInHistory before _).mpr ⟨key, mem⟩
      exact fresh u t rank (eq ▸ declared)
    have lookup : (inputNames (.point point :: prior)).constant (slot d) = key := by
      change ((historyEntries (.point point :: prior)).lookup (slot d)).getD _ = _
      have miss : (slot d == point.index) = false :=
        Bool.eq_false_iff.mpr (fun h => ne (beq_iff_eq.mp h))
      simp only [historyEntries, List.flatMap_cons, Declaration.constants, List.singleton_append,
        List.lookup, miss]
      have hit := lookupOfMem (indicesDistinct before) mem
      unfold historyEntries at hit
      rw [hit]; rfl
    change names ((inputNames (.point point :: prior)).constant (slot d)) = _
    rw [lookup, same mem reached, encoded]
  · rw [Function.leftInverse_invFun inj d, encoded]

private theorem filled_type {e t : VLean.Expr} {base : Names} {params : List ConLeche.Name}
    (log : J0.Log) (slot : J0.Digest → Nat)
    (before : Admits prior Γ) (checked : Core.Check Γ.1 Γ.2 e t) (closed : e.fvb = 0) :
    term (declarationNames (fillNames log slot prior base) params) id e =
      term (declarationNames base params) id e := by
  have refs := closedCheckReferences (fun i h => (typeInHistory before i).mp h) checked closed
  have entries : ∀ i, (∃ n, (i, n) ∈ historyEntries prior) →
      id (base.constant i) = (fillNames log slot prior base).constant i := by
    intro i mem
    simp [fillNames, mem]
  have changeNames := renameTranslatedTerm
    (a := declarationNames base params) (b := declarationNames (fillNames log slot prior base) params)
    (f := id) (g := id) entries (fun _ => rfl) id refs
  rw [← changeNames]
  exact renameTranslatedTerm (a := declarationNames base params) (b := declarationNames base params)
    (f := id) (g := id) (fun _ _ => rfl) (fun _ => rfl) id refs

theorem SharedNames.target_type {a i : Encoder.Ref} {f : Encoder.Schedule} {ds : Array Digest}
    {address info : Digest} {header digest : J0.Digest} {e t : VLean.Expr}
    (same : SharedNames log c slot prior names)
    (run : ClaimExecution log c a i f ds address info) (good : ¬J0.Bad log)
    (inj : Function.Injective slot) (before : Admits prior Γ) (fresh : Fresh Γ point.index)
    (opened : J0.Absorb log J0.zero [header, digest] (J0.Encoding.unpack info))
    (decoded : K.Expressions.readDigest log (K.Judgment.references log slot) digest = e)
    (checked : Core.Check Γ.1 Γ.2 e t) (closed : e.fvb = 0) :
    term (declarationNames (consumerNames (.point point :: prior) names)
      c.target.levelParams) id e = c.target.type := by
  have translated := run.type_of_info good (filled_table good inj same before fresh) opened
  rw [decoded, filled_type log slot before checked closed] at translated
  exact translated

end VLean.EndToEnd
