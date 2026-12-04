import Proof.AdmissionSoundness.FamilyFormer
import Proof.AdmissionSoundness.FieldUniverses
import Proof.Families.Carrier

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name)
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower ConLeche.Model

variable {V : Type _} [ConLeche.SetTheory V]

private theorem smallTele {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V)
    {w n : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr} {r : ConLeche.Expr}
    (tele : e.stripPis n = some (ds,r))
    (small : ∀ a ∈ ds, ∀ ρ : Nat → V, eval M φ σ ρ a ∈ˢ (univ w : V))
    (ρ : Nat → V) : TeleIn w (evalTele M φ σ n ρ e) := by
  induction n generalizing e ds ρ with
  | zero => trivial
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a body =>
      simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at tele
      obtain ⟨⟨tail,rest⟩,ht,h⟩ := tele
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨small _ List.mem_cons_self _,fun x _ =>
        ih ht (fun d hd => small _ (List.mem_cons_of_mem _ hd)) _⟩

open VLean.AdmissionRules VLean.Core VLean.CoreSoundness
variable {tables : RecursorRows.Declarations}

-- For a crest with closed field domains, smallness holds at every hole
-- tuple. The core checks may run at the staged former model; resolution of
-- the domain in the prefix transfers its value back to the carrier datum.
theorem closedCarrierFields {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l erasable rank : Cell}
    (read : j.available (.familyFields block fs ds idx l erasable rank))
    (src : Core.Environment)
    (checks : ∀ a t q, j.available (.check a t q) → (Ranged q → q.val < rank.val) →
      Checked.Check src tables (s.term a) (s.term t))
    (reds : ∀ a t q, j.available (.red a t q) → (Ranged q → q.val < rank.val) →
      Checked.Red src tables (s.term a) (s.term t))
    {env envF : ConLeche.Env} (m : EnvModel V env) (mF : EnvModel V envF)
    (agree : AgreeOn env m.M mF.M) (n : Names) (ag : CoreSoundness.Recursive.Agreements src tables n envF)
    (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level)) (c k : Nat) (terminal : ConLeche.Expr)
    (tele : (blkCrest p c k).stripPis (blkCtor p c k).2 =
      some ((s.terms ds).map (term n id),terminal))
    (closed : ∀ a ∈ s.terms ds, a.fvb = 0 ∧ a.lbr = 0 ∧ (term n id a).constsResolve env = true)
    (φ : Name → Nat) (result : (level n (s.decodeLevel l)).eval φ = p.resSort.eval φ)
    (nonprop : p.resSort.eval φ ≠ 0) (ps hs : List V) :
    let d := BlockData.ofRun m.M p isorts
    TeleIn (d.w φ) (d.fields φ c k ps hs) := by
  apply smallTele _ tele
  intro t ht ρ
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  obtain ⟨fv,lb,res⟩ := closed a ha
  obtain ⟨fr,leaves⟩ := closedFrame n id 0 a fv lb
  let re : Reindexing := ⟨fun i => i < 0,id,0,fun _ h => h,fun _ _ _ _ h => h⟩
  have hm := (fieldDenotation (familyFieldChecks v providers read a ha) src checks reds mF n ag re φ
    (closedScope _ fv) fr (crestVal ps hs)
    (fun z hz => by have := leaves (.sort .zero) z hz; simp [ConLeche.Expr.fvarLeaves] at this)
    ⟨φ,result ▸ nonprop⟩).2
  change eval m.M φ (crestVal ps hs) ρ (term n id a) ∈ˢ (univ (p.resSort.eval φ) : V)
  rw [eval_congr_M agree _ res,eval_closed fr.2.1 ρ ConLeche.ρ₀,← result]
  exact hm

end VLean.AdmissionSoundness
