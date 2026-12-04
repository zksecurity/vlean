import Proof.CoreSoundness.Derivations
import Proof.CoreSoundness.Restriction
import Proof.CoreSoundness.Witness

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core VLean.Inclusion ConLeche.SetTheory

theorem levelNormalization (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : LNorm u v) : (level names u).eval φ = (level names v).eval φ := by
  simpa only [readLevel] using normValue (fun i => φ (names.levelParam i)) h

theorem levelComparison (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : Leq u v) : (level names u).eval φ ≤ (level names v).eval φ := by
  simpa only [readLevel] using leqValue (fun i => φ (names.levelParam i)) h

theorem levelArrayEquality (names : Names) (φ : ConLeche.Name → Nat) (us vs : List Level)
    (h : LevelEqArray us vs) :
    (us.map (level names)).map (ConLeche.Level.eval φ) =
      (vs.map (level names)).map (ConLeche.Level.eval φ) := by
  simpa only [List.map_map, Function.comp_def, readLevel] using arrayValue (fun i => φ (names.levelParam i)) h

theorem soundness (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (r : Reindexing) :
    Claims V source names env m φ r := by
  let w : World := ⟨r.available,r.index,r.depth,r.below,r.ordered⟩
  exact ⟨fun _ _ h _ => redSound m facts r.index r.depth h,
    fun _ _ _ h => eqSem m facts h w,
    fun _ _ h sc => (checkSem m facts h w sc).1,
    fun _ _ h sc => (inferSem m facts h w sc).1⟩

theorem soundnessAtDepth (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (depth : Nat) :
    Claims V source names env m φ
      ⟨fun i => i < depth, id, depth, fun _ h => h, fun _ _ _ _ h => h⟩ := by
  exact soundness V source names env m φ facts _

theorem noUniversalProof (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (facts : EnvironmentAgreement source names env) (e : Expr) (closed : e.lbr = 0)
    (noFree : e.fvb = 0) : ¬Check source e (.pi (.sort .zero) (.bvar 0)) := by
  intro derivation
  let φ : ConLeche.Name → Nat := fun _ => 0
  let tr := term names id e
  have sc : Scoped (fun i => i < 0) e := closedScope e noFree
  have sem := (soundnessAtDepth V source names env m φ facts 0).2.2.1 _ _ derivation sc
  obtain ⟨frame, leaves⟩ := closedFrame names id 0 e noFree closed
  have placed : ConLeche.Sem.FvarsOk m.M φ ConLeche.σ₀ tr := by
    intro l hl
    have := leaves (.sort .zero) l hl
    simp [ConLeche.Expr.fvarLeaves] at this
  have mem := ((sem frame).2.2 ConLeche.σ₀ placed).2.2
  change _ ∈ˢ ConLeche.SetModel.piV (univ 0) (fun x : V => x) at mem
  exact not_mem_empty _ (ConLeche.SetModel.app_mem_piV mem (empty_mem_univ 0))

end VLean.CoreSoundness
