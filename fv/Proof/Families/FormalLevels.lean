import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Inductives.BlockRun

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem

-- Interpret the former at its own universe arguments. A reduced telescope
-- can be presented in the recursor's larger list of universe parameters.
def formalLevel (ps : List Name) : ConLeche.Level → ConLeche.Level
  | .zero => .zero
  | .succ u => .succ (formalLevel ps u)
  | .max u v => .max (formalLevel ps u) (formalLevel ps v)
  | .imax u v => .imax (formalLevel ps u) (formalLevel ps v)
  | .param n => if n ∈ ps then .param n else .zero

def formalTerm (ps : List Name) : ConLeche.Expr → ConLeche.Expr
  | .bvar i => .bvar i
  | .fvar i t => .fvar i (formalTerm ps t)
  | .sort u => .sort (formalLevel ps u)
  | .const c us => .const c (us.map (formalLevel ps))
  | .app f a => .app (formalTerm ps f) (formalTerm ps a)
  | .lam a b => .lam (formalTerm ps a) (formalTerm ps b)
  | .forallE a b => .forallE (formalTerm ps a) (formalTerm ps b)
  | .letE t a b => .letE (formalTerm ps t) (formalTerm ps a) (formalTerm ps b)
  | .lit l => .lit l
  | .proj c i t => .proj c i (formalTerm ps t)

theorem formalLevel_eval (ps : List Name) (φ : Name → Nat) (u : ConLeche.Level) :
    (formalLevel ps u).eval φ = u.eval (restrictLv ps φ) := by
  induction u <;> simp_all [formalLevel,ConLeche.Level.eval,restrictLv]
  split <;> rfl

theorem formalLevel_defined (ps : List Name) (u : ConLeche.Level) : (formalLevel ps u).allParamsDefined ps = true := by
  induction u <;> simp_all [formalLevel,ConLeche.Level.allParamsDefined]
  split <;> simp_all [ConLeche.Level.allParamsDefined]

theorem formalTerm_defined (ps : List Name) (t : ConLeche.Expr) :
    (formalTerm ps t).allLevelParamsDefined ps = true := by
  induction t <;> simp_all [formalTerm,ConLeche.Expr.allLevelParamsDefined,formalLevel_defined]

theorem formalTerm_id (ps : List Name) (t : ConLeche.Expr) (defined : t.allLevelParamsDefined ps = true) :
    formalTerm ps t = t := by
  have levelId (u : ConLeche.Level) (h : u.allParamsDefined ps = true) : formalLevel ps u = u := by
    induction u <;> simp_all [formalLevel,ConLeche.Level.allParamsDefined]
  induction t <;> simp_all [formalTerm,ConLeche.Expr.allLevelParamsDefined,levelId,Bool.and_eq_true]
  case const name us => exact List.map_congr_left (fun u hu => levelId _ (defined u hu)) |>.trans (List.map_id _)

section
variable {V : Type _} [ConLeche.SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

theorem formalTerm_eval (ps : List Name) (t : ConLeche.Expr) (ρ : Nat → V) :
    eval M φ σ ρ (formalTerm ps t) = eval M (restrictLv ps φ) σ ρ t := by
  induction t generalizing ρ with
  | bvar | fvar => rfl
  | lit l => cases l <;> rfl
  | const => simp only [formalTerm,eval_const,List.map_map]; congr 1; apply List.map_congr_left; exact fun _ _ => formalLevel_eval ..
  | sort => simp [formalTerm,formalLevel_eval]
  | app _ _ ihf iha => simp only [formalTerm,eval_app,ihf,iha]
  | forallE _ _ iha ihb => simp only [formalTerm,eval_forallE,iha,ihb]
  | lam _ _ iha ihb => simp only [formalTerm,eval_lam,iha,ihb]
  | letE _ _ _ _ iha ihb => simp only [formalTerm,eval_letE,iha,ihb]
  | proj _ _ _ ih => simp only [formalTerm,eval_proj,ih]

theorem formalTerm_tele (ps : List Name) (k : Nat) (t : ConLeche.Expr) (ρ : Nat → V) :
    evalTele M φ σ k ρ (formalTerm ps t) = evalTele M (restrictLv ps φ) σ k ρ t := by
  induction k generalizing t ρ with
  | zero => rfl
  | succ k ih =>
    have dummy := ih (.bvar 0) ρ
    change evalTele M φ σ k ρ (.bvar 0) = _ at dummy
    cases t <;> simp only [formalTerm,evalTele,formalTerm_eval,ih,dummy]
end

theorem formalTerm_spine {t : ConLeche.Expr} {ds : List ConLeche.Expr} {k : Nat} {u : ConLeche.Level}
    (st : t.stripPis k = some (ds,.sort u)) (ps : List Name) :
    (formalTerm ps t).stripPis k = some (ds.map (formalTerm ps),.sort (formalLevel ps u)) := by
  induction k generalizing t ds with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj st)
    rfl
  | succ k ih =>
    cases t <;> try contradiction
    case forallE a body =>
      obtain ⟨⟨xs,z⟩,h,r⟩ := Option.map_eq_some_iff.mp st
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
      simp only [formalTerm,ConLeche.Expr.stripPis,ih h,List.map_cons]; rfl

end VLean.Core.Families
