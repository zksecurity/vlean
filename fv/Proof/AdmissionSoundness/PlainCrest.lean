import Proof.AdmissionSoundness.FieldOccurrence
import ConLeche.Model.Inductives.BlockRun
import ConLeche.Model.Inductives.StructBody

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem

-- With zero parameters, only a bare member constant can be replaced.
private theorem replaceClear (n : Name) (us : List ConLeche.Level) (e : ConLeche.Expr)
    (clear : e.nestOcc [n] 0 0 = false) :
    e.replaceApps (ConLeche.nestCanonSub [n] us 0) 0 0 = e := by
  induction e <;> simp_all [ConLeche.Expr.nestOcc,ConLeche.Expr.replaceApps,
    ConLeche.Expr.appHole?,ConLeche.Expr.phApp?,ConLeche.Expr.nestCanonSub_eq]

-- The root field test is enough for the canonical abstraction in this
-- parameter-free case. The constructor result becomes the first hole.
private theorem replaceFields {n : Name} {us : List ConLeche.Level} {e : ConLeche.Expr} {k : Nat} {ds : List ConLeche.Expr}
    (raw : e.stripPis k = some (ds,.const n us)) (clear : ∀ a ∈ ds, a.nestOcc [n] 0 0 = false) :
    let a := e.replaceApps (ConLeche.nestCanonSub [n] us 0) 0 0
    a.stripPis k = some (ds,.fvar 0 (.sort .zero)) ∧ a.nestOcc [n] 0 0 = false := by
  induction k generalizing e ds with
  | zero =>
    simp only [ConLeche.Expr.stripPis,Option.some.injEq,Prod.mk.injEq] at raw
    obtain ⟨rfl,rfl⟩ := raw
    simp [ConLeche.Expr.replaceApps,ConLeche.Expr.appHole?,ConLeche.Expr.phApp?,
      ConLeche.Expr.nestCanonSub_eq,ConLeche.Expr.stripPis,ConLeche.Expr.nestOcc]
  | succ k ih =>
    cases e <;> try contradiction
    case forallE d b =>
      simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at raw
      obtain ⟨⟨tail,rest⟩,ht,h⟩ := raw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have ⟨st,absent⟩ := ih ht (fun x hx => clear _ (List.mem_cons_of_mem _ hx))
      have hd := clear _ List.mem_cons_self
      simp only [ConLeche.Expr.replaceApps,replaceClear n us d hd,ConLeche.Expr.stripPis,
        st,Option.map_some,ConLeche.Expr.nestOcc,hd,absent]
      exact ⟨trivial,rfl⟩

theorem plainCrest {p : ConLeche.BlockShape} {n : Name} (members : p.memberNames = [n])
    (params : p.nP = 0) (c j : Nat) {ds : List ConLeche.Expr}
    (raw : (blkCtor p c j).1.type.stripPis (blkCtor p c j).2 =
      some (ds,.const n (p.lps.map .param))) (clear : ∀ a ∈ ds, a.nestOcc [n] 0 0 = false) :
    ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type =
      some (blkCrest p c j) ∧
    (blkCrest p c j).stripPis (blkCtor p c j).2 = some (ds,.fvar 0 (.sort .zero)) ∧
    (blkCrest p c j).nestOcc [n] 0 0 = false ∧ blkIdxArgs p c j = [] := by
  have ⟨st,absent⟩ := replaceFields raw clear
  have eq : blkCrest p c j = (blkCtor p c j).1.type.replaceApps
      (ConLeche.nestCanonSub [n] (p.lps.map .param) 0) 0 0 := by
    rw [blkCrest,members,params]
    rfl
  refine ⟨by rw [eq,members,params]; rfl,eq ▸ st,eq ▸ absent,?_⟩
  rw [blkIdxArgs,eq,← stripPis_snd_eq_piBody _ st]
  rfl

end VLean.AdmissionSoundness
