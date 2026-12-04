import Proof.BatchBoundary.PointTyping
import Proof.BatchBoundary.PointPublications

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V] {name : Value → ConLeche.Name}
    {a : Value → List Nat → V} {E F : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    {d d' : PointEntry}

theorem pointEntryReuse (prior : d'.Installed V name a E M) (same : d.address = d'.address) :
    d.Installed V name a E M := by
  obtain ⟨hit,res,values⟩ := prior
  obtain ⟨hk, recEq, bod⟩ := samePointRecord name d.admission d'.admission d.ordinary d'.ordinary same
  have ps : formals d.store d.slot = formals d'.store d'.slot := by
    have eq := congrArg (fun c : ConLeche.ConstantInfo => c.toConstantVal.levelParams) recEq
    simpa only [batchRecordVal] using eq
  refine ⟨same ▸ recEq ▸ hit,?_,?_⟩
  · intro kind
    exact (bod kind) ▸ res (hk ▸ kind)
  · intro vs
    rw [same,values,hk,ps]
    by_cases h : (d'.store.slot d'.slot).kind = 0
    · simp [h]
    by_cases thm : (d'.store.slot d'.slot).kind = 2
    · simp [thm]
    have ord := d'.ordinary
    let v := (d'.store.slot d'.slot).kind
    have k : v.val = 1 ∨ v.val = 3 := by
      change v.val ≤ 3 at ord
      have nzero : v.val ≠ 0 := fun eq => h (Fin.ext eq)
      have ntwo : v.val ≠ 2 := fun eq => thm (Fin.ext eq)
      omega
    have body : (d.store.slot d.slot).kind = 1 ∨ (d.store.slot d.slot).kind = 3 :=
      (k.imp (fun e => hk.trans (Fin.ext e)) (fun e => hk.trans (Fin.ext e)))
    rw [bod body]

theorem pointEntryGrow (stored : d.Installed V name a E M) (agree : AgreeOn E M M')
    (old : ∀ n, (E.find? n).isSome = true → F.find? n = E.find? n)
    (resolve : ∀ t : ConLeche.Expr, t.constsResolve E = true → t.constsResolve F = true) :
    d.Installed V name a F M' := by
  obtain ⟨hit,res,values⟩ := stored
  have existsName : (E.find? (name d.address)).isSome = true := by rw [hit]; rfl
  refine ⟨(old _ existsName).trans hit,fun k => resolve _ (res k),?_⟩
  intro vs
  rw [← agree _ existsName,values]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  apply eval_congr_M agree _ (res ?_)
  have ord := d.ordinary
  have ex₀ : (d.store.slot d.slot).kind.val ≠ 0 := fun eq => ‹(d.store.slot d.slot).kind ≠ 0› (Fin.ext eq)
  have ex₂ : (d.store.slot d.slot).kind.val ≠ 2 := fun eq => ‹(d.store.slot d.slot).kind ≠ 2› (Fin.ext eq)
  exact (show (d.store.slot d.slot).kind.val = 1 ∨ (d.store.slot d.slot).kind.val = 3 by omega).imp
    (fun h => Fin.ext h) (fun h => Fin.ext h)

theorem installedMember (m : EnvModel V E) (stored : d.Installed V name a E m.M)
    (vs : List Nat) (len : vs.length = (formals d.store d.slot).length) :
    m.M (name d.address) vs ∈ˢ evalS m.M (ConLeche.Level.assign (formals d.store d.slot) vs)
      (batchTemplate d.store name d.slot (d.store.slot d.slot).ty) := by
  have form := m.const_ty _ _ stored.1 vs
  simp only [batchRecordVal] at form
  exact (form len).2

end VLean.AdmissionSoundness
