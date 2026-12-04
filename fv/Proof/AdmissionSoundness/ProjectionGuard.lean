import Proof.AdmissionSoundness.ProjectionTable
import ConLeche.Model.Inductives.BlockTables
import ConLeche.Model.Inductives.BlockPush

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name Level Expr Env ConstantVal IndCaps ProjTable)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- At a Prop use, the projection guard only places the selected and dependent
-- fields in Prop. Preceding data fields can keep arbitrary values.
theorem guardedFieldPoint {M : Name → List Nat → V} {φ : Name → Nat} (F : StructFam V)
    {t : ProjTable} {cv : ConstantVal} {i : Nat} {us : List ConLeche.Level}
    (params : F.nP = t.numParams) (fields : F.nF = t.numFields)
    (hi : i < t.numFields) (levels : cv.levelParams = t.levelParams)
    (strip : (cv.type.stripPis (t.numParams + t.numFields)).isSome = true)
    (tele : CtorTele F M φ (cv.type.instantiateLevelParams t.levelParams us))
    (wd : WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (cv.type.instantiateLevelParams t.levelParams us))
    (rows : RowsAt M φ (t.entry i) us cv 0) {ts fs : List V}
    (hp : FitsS F.pars ts) (hf : FitsS (F.fields ts) fs) {j : Nat} (hj : j ≤ i)
    (used : j = i ∨ ConLeche.structUsedLater cv.type t.numParams j = true) :
    fs.getD j pt = pt := by
  have hnp : ts.length = t.numParams := hp.length_eq.trans params
  have hnf : fs.length = t.numFields := hf.length_eq.trans fields
  have fit := (tele (ts ++ fs) (by simp [hnp,hnf,params,fields])).mpr (by
    rw [List.take_left' hp.length_eq, List.drop_left' hp.length_eq]; exact ⟨hp,hf⟩)
  rw [List.length_append,hnp,hnf] at fit
  have sc (n : Nat) (le : n ≤ t.numParams + t.numFields) :
      ((cv.type.instantiateLevelParams t.levelParams us).stripPis n).isSome = true :=
    ConLeche.Expr.stripPis_instantiateLevelParams_isSome _ _ _ (Rules.stripPis_mono strip le)
  have read := rows (by rw [levels]; exact sc _ (show t.numParams + i + 1 ≤ _ by omega))
  rw [levels] at read
  have fit' := fit
  rw [show t.numParams+t.numFields = (t.numParams+j) + (t.numFields-j) by omega,
    ← List.take_append_drop (t.numParams+j) (ts ++ fs)] at fit'
  obtain ⟨pre,_⟩ := (fitsS_evalTele_add _ _ (sc (t.numParams+j) (by omega))
    (by simp [hnp,hnf]; omega)).mp fit'
  have prop := read j hj used _ pre
  rw [univ_zero (V := V)] at prop
  have mem := (evalTele_fit_dom _ wd fit (t.numParams+j) (by omega)).2
  have point := eq_pt_of_mem_univZero prop mem
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hnp,
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by omega)] at point
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
  exact point

-- At a zero-valued instance of a level-polymorphic structure, the result
-- comparison on its fields still applies when another assignment is nonzero.
-- For an always-Prop structure the use-site guard gives RowsAt instead.
theorem projectionAtZero {E : Env} {M : Name → List Nat → V} {φ : Name → Nat}
    (F : StructFam V) {t : ProjTable} {former cv : ConstantVal} {caps : IndCaps} {i : Nat} {us : List ConLeche.Level}
    (hit : E.find? t.structName = some (.indInfo former caps))
    (levels : cv.levelParams = t.levelParams)
    (params : F.nP = t.numParams) (fields : F.nF = t.numFields) (hi : i < t.numFields)
    (strip : (cv.type.stripPis (t.numParams + t.numFields)).isSome = true)
    (bodies : ConLeche.structProjBodies t.structName t.numParams t.numFields cv.type = some t.bodies)
    (closed : cv.type.looseBVarsBounded 0 = true)
    (tele : CtorTele F M φ (cv.type.instantiateLevelParams t.levelParams us))
    (wd : WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (cv.type.instantiateLevelParams t.levelParams us))
    (syntactic : ∀ u, ConLeche.formerResSort former.type = some u → u.isAlwaysZero = false →
      ∀ ts, FitsS F.pars ts → TeleIn 0 (F.fields ts))
    (tower : ∀ ts, FitsS F.pars ts →
      TowerPath (caps.nparams + caps.nIdx) (evalS M φ (former.type.instantiateLevelParams former.levelParams us)) 0)
    (guard : TowerGuardAt E M φ (t.entry i) us cv)
    (ts fs : List V) (hp : FitsS F.pars ts) (hf : FitsS (F.fields ts) fs) :
    let b := (t.entry i).body.instantiateLevelParams t.levelParams us
    WellDenotedTy M φ ConLeche.σ₀ (pushList (ts ++ [pt]) ConLeche.ρ₀) b ∧
      (pt : V) ∈ˢ eval M φ ConLeche.σ₀ (pushList (ts ++ [pt]) ConLeche.ρ₀) b := by
  change _ ∧ _
  rw [show (t.entry i).body = t.bodies.toList.getD i default from array_getD_toList _ _ _]
  refine structEntry_hzero F (params ▸ fields ▸ bodies) closed (params ▸ fields ▸ strip) tele wd (fields ▸ hi)
    ts fs hp hf fun j hj used => ?_
  have hrows (r : RowsAt M φ (t.entry i) us cv 0) :=
    guardedFieldPoint F params fields hi levels strip tele wd r hp hf hj (params ▸ used)
  rcases guard with ⟨ft,fc,u,hf',hs,hn⟩ | r | ⟨ft,fc,n,hf',ht,cond⟩
  · change E.find? t.structName = _ at hf'
    rw [hit] at hf'
    obtain ⟨rfl,rfl⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj hf')
    have len : fs.length = t.numFields := hf.length_eq.trans fields
    exact FitsS.getD_pt_of_teleIn0 (syntactic u hs hn _ hp) hf j (by omega)
  · exact hrows r
  · change E.find? t.structName = _ at hf'
    rw [hit] at hf'
    obtain ⟨rfl,rfl⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj hf')
    obtain rfl := (tower ts hp).eq_zero ht
    exact hrows (cond.resolve_left (by simp))

end VLean.AdmissionSoundness
