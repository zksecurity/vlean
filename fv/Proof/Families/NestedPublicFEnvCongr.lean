import Spec.Rules.Families.NestedPublicWalkedGenerator
import ConLeche.Verify.EnvBound

/-!
# The generator input reads the stored view only through its lookups

`pubMajors`, `pubFormerTy`, `pubGenWithData` and `classNPcOf` read the indexed view `fe` only through
`fe.find?`. Two views with the same lookups give the same readings, so a concrete witness may evaluate them
on a view whose lookups are a list scan, which a closed evaluation can run, in place of the hashed index
`mkFEnv`, whose lookups hash the names.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicFEnvCongr
open VLean.Core VLean.Core.Families.Nested.PublicCheck

theorem classNPcOf_congr (p : ConLeche.BlockShape) {fe₁ fe₂ : ConLeche.FEnv}
    (h : fe₁.find? = fe₂.find?) : ConLeche.classNPcOf p fe₁ = ConLeche.classNPcOf p fe₂ := by
  funext I
  simp only [ConLeche.classNPcOf, h]

theorem pubOutsideFormer_congr {fe₁ fe₂ : ConLeche.FEnv} (h : fe₁.find? = fe₂.find?) :
    pubOutsideFormer fe₁ = pubOutsideFormer fe₂ := by
  funext I us
  simp only [pubOutsideFormer, h]

theorem pubOutsideIdx_congr {fe₁ fe₂ : ConLeche.FEnv} (h : fe₁.find? = fe₂.find?) :
    pubOutsideIdx fe₁ = pubOutsideIdx fe₂ := by
  funext I us ds
  simp only [pubOutsideIdx, pubOutsideFormer_congr h]

theorem targetCtorsOf_congr {fe₁ fe₂ : ConLeche.FEnv} (h : fe₁.find? = fe₂.find?) :
    ConLeche.targetCtorsOf fe₁ = ConLeche.targetCtorsOf fe₂ := by
  funext I
  simp only [ConLeche.targetCtorsOf, h]

theorem pubMajor_congr {fe₁ fe₂ : ConLeche.FEnv} (h : fe₁.find? = fe₂.find?) :
    pubMajor fe₁ = pubMajor fe₂ := by
  funext p pfvs key
  simp only [pubMajor, targetCtorsOf_congr h, pubOutsideIdx_congr h]

theorem pubMajors_congr {fe₁ fe₂ : ConLeche.FEnv} (h : fe₁.find? = fe₂.find?) :
    pubMajors fe₁ = pubMajors fe₂ := by
  funext p params rd
  simp only [pubMajors, pubMajor_congr h]

theorem pubFormerTy_congr {fe₁ fe₂ : ConLeche.FEnv} (h : fe₁.find? = fe₂.find?) :
    pubFormerTy fe₁ = pubFormerTy fe₂ := by
  funext p M
  simp only [pubFormerTy, pubOutsideFormer_congr h]

theorem pubGenWithData_congr {fe₁ fe₂ : ConLeche.FEnv} (h : fe₁.find? = fe₂.find?) :
    pubGenWithData fe₁ = pubGenWithData fe₂ := by
  funext p params rd data
  simp only [pubGenWithData, pubMajors_congr h, pubFormerTy_congr h]

/-- The view whose lookups scan the constants: no hashed index. -/
def listView (env : ConLeche.Env) : ConLeche.FEnv :=
  ConLeche.FEnv.ofParts env {} {} env.consts {}

theorem listView_find? (env : ConLeche.Env) : (listView env).find? = env.find? := by
  funext n
  have hl : ConLeche.lookupIn {} {} n = none := by
    simp [ConLeche.lookupIn, ConLeche.FBase.find?_empty]
  show ConLeche.findIn {} {} env.consts n = env.consts.find? (·.name == n)
  unfold ConLeche.findIn
  cases hc : env.consts with
  | nil => simp [hl]
  | cons c cs =>
    rcases h : (c :: cs).find? (·.name == n) with _ | ci
    · simp only [h]; exact hl
    · simp only [h]

theorem mkFEnv_listView (env : ConLeche.Env) : (ConLeche.mkFEnv env).find? = (listView env).find? := by
  rw [listView_find?]; exact funext (ConLeche.mkFEnv_find? env)

end VLean.FamilySoundness.NestedPublicFEnvCongr
