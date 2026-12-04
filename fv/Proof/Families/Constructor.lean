import Proof.Families.SingleBlock
import Proof.Families.Opening
import Proof.Families.FieldOpening
import Proof.Families.Occurrence
import Proof.Families.ConstructorResult
import Proof.CoreSoundness.Recursor
import ConLeche.Verify.InstLevels

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness VLean.AdmissionSoundness

theorem familyFormalsDistinct (k : Nat) : (familyFormals k).Nodup := by
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b ne eq
  exact ne (ConLeche.Name.num.inj eq).2

theorem selectedFormals (b : Block) (n : Names) :
    (universes b.numUniverses b.large.toNat).map (level (declarationNames n b.recFormals)) =
      (familyFormals b.numUniverses).map ConLeche.Level.param := by
  have select (ps : List ConLeche.Name) (extra : Bool) :
      let lps := if extra then motiveFormal :: ps else ps
      (universes ps.length extra.toNat).map (level (declarationNames n lps)) =
        ps.map ConLeche.Level.param := by
    dsimp only
    apply List.ext_getElem
    · simp [universes]
    · intro i hi _
      have lt : i < ps.length := by simpa [universes] using hi
      cases extra <;> simp [universes,level,declarationNames,List.getElem?_eq_getElem lt,Nat.add_comm]
  simpa only [familyFormals,List.length_map,List.length_range,Block.recFormals] using
    select (familyFormals b.numUniverses) b.large

theorem translatedShift (b : Block) (n : Names) (index : Nat → Nat) {e t : Expr}
    (sub : LInst e (universes b.numUniverses b.large.toNat) t) :
    term (declarationNames n b.recFormals) index t =
      term (declarationNames n (familyFormals b.numUniverses)) id e := by
  have h := plainView (declarationNames n b.recFormals) index (familyFormals b.numUniverses) _
    (familyFormalsDistinct _) (by simp [universes,familyFormals]) sub
  rw [selectedFormals,ConLeche.Expr.instantiateLevelParams_self] at h
  exact h

private theorem orderedFields {params other fields : List Expr}
    (pre : OrderedBinders (params ++ other))
    (following : LocalsAfter fields (arrayFvb (params ++ other))) :
    OrderedBinders (params ++ fields) := by
  have all := pre.join following
  refine ⟨fun x hx => all.locals x ?_,?_⟩
  · rcases List.mem_append.mp hx with h | h <;> simp [h]
  · have pw := List.pairwise_append.mp (List.map_append ▸ all.increasing)
    rw [List.map_append,List.pairwise_append]
    refine ⟨pre.left.increasing,pw.2.1,?_⟩
    intro x hx y hy
    apply pw.2.2 _ _ _ hy
    simp [hx]

-- The raw constructor rule fixes the published parameter spine, even when
-- the variables used to check its fields have nonconsecutive depths.
theorem constructorOpening {b : Block} {m : Member} {c : Constructor} {ΓF ΓR : Context}
    {params other : List Expr} {motive minor : Expr} {result : Level} {erased : Bool}
    {annotations : Nat → Option Nat}
    (h : PlainConstructor annotations ΓF ΓR b m c params (params ++ other) motive minor result erased)
    (ordered : OrderedBinders (params ++ other)) (n : Names) (inj : Function.Injective n.constant)
    (closed : Closed b.numUniverses c.type) :
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let ns := declarationNames n b.recFormals
    let lps := (familyFormals b.numUniverses).map ConLeche.Level.param
    ∃ B raw fs fd bs index, fs.length = c.numFields ∧
      ConLeche.instPisWith (ConLeche.nestPhs params.length) T = some B ∧
      B.stripPis c.numFields = some (raw,ConLeche.Expr.mkAppN (.const (n.constant m.former.index) lps)
        (ConLeche.nestPhs params.length)) ∧
      (∀ a ∈ raw, a.nestOcc [n.constant m.former.index] 0 0 = false) ∧
      T.stripPis (params.length+c.numFields) = some (bs,ConLeche.Expr.mkAppN
        (.const (n.constant m.former.index) lps) (ConLeche.structPsAt c.numFields params.length)) ∧
      Function.Injective index ∧ FieldOpeningAt ns index params fs fd B ∧
      ∀ a ∈ fd, ∃ l, HasSort ΓF a l ∧ (Zero result ∨ Leq l result) := by
  dsimp only
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let ns := declarationNames n b.recFormals
  let us := (familyFormals b.numUniverses).map ConLeche.Level.param
  obtain ⟨shifted,fs,pd,fd,depth,mt,sorts,sub,opened,lp,lf,following,absent,ls,fields,_⟩ := h.shape
  have fv : T.hasFvar = false := by
    have noVar (e : Expr) (h : e.fvb = 0) : (term (declarationNames n (familyFormals b.numUniverses)) id e).hasFvar = false := by
      induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
    exact noVar _ closed.1
  have bv : T.looseBVarsBounded 0 = true := by
    apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    change (term _ _ _).bvarBound ≤ 0
    rw [boundedTerm,closed.2.1]
    exact Nat.le_refl _
  obtain ⟨B,raw,hp,hr,clear,i,injI,frame⟩ := indexFreeOpening ns params fs pd fd
    (orderedFields ordered following) lp.symm T fv (n.constant m.former.index) us [n.constant m.former.index] (by
      intro index _
      obtain ⟨op,dom⟩ := opened.constructorTelescope ns index
      have tr : term ns index shifted = T := translatedShift b n index sub
      rw [tr] at op dom
      rw [apps,RecursorProof.translateApps] at op
      simp only [term] at op
      change _ = some (ConLeche.Expr.mkAppN (.const _ ((universes _ _).map (level (declarationNames n b.recFormals)))) _) at op
      rw [selectedFormals] at op
      refine ⟨op,dom,?_⟩
      intro a ha
      exact occurrenceAtRoot ns inj index (absent a (List.mem_append_right _ ha)))
  rw [lf] at hr
  obtain ⟨bs,spine⟩ := storedParameterSpine _ _ _ _ fv bv hp hr
  refine ⟨B,raw,fs,fd,bs,i,lf,hp,hr,clear,spine,injI,frame,?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := List.getElem?_of_mem ha
  have lt : k < sorts.length := ls ▸ (List.getElem?_eq_some_iff.mp hk).1
  exact ⟨sorts[k],fields k _ _ hk (List.getElem?_eq_getElem lt)⟩

end VLean.Core.Families
