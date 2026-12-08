import Proof.TermAdmission.SmallBasis
import Proof.TermAdmission.EqualityReuse
import Proof.Families.IndexedAgreements

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families CoreSoundness
open Core.Families.Example

/-- Read a terminal sort through a raw translated telescope. -/
theorem terminalSort {n : Names} {e : Expr} {v : ConLeche.Level}
    (h : (term n id e).piResult = .sort v) :
    ∃ k u, PiTail e k (.sort u) ∧ level n u = v := by
  induction e with
  | pi a b _ ih =>
    obtain ⟨k,u,tail,lv⟩ := ih h
    exact ⟨k+1,u,.pi_tail_step _ _ _ _ tail,lv⟩
  | sort u => exact ⟨0,u,.pi_tail_nil _,ConLeche.Expr.sort.inj h⟩
  | _ => all_goals contradiction

theorem shiftTerminal {e out : Expr} {k : Nat} {u : Level} {ls : List Level}
    (h : PiTail e k (.sort u)) (shift : LInst e ls out) :
    ∃ v, PiTail out k (.sort v) ∧ LInstL u ls v := by
  generalize heq : Expr.sort u = last at h
  induction h generalizing out with
  | pi_tail_nil =>
    cases heq
    cases shift with
    | linst_skip _ _ _ h => exact ⟨u,.pi_tail_nil _,.linstl_skip _ _ h⟩
    | linst_sort _ v _ _ hs => exact ⟨v,.pi_tail_nil _,hs⟩
  | pi_tail_step a b _ j tail ih =>
    cases shift with
    | linst_skip _ _ closed h =>
      have fb : b.fvb = 0 := (Nat.max_eq_zero_iff.mp closed).2
      have lb : exprLpb b = 0 := (Nat.max_eq_zero_iff.mp h).2
      obtain ⟨v,t,l⟩ := ih (.linst_skip b ls fb lb) heq
      exact ⟨v,.pi_tail_step _ _ _ _ t,l⟩
    | linst_pi _ _ _ _ _ _ _ hs =>
      obtain ⟨v,t,l⟩ := ih hs heq
      exact ⟨v,.pi_tail_step _ _ _ _ t,l⟩

private theorem isZeroOfOnes {l : Level} (h : value (fun _ => 1) l = 0) : l.isZero = true := by
  induction l <;> simp_all [value,Level.isZero]

private theorem zeroBlockLevel {l : Level} (h : BlockLevel .zero l) : l.isZero = true := by
  rcases h with rfl | ⟨_,h₁,h₂⟩
  · rfl
  · exact isZeroOfOnes ((normValue _ h₂).trans (normValue _ h₁).symm)

theorem constantValEq {a b : ConLeche.ConstantVal} (name : a.name = b.name)
    (params : a.levelParams = b.levelParams) (ty : a.type = b.type) : a = b := by
  cases a; cases b; simp_all

/-- Full pin records, including counts, flags and the stored firing rule. -/
theorem eqRecords {b : Block} {m : Member} {c : Constructor} {roles ann Γ n}
    (family : IndexedMember roles ann Γ b m) (name : n.constant m.recursor.index = ConLeche.eqName.str "rec")
    (align : ReservedEquality.AlignedIdentity b m c n)
    (code : ReservedEquality.RecursorSyntax b m n)
    (o : IndexedFrame roles ann Γ b m) :
    c.numFields = 0 ∧ m.numIndices = 1 ∧ b.large = true ∧
    o.formerInfo n = ConLeche.eqI.atLps (familyFormals 1) ∧
    ConLeche.ConstantInfo.ctorInfo (c.translate n (familyFormals b.numUniverses)) b.numParams c.numFields
      (n.constant m.former.index) = ConLeche.eqReflA.atLps (familyFormals 1) ∧
    indexedRecursorInfo b m n = ConLeche.eqRecA.atLps (motiveFormal :: familyFormals 1) := by
  have rule := code.2
  rw [align.ctors,List.map_singleton] at rule
  have field := congrArg ConLeche.RecRule.nfields (List.singleton_inj.mp rule)
  change c.numFields = 0 at field
  have large := family.singletonNullaryLarge align.ctors field
  have spin : (term (declarationNames n (familyFormals b.numUniverses)) id m.former.type).piResult = .sort .zero := by
    change (m.former.translate n (familyFormals b.numUniverses)).type.piResult = _
    rw [align.formerType]; rfl
  obtain ⟨k,u,tail,lv⟩ := terminalSort spin
  have uz : u = .zero := by cases u <;> simp_all [level]
  subst u
  have count := (namedPiCount_of tail rfl (declarationNames n (familyFormals b.numUniverses)))
  change namedPiCount (m.former.translate n (familyFormals b.numUniverses)).type = _ at count
  rw [align.formerType] at count
  change 3 = k at count
  have idx : m.numIndices = 1 := by
    have hb := family.binderCount tail
    rw [align.params] at hb; omega
  obtain ⟨v,shift,iv⟩ := shiftTerminal tail o.former.shift
  have vz : v = .zero := by cases iv <;> rfl
  subst v
  have result := (o.former.telescope.sortSpine shift o.former.resultSort).2
  have zero : o.blockLevel.isZero = true := zeroBlockLevel (result.symm ▸ o.former.sameLevel)
  have K : m.isK = true := by rw [o.eliminates.isK,zero,align.ctors]; simp [field]
  have rpCount : b.recPrefix = 4 := by
    simp [Block.recPrefix, Block.constructors, align.params, align.members, align.ctors, List.zipIdx]
  have F : m.former.translate n (familyFormals b.numUniverses) =
      Equality.member.former.translate Equality.names (familyFormals 1) := by
    exact constantValEq align.formerName (congrArg familyFormals align.universes) align.formerType
  have C : c.translate n (familyFormals b.numUniverses) =
      Equality.constructor.translate Equality.names (familyFormals 1) := by
    exact constantValEq align.ctorName (congrArg familyFormals align.universes) align.ctorType
  have recs : b.recFormals = Equality.block.recFormals := by simp [Block.recFormals,large,align.universes]; rfl
  have R : m.recursor.translate n b.recFormals =
      Equality.member.recursor.translate Equality.names Equality.block.recFormals := by
    exact constantValEq name recs code.1
  refine ⟨field,idx,large,?_,?_,?_⟩
  · unfold IndexedFrame.formerInfo IndexedFrame.shape singleBlock ConLeche.blockCapsAt ConLeche.BlockShape.memberNames
    simp only [idx,align.ctors,List.map_singleton,List.getD_cons_zero]
    rw [F,C,align.params]
    rfl
  · rw [C,align.params,field,align.formerName]; rfl
  · rw [indexedRecursorInfo,R,rpCount,idx,K,code.2]; rfl

end VLean.TermAdmission.SmallBasis
