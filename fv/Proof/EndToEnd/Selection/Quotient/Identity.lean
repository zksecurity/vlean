import Proof.EndToEnd.Selection.Quotient.Equality
import Proof.TermAdmission.BasisShapes
import Proof.TermAdmission.CoverageTotality

/-! An admitted Eq family is the block of `Equality` at its own slots. The
reserved check fixes the former and the constructor. The family rule then
determines the recursor and its equation, up to the names of the slots, and
those names are injective. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Equality
open Core Core.Admission Core.Families CoreSoundness TermAdmission
open ConLeche (eqName eqReflName)

/-! ### Terms with bounded universe parameters -/

private theorem level_injective {n : Names} {k : Nat}
    (params : ∀ i < k, ∀ j < k, n.levelParam i = n.levelParam j → i = j) :
    ∀ {u v : Level}, lpb u ≤ k → lpb v ≤ k → level n u = level n v → u = v := by
  intro u
  induction u with
  | param i =>
    intro v hu hv same
    cases v <;> simp only [level, ConLeche.Level.param.injEq, reduceCtorEq] at same
    exact congrArg _ (params _ hu _ hv same)
  | zero => intro v _ _ same; cases v <;> simp_all [level]
  | succ u ih =>
    intro v hu hv same
    cases v <;> simp only [level, ConLeche.Level.succ.injEq, reduceCtorEq] at same
    exact congrArg _ (ih hu hv same)
  | max u w ihu ihw | imax u w ihu ihw =>
    intro v hu hv same
    cases v <;> simp only [level, ConLeche.Level.max.injEq, ConLeche.Level.imax.injEq, reduceCtorEq] at same
    simp only [lpb, Nat.max_le] at hu hv
    rw [ihu hu.1 hv.1 same.1, ihw hu.2 hv.2 same.2]

private theorem levels_injective {n : Names} {k : Nat}
    (params : ∀ i < k, ∀ j < k, n.levelParam i = n.levelParam j → i = j) :
    ∀ {us vs : List Level}, us.foldr (fun u b => max (lpb u) b) 0 ≤ k →
      vs.foldr (fun u b => max (lpb u) b) 0 ≤ k → us.map (level n) = vs.map (level n) → us = vs := by
  intro us
  induction us with
  | nil => intro vs _ _ same; cases vs <;> simp_all
  | cons u us ih =>
    intro vs hu hv same
    cases vs with
    | nil => simp at same
    | cons v vs =>
      simp only [List.foldr_cons, Nat.max_le] at hu hv
      simp only [List.map_cons, List.cons.injEq] at same
      rw [level_injective params hu.1 hv.1 same.1, ih hu.2 hv.2 same.2]

private theorem term_injective {n : Names} {k : Nat} (constants : Function.Injective n.constant)
    (params : ∀ i < k, ∀ j < k, n.levelParam i = n.levelParam j → i = j) :
    ∀ {a b : Expr}, exprLpb a ≤ k → exprLpb b ≤ k → term n id a = term n id b → a = b := by
  intro a
  induction a with
  | const c us =>
    intro b ha hb same
    cases b <;> simp only [term, ConLeche.Expr.const.injEq, reduceCtorEq] at same
    rw [constants same.1, levels_injective params ha hb same.2]
  | sort u =>
    intro b ha hb same
    cases b <;> simp only [term, ConLeche.Expr.sort.injEq, reduceCtorEq] at same
    rw [level_injective params ha hb same]
  | proj c i e ih =>
    intro b ha hb same
    cases b <;> simp only [term, ConLeche.Expr.proj.injEq, reduceCtorEq] at same
    simp only [exprLpb] at ha hb
    rw [constants same.1, same.2.1, ih ha hb same.2.2]
  | fvar i t ih =>
    intro b ha hb same
    cases b <;> simp only [term, id_eq, ConLeche.Expr.fvar.injEq, reduceCtorEq] at same
    simp only [exprLpb] at ha hb
    rw [same.1, ih ha hb same.2]
  | bvar | natLit | strLit =>
    intro b _ _ same
    cases b <;> simp_all [term]
  | app x y ihx ihy | lam x y ihx ihy | pi x y ihx ihy =>
    intro b ha hb same
    cases b <;> simp only [term, ConLeche.Expr.app.injEq, ConLeche.Expr.lam.injEq,
      ConLeche.Expr.forallE.injEq, reduceCtorEq] at same
    simp only [exprLpb, Nat.max_le] at ha hb
    rw [ihx ha.1 hb.1 same.1, ihy ha.2 hb.2 same.2]
  | letE x y z ihx ihy ihz =>
    intro b ha hb same
    cases b <;> simp only [term, ConLeche.Expr.letE.injEq, reduceCtorEq] at same
    simp only [exprLpb, Nat.max_le] at ha hb
    rw [ihx ha.1 hb.1 same.1, ihy ha.2.1 hb.2.1 same.2.1, ihz ha.2.2 hb.2.2 same.2.2]

private theorem formals_injective {n : Names} {ps : List ConLeche.Name} (distinct : ps.Nodup) :
    ∀ i < ps.length, ∀ j < ps.length,
      (declarationNames n ps).levelParam i = (declarationNames n ps).levelParam j → i = j := by
  intro i hi j hj same
  change ps[i]?.getD .anonymous = ps[j]?.getD .anonymous at same
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] at same
  exact distinct.getElem_inj.mp same

/-! ### The terms of the block under the names of a history -/

section Translated
open Example.Equality (names)
variable [s : Slots] {n : Names}

private theorem ctor_translated (former : n.constant s.former = eqName) :
    term (declarationNames n (familyFormals 1)) id constructorType =
      term (declarationNames names (familyFormals 1)) id Example.Equality.constructorType := by
  simp only [constructorType, apps, List.foldl, term, declarationNames, former]
  rfl

private theorem recursor_translated (former : n.constant s.former = eqName)
    (ctor : n.constant s.ctor = eqReflName) :
    term (declarationNames n (motiveFormal :: familyFormals 1)) id recursorType =
      term (declarationNames names (motiveFormal :: familyFormals 1)) id Example.Equality.recursorType := by
  simp only [recursorType, boundMotive, boundMinor, familyHead, reflHead, apps, List.foldl, term,
    declarationNames, former, ctor]
  rfl

private theorem rhs_translated (former : n.constant s.former = eqName)
    (ctor : n.constant s.ctor = eqReflName) :
    term (declarationNames n (motiveFormal :: familyFormals 1)) id rhs =
      term (declarationNames names (motiveFormal :: familyFormals 1)) id Example.Equality.rhs := by
  simp only [rhs, boundMotive, boundMinor, familyHead, reflHead, apps, List.foldl, term,
    declarationNames, former, ctor]
  rfl

end Translated

/-! ### The block -/

variable {prior : List Declaration} {before after : Context} {b : Block} {m : Member}

/-- The Eq family of a history is the block at its slots. -/
theorem block_of_step {name : Nat → ConLeche.Name} (injective : Function.Injective name)
    (pinned : ∀ i n, canonical prior i = some n → name i = n)
    (names : ∀ e ∈ b.entries, name e.constant.index = e.constant.name)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) before b after)
    (nonempty : m ∈ b.members) (equality : m.former.name = eqName)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ s : Slots, s.former = m.former.index ∧ b = block (s := s) := by
  have several : 2 ≤ b.members.length → False := ReservedEquality.blockMatchNotSeveral matched
  have one : b.members = [m] := by
    cases members : b.members with
    | nil => rw [members] at nonempty; contradiction
    | cons x xs =>
      cases xs with
      | nil => rw [members] at nonempty; rw [List.mem_singleton.mp nonempty]
      | cons y ys => exact (several (by rw [members]; simp)).elim
  have noRec := CoverageTotality.eq_nonrecursive step one equality matched
  let n : Names := ⟨name, .num .anonymous⟩
  have types : ∀ e ∈ b.entries, Closed e.universes e.constant.type := by cases step <;> assumption
  obtain ⟨c, aligned⟩ := ReservedEquality.alignFromMatch (n := n) one equality matched
    (fun i k hit _ => pinned i k hit) names types
  have code := ReservedEquality.recursorSyntax step noRec aligned
    (fun _ _ h => ReservedEquality.annotationsAligned (fun i k hit _ => pinned i k hit) h)
  cases step with
  | empty m' family | direct m' family | directRecursive m' family =>
    have none := family.noParams
    have two := aligned.params
    omega
  | recursive _ family => exact Bool.noConfusion (noRec.symm.trans family.recursive)
  | «mutual» _ family => exact (several family.several).elim
  | nonrecursive m' family distinct unique recName types bodies =>
    obtain rfl : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    obtain ⟨frame⟩ := family.frame
    have recMem := recEntry one
    have ctorMem : (⟨c.toConstant, .ctor 0 0, b.numUniverses⟩ : Entry) ∈ b.entries := by
      rw [entriesSingle one, memberEntries, aligned.ctors]; simp
    have recNamed : m'.recursor.name = eqName.str "rec" := by rw [recName, equality]
    have ctorNamed : c.name = eqReflName := (names _ ctorMem).symm.trans aligned.ctorName
    obtain ⟨fields, indices, large, _, _, record⟩ := SmallBasis.eqRecords family
      ((names _ recMem).trans recNamed) aligned code frame
    have isK : m'.isK = true := congrArg
      (fun ci : ConLeche.ConstantInfo => match ci with | .recInfo _ _ _ k _ => k | _ => false) record
    have formals : b.recFormals = motiveFormal :: familyFormals 1 := by
      simp [Block.recFormals, large, aligned.universes]
    have slots : [m'.former.index, c.index, m'.recursor.index].Nodup := by
      simpa [entriesSingle one, memberEntries, aligned.ctors] using distinct
    let s : Slots := ⟨m'.former.index, c.index, m'.recursor.index, slots⟩
    have formerIs : name s.former = eqName := aligned.formerName
    have ctorIs : name s.ctor = eqReflName := aligned.ctorName
    have small := formals_injective (n := n) (ps := familyFormals 1) (by decide)
    have big := formals_injective (n := n) (ps := motiveFormal :: familyFormals 1) (by decide)
    have arity {t : Constant} {p : Position} (mem : (⟨t, p, b.numUniverses⟩ : Entry) ∈ b.entries) :
        exprLpb t.type ≤ 1 := aligned.universes ▸ (types _ mem).2.2
    have formerType : m'.former.type = Equality.formerType := by
      refine term_injective injective small (arity (formerEntry one))
        (by decide) ?_
      have same := aligned.formerType
      rw [aligned.universes] at same
      exact same
    have ctorType : c.type = constructorType (s := s) := by
      refine term_injective injective small (arity ctorMem)
        (Nat.le_of_ble_eq_true rfl) ?_
      have same := aligned.ctorType
      rw [aligned.universes] at same
      exact Eq.trans same (ctor_translated formerIs).symm
    have recType : m'.recursor.type = recursorType (s := s) := by
      refine term_injective injective big
        (by have := (types _ recMem).2.2; rw [aligned.universes, large] at this; exact this)
        (Nat.le_of_ble_eq_true rfl) ?_
      have same := code.1
      rw [formals] at same
      exact Eq.trans same (recursor_translated formerIs ctorIs).symm
    have rhsIs : c.rhs = Equality.rhs (s := s) := by
      have closed := bodies c (aligned.ctors ▸ List.mem_singleton_self _)
      refine term_injective injective big
        (by have := closed.2.2; rw [aligned.universes, large] at this; exact this)
        (Nat.le_of_ble_eq_true rfl) ?_
      have same := code.2
      rw [aligned.ctors, List.map_singleton] at same
      have same := congrArg ConLeche.RecRule.rhs (List.singleton_inj.mp same)
      change term (declarationNames n b.recFormals) id c.rhs = _ at same
      rw [formals] at same
      exact Eq.trans same (rhs_translated formerIs ctorIs).symm
    refine ⟨s, rfl, ?_⟩
    obtain ⟨numUniverses, numParams, members, recursive, isLarge⟩ := b
    obtain ⟨⟨former, formerName, _⟩, numIndices, ctors, ⟨recursor, recursorName, _⟩, k⟩ := m'
    obtain ⟨⟨ctor, ctorName, _⟩, numFields, _⟩ := c
    have ctorsAre := aligned.ctors
    have universesAre := aligned.universes
    have paramsAre := aligned.params
    dsimp only at *
    subst_vars
    rw [ctorType, recType, rhsIs]
    rfl

end VLean.EndToEnd.Selection.Equality
