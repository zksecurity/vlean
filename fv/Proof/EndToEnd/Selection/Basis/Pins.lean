import Proof.EndToEnd.Readback.Match.Point.Encoded
import Proof.EndToEnd.Encoder.Declaration

/-! The basis blocks that a resolved claim can declare.

The consumer accepts a context declaration only if `ConLeche.basisNamesOk`
holds. A declaration that owns the name of `Nat` or `Eq` is then the pinned
block with other level parameters. The numbers of parameters and the
capabilities of the formers are not part of that check. `inspectBlock` fixes
them. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Basis
open Encoder
open ConLeche (eqName eqReflName natName natZeroName natSuccName ConstantInfo ConstantVal)
open private declNames resolveClaim checkDeclaration from Proof.EndToEnd.Encoder
open private piArity rawRecursor recursiveDomain from Proof.EndToEnd.Encoder.Declaration
open private forM_eq_some from Proof.EndToEnd.Context

/-- The pinned `Nat` block with another name for the level of its motive. -/
def natCopy (u : ConLeche.Name) : List ConstantInfo :=
  [ConLeche.natA, ConLeche.natZeroA, ConLeche.natSuccA, ConLeche.natRecA.atLps [u]]

def natShape (u : ConLeche.Name) : BlockShape where
  params := 0
  formers := [⟨0, 0, 0, ConLeche.natA⟩]
  constructors := [[⟨1, 0, 0, ConLeche.natZeroA⟩, ⟨1, 0, 1, ConLeche.natSuccA⟩]]
  recursors := [⟨2, 0, 0, ConLeche.natRecA.atLps [u]⟩]
  minors := 2
  isRec := true

/-- The pinned `Eq` block with other names for its level `u` and for the level
`v` of its motive. -/
def eqCopy (v u : ConLeche.Name) : List ConstantInfo :=
  [ConLeche.eqA.atLps [u], ConLeche.eqReflA.atLps [u], ConLeche.eqRecA.atLps [v, u]]

def eqShape (v u : ConLeche.Name) : BlockShape where
  params := 2
  formers := [⟨0, 0, 0, ConLeche.eqA.atLps [u]⟩]
  constructors := [[⟨1, 0, 0, ConLeche.eqReflA.atLps [u]⟩]]
  recursors := [⟨2, 0, 0, ConLeche.eqRecA.atLps [v, u]⟩]
  minors := 1
  isRec := false

/-- Replace the capabilities of the first record. The consumer's check of the
basis does not compare them. -/
def withCaps (caps : ConLeche.IndCaps) : List ConstantInfo → List ConstantInfo
  | .indInfo cv _ :: rest => .indInfo cv caps :: rest
  | records => records

/-- The block `Nat` of a claim has no capabilities and no parameters. -/
theorem nat_shape {u : ConLeche.Name} {caps : ConLeche.IndCaps} {np : Nat} {b : BlockShape}
    (inspected : inspectBlock (withCaps caps (natCopy u)) np = some b) :
    caps = {} ∧ np = 0 ∧ b = natShape u := by
  by_cases none : caps = {}
  · subst none
    cases np with
    | zero =>
      have shape : inspectBlock (withCaps {} (natCopy u)) 0 = some (natShape u) := rfl
      exact ⟨rfl, rfl, Option.some.inj (inspected.symm.trans shape)⟩
    | succ n =>
      have absent : inspectBlock (withCaps {} (natCopy u)) (n + 1) = none := rfl
      rw [absent] at inspected
      cases inspected
  · exfalso
    simp [inspectBlock, withCaps, natCopy, ConLeche.natA, ConLeche.natZeroA, ConLeche.natSuccA,
      ConLeche.natRecA, ConstantInfo.atLps, none, guard, failure] at inspected

private theorem eq_shape_of {u v : ConLeche.Name} {T C R rhs : ConLeche.Expr}
    {caps : ConLeche.IndCaps} {np : Nat} {b : BlockShape} (arity : piArity C = 2)
    (major : piArity R = 6) (telescope : T.piSortTeleLen? = some 3)
    (direct : recursiveDomain [.str .anonymous "Eq"] C = false)
    (inspected : inspectBlock [.indInfo ⟨eqName, [u], T⟩ caps,
      .ctorInfo ⟨eqReflName, [u], C⟩ 2 0 eqName,
      .recInfo ⟨eqName.str "rec", [v, u], R⟩ 5 4 true [⟨eqReflName, 0, .plain, rhs⟩]] np = some b) :
    caps = {} ∧ np = 2 ∧ b = ⟨2, [⟨0, 0, 0, .indInfo ⟨eqName, [u], T⟩ {}⟩],
      [[⟨1, 0, 0, .ctorInfo ⟨eqReflName, [u], C⟩ 2 0 eqName⟩]],
      [⟨2, 0, 0, .recInfo ⟨eqName.str "rec", [v, u], R⟩ 5 4 true
        [⟨eqReflName, 0, .plain, rhs⟩]⟩], 1, false⟩ := by
  by_cases none : caps = {}
  · by_cases two : np = 2
    · subst none two
      simp [inspectBlock, eqName, eqReflName, arity, major, telescope, rawRecursor, guard,
        ConstantInfo.name, ConstantInfo.toConstantVal, Member.cv, List.zipIdx, failure,
        direct] at inspected
      exact ⟨rfl, rfl, inspected.symm⟩
    · exfalso
      simp [inspectBlock, eqName, eqReflName, guard, none, Ne.symm two,
        ConstantInfo.name, ConstantInfo.toConstantVal, List.zipIdx, failure] at inspected
  · exfalso
    simp [inspectBlock, guard, none, List.zipIdx, failure] at inspected

/-- The block `Eq` of a claim has no capabilities and two parameters. -/
theorem eq_shape {u v : ConLeche.Name} {caps : ConLeche.IndCaps} {np : Nat} {b : BlockShape}
    (inspected : inspectBlock (withCaps caps (eqCopy v u)) np = some b) :
    caps = {} ∧ np = 2 ∧ b = eqShape v u :=
  eq_shape_of (T := (ConLeche.eqA.atLps [u]).toConstantVal.type)
    (C := (ConLeche.eqReflA.atLps [u]).toConstantVal.type)
    (R := (ConLeche.eqRecA.atLps [v, u]).toConstantVal.type) rfl rfl rfl rfl inspected

private theorem nodup_of {ns : List ConLeche.Name} (h : ConLeche.Name.nodup ns = true) :
    ns.Nodup := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih =>
    rw [ConLeche.Name.nodup, Bool.and_eq_true] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, ih h.2⟩

/-- A record accepted against a pin is the pin at the names of the record, up
to the capabilities of a former. -/
theorem copy_of_ok {c pin : ConstantInfo} (ok : ConLeche.pinCopyOk c pin = true) :
    ∃ qs : List ConLeche.Name, qs.Nodup ∧ qs.length = pin.toConstantVal.levelParams.length ∧
      c.toConstantVal.levelParams = qs ∧
      (c = pin.atLps qs ∨
        ∃ cv caps old, c = .indInfo (cv.atLps qs) caps ∧ pin = .indInfo cv old) := by
  unfold ConLeche.pinCopyOk at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨nodup, size⟩, agrees⟩ := ok
  refine ⟨_, nodup_of nodup, size, rfl, ?_⟩
  unfold ConLeche.pinAgrees at agrees
  split at agrees
  · rename_i v caps v' caps' same
    cases pin <;> simp only [ConstantInfo.atLps, ConstantInfo.indInfo.injEq, reduceCtorEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact .inr ⟨_, caps, _, by rw [← ConstantVal.eq_of_beqP agrees], rfl⟩
  · exact .inl (ConstantInfo.eq_of_beqP agrees)

private theorem forall_of_list {α : Type} {ok : α → α → Bool} {xs ys : List α}
    (h : ConLeche.listBeqBy ok xs ys = true) : List.Forall₂ (fun x y => ok x y = true) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact .nil
    | cons => cases h
  | cons x xs ih => cases ys with
    | nil => cases h
    | cons y ys =>
      rw [ConLeche.listBeqBy, Bool.and_eq_true] at h
      exact .cons h.1 (ih h.2)

theorem nat_copy {block : List ConstantInfo}
    (ok : ConLeche.pinListOk block ConLeche.natBasis = true) :
    ∃ u caps, block = withCaps caps (natCopy u) := by
  unfold ConLeche.pinListOk at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨same, _⟩ := ok
  match forall_of_list same with
  | .cons one (.cons two (.cons three (.cons four .nil))) =>
    obtain ⟨as, _, sa, _, ea⟩ := copy_of_ok one
    obtain ⟨bs, _, sb, _, eb⟩ := copy_of_ok two
    obtain ⟨cs, _, sc, _, ec⟩ := copy_of_ok three
    obtain ⟨ds, _, sd, _, ed⟩ := copy_of_ok four
    obtain rfl := List.length_eq_zero_iff.mp sa
    obtain rfl := List.length_eq_zero_iff.mp sb
    obtain rfl := List.length_eq_zero_iff.mp sc
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp sd
    obtain rfl := eb.resolve_right (by rintro ⟨_, _, _, _, h⟩; cases h)
    obtain rfl := ec.resolve_right (by rintro ⟨_, _, _, _, h⟩; cases h)
    obtain rfl := ed.resolve_right (by rintro ⟨_, _, _, _, h⟩; cases h)
    rcases ea with rfl | ⟨cv, caps, _, rfl, h⟩
    · exact ⟨u, {}, rfl⟩
    · cases h
      exact ⟨u, caps, rfl⟩

/-- The constructor and the recursor use the level name of the former. -/
private theorem eq_links {u u' v w : ConLeche.Name} {caps : ConLeche.IndCaps}
    (links : ConLeche.blockLinksOk
      [.indInfo ((ConLeche.eqA.toConstantVal).atLps [u]) caps, ConLeche.eqReflA.atLps [u'],
        ConLeche.eqRecA.atLps [v, w]] ConLeche.eqBasis = true) : u' = u ∧ u' = w := by
  change (true && (([u'] == [u]) && ((([ConLeche.Level.param u'] == [ConLeche.Level.param w]) &&
    true) && true))) = true at links
  simpa using links

theorem eq_copy {block : List ConstantInfo}
    (ok : ConLeche.pinListOk block ConLeche.eqBasis = true) :
    ∃ v u caps, [v, u].Nodup ∧ block = withCaps caps (eqCopy v u) := by
  unfold ConLeche.pinListOk at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨same, links⟩ := ok
  match forall_of_list same with
  | .cons one (.cons two (.cons three .nil)) =>
    obtain ⟨as, _, sa, _, ea⟩ := copy_of_ok one
    obtain ⟨bs, _, sb, _, eb⟩ := copy_of_ok two
    obtain ⟨cs, nodup, sc, _, ec⟩ := copy_of_ok three
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp sa
    obtain ⟨u', rfl⟩ := List.length_eq_one_iff.mp sb
    obtain ⟨v, w, rfl⟩ := List.length_eq_two.mp sc
    obtain rfl := eb.resolve_right (by rintro ⟨_, _, _, _, h⟩; cases h)
    obtain rfl := ec.resolve_right (by rintro ⟨_, _, _, _, h⟩; cases h)
    rcases ea with rfl | ⟨cv, caps, _, rfl, h⟩
    · obtain ⟨rfl, rfl⟩ := eq_links (caps := {}) links
      exact ⟨v, u', {}, nodup, rfl⟩
    · cases h
      obtain ⟨rfl, rfl⟩ := eq_links links
      exact ⟨v, u', caps, nodup, rfl⟩

/-- A resolved context declaration that owns a name of a pinned block is this
block. The names of the quotient package belong to other declarations. -/
theorem basis_owner {claim : Claim} {order : List ConLeche.Declaration}
    {d : ConLeche.Declaration} {kind : ConLeche.BasisKind} (notQuot : kind ≠ .quotK)
    {n : ConLeche.Name} (listed : n ∈ kind.decls.map (·.name))
    (resolved : resolveClaim claim = some order) (mem : d ∈ claim.context)
    (owns : n ∈ declNames d) :
    ∃ block np, d = .indDecl block np ∧ ConLeche.pinListOk block kind.decls = true := by
  have inOrder := (resolveClaim_resolved resolved).mem_iff.mpr mem
  unfold resolveClaim at resolved
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨done, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, checked, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  have ok := forM_eq_some _ _ checked d (List.mem_reverse.mp inOrder)
  unfold checkDeclaration at ok
  obtain ⟨_, basis, ok⟩ := Option.bind_eq_some_iff.mp ok
  have basis := (Option.guard_eq_some' _).mp basis
  have separate : ∀ n ∈ kind.decls.map (·.name), ConLeche.reservedBasisNames.contains n = true ∧
      n ≠ ConLeche.quotSoundName ∧ ∀ k : ConLeche.QuotKind, n ≠ (ConLeche.quotPin k).name := by
    have quotient {n : ConLeche.Name} (apart : ∀ k ∈ [ConLeche.QuotKind.type, .ctor, .lift, .ind,
        .sound], n ≠ (ConLeche.quotPin k).name) (k : ConLeche.QuotKind) :
        n ≠ (ConLeche.quotPin k).name := apart k (by cases k <;> decide)
    intro n listed
    refine (fun h => ⟨h.1, h.2.1, quotient h.2.2⟩ :
      (ConLeche.reservedBasisNames.contains n = true ∧ n ≠ ConLeche.quotSoundName ∧
        ∀ k ∈ [ConLeche.QuotKind.type, .ctor, .lift, .ind, .sound],
          n ≠ (ConLeche.quotPin k).name) → _) ?_
    revert n
    cases kind <;> first | contradiction | decide
  have reserved := separate n listed
  cases d with
  | axiomDecl cv =>
    obtain rfl := List.mem_singleton.mp owns
    have free := reserved.1
    simp only [ConLeche.basisNamesOk, free, Bool.not_true, Bool.or_false, beq_iff_eq] at basis
    exact absurd basis reserved.2.1
  | defnDecl cv | thmDecl cv | opaqueDecl cv =>
    obtain rfl := List.mem_singleton.mp owns
    have free := reserved.1
    simp only [ConLeche.basisNamesOk, free] at basis
    contradiction
  | quotDecl k cv =>
    obtain ⟨_, pinned, _⟩ := Option.bind_eq_some_iff.mp ok
    have pin := of_decide_eq_true
      (Bool.and_eq_true_iff.mp ((Option.guard_eq_some' _).mp pinned)).2
    exact absurd ((List.mem_singleton.mp owns).trans (congrArg ConstantVal.name pin))
      (reserved.2.2 k)
  | indDecl block np =>
    refine ⟨block, np, rfl, ?_⟩
    change n ∈ block.map ConstantInfo.name at owns
    simp only [ConLeche.basisNamesOk] at basis
    split at basis
    · rename_i other hit
      have among := List.mem_of_find?_eq_some hit
      unfold ConLeche.basisNameHit at hit
      have names := beq_iff_eq.mp (List.find?_some (p := fun k : ConLeche.BasisKind =>
        k.decls.map (·.name) == block.map (·.name)) hit)
      rw [← names] at owns
      have same : other = kind := by
        have apart : ∀ n ∈ other.decls.map (·.name), n ∈ kind.decls.map (·.name) →
            other = kind := by
          clear basis hit names reserved separate owns
          cases other <;> cases kind <;> first | contradiction | decide
        exact apart n owns listed
      exact same ▸ basis
    · obtain ⟨c, inside, rfl⟩ := List.mem_map.mp owns
      have := List.all_eq_true.mp basis c inside
      rw [reserved.1] at this
      contradiction

end VLean.EndToEnd.Selection.Basis
