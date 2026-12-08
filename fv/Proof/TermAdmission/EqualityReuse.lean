import Proof.TermAdmission.ReservedEquality
import Proof.Families.DeterministicNullary

set_option autoImplicit false
namespace VLean.TermAdmission.ReservedEquality
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (eqName eqReflName uN)
open Core.Families.Example

/-- Authenticated declarations in the current record table are single-member blocks. -/
theorem blockMatchNotSeveral {b : Block} {h : Reserved.History}
    (matched : Reserved.blockMatches h b = true) (several : 2 ≤ b.members.length) : False := by
  cases members : b.members with
  | nil => simp [members] at several
  | cons m ms =>
    cases ms with
    | nil => simp [members] at several
    | cons m' ms => simp [Reserved.blockMatches,members] at matched

private def piSort : ConLeche.Expr → Prop
  | .forallE _ b => piSort b
  | .sort _ => True
  | _ => False

private theorem fromTranslatedSpine {n : Names} {e : Expr}
    (h : piSort (term n id e)) : FormerSpine e := by
  induction e <;> simp only [term,piSort] at h
  all_goals try exact h.elim
  case sort u => exact ⟨0,u,.pi_tail_nil _⟩
  case pi a b ha hb =>
    obtain ⟨k,u,tail⟩ := hb h
    exact ⟨k+1,u,.pi_tail_step _ _ _ _ tail⟩

private theorem notWrapper (j : Nat) :
    Equality.names.constant j ∉ ["optParam","autoParam","outParam","semiOutParam"].map (.str .anonymous ·) := by
  rcases j with _ | _ | _ | j <;> simp [Equality.names] <;> decide

theorem annotationsAligned {xs n} (pinned : PinnedNames xs n) {i j : Nat}
    (names : n.constant i = Equality.names.constant j) :
    Reserved.annotations (canonical xs) i = none := by
  unfold Reserved.annotations
  cases h : canonical xs i with
  | none => rfl
  | some k =>
    have off (mem : k ∈ ["optParam","autoParam","outParam","semiOutParam"].map (.str .anonymous ·)) :
        False := by
      have protectedName : k ∈ Reserved.protectedNames := by
        simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> decide
      have eq := names.symm.trans (pinned i k h protectedName)
      exact notWrapper j (eq.symm ▸ mem)
    change (if k = .str .anonymous "optParam" ∨ k = .str .anonymous "autoParam" then some 2
      else if k = .str .anonymous "outParam" ∨ k = .str .anonymous "semiOutParam" then some 1
      else none) = none
    split
    · rename_i h
      rcases h with rfl | rfl <;> exact (off (by decide)).elim
    · split
      · rename_i h
        rcases h with rfl | rfl <;> exact (off (by decide)).elim
      · rfl

/-- The selected Eq row supplies exactly its former and its sole
constructor, without authenticating the recursor by comparison. -/
theorem eqMatchShape {h : Reserved.History} {b : Block} {m : Member}
    (members : b.members = [m]) (name : m.former.name = eqName)
    (matchesEq : Reserved.blockMatches h b = true) :
    let localNames := fun i => if i = m.former.index then some eqName else h i
    ∃ c, m.ctors = [c] ∧ b.numUniverses = 1 ∧ b.numParams = 2 ∧ c.name = eqReflName ∧
      Reserved.namedTerm localNames [uN] m.former.type = ConLeche.eqA.toConstantVal.type ∧
      Reserved.namedTerm localNames [uN] c.type = ConLeche.eqReflA.toConstantVal.type := by
  simp [Reserved.blockMatches,members,name,Reserved.familyRecord,Reserved.matchesType] at matchesEq
  obtain ⟨c,ctors⟩ := List.length_eq_one_iff.mp matchesEq.1.2.symm
  have ctor := matchesEq.2 c eqReflName ConLeche.eqReflA.toConstantVal.type
    (by rw [ctors]; exact List.mem_singleton_self _)
  exact ⟨c,ctors,matchesEq.1.1.2.1,matchesEq.1.1.1.symm,ctor.1.1,matchesEq.1.1.2.2,ctor.2⟩

/-- The matched Eq identity, expressed in the history names and the
family installer's positional universe parameters. -/
structure AlignedIdentity (b : Block) (m : Member) (c : Constructor) (n : Names) : Prop where
  members : b.members = [m]
  ctors : m.ctors = [c]
  universes : b.numUniverses = 1
  params : b.numParams = 2
  formerName : n.constant m.former.index = ConLeche.eqName
  ctorName : n.constant c.index = ConLeche.eqReflName
  formerType : (m.former.translate n (familyFormals b.numUniverses)).type =
    (Equality.member.former.translate Equality.names (familyFormals 1)).type
  ctorType : (c.toConstant.translate n (familyFormals b.numUniverses)).type =
    (Equality.constructor.toConstant.translate Equality.names (familyFormals 1)).type

def RecursorSyntax (b : Block) (m : Member) (n : Names) : Prop :=
  (m.recursor.translate n b.recFormals).type =
    (Equality.member.recursor.translate Equality.names Equality.block.recFormals).type ∧
  m.ctors.map (blockRule b n) = [blockRule Equality.block Equality.names Equality.constructor]

/-- An admitted Eq member, compared in the installer's nominal formals,
has the reference recursor type and ordered computation rules. -/
theorem recursorSyntax {roles ann before b after m c n}
    (step : FamilyStep roles ann before b after) (noRec : b.recursive = false) (alignment : AlignedIdentity b m c n)
    (annotations : ∀ i j, n.constant i = Equality.names.constant j → ann i = none) :
    RecursorSyntax b m n := by
  obtain ⟨members,ctors,univ,params,formerName,ctorName,formerType,ctorType⟩ := alignment
  cases step with
  | empty _ family _ _ _ _ =>
    have zero := family.noParams
    omega
  | direct _ family _ _ _ _ =>
    have zero := family.noParams
    omega
  | directRecursive _ family _ _ _ _ =>
    have zero := family.noParams
    omega
  | recursive _ family _ _ _ _ _ => exact Bool.noConfusion (noRec.symm.trans family.recursive)
  | «mutual» _ family _ _ _ _ _ =>
    have several := family.several
    simp [members] at several
  | nonrecursive m' family distinct unique recName types bodies =>
    have same : m' = m := List.singleton_inj.mp (family.single.symm.trans members)
    subst m'
    have hrec : (⟨m.recursor,.recursor 0,b.numUniverses+b.large.toNat⟩ : Entry) ∈ b.entries :=
      List.mem_append_right _ (List.mem_map.mpr
        ⟨(m,0),List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [members]; rfl),rfl⟩)
    have hc : c ∈ m.ctors := ctors ▸ List.mem_singleton_self _
    have formerSpine : FormerSpine m.former.type := fromTranslatedSpine (n := declarationNames n (familyFormals b.numUniverses)) (by
      change piSort (m.former.translate n (familyFormals b.numUniverses)).type
      rw [formerType]
      trivial)
    have referenceSpine : FormerSpine Equality.member.former.type := by
      exact ⟨3,.zero,.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _)))⟩
    obtain ⟨ty,rule⟩ := family.singletonNullaryDeterminism
      (Equality.certified (fun _ _ => none) (fun _ => none) empty) n Equality.names ctors rfl rfl annotations
      univ params formerSpine referenceSpine formerName ctorName formerType ctorType
      (types _ hrec).1 rfl (bodies _ hc).1 rfl
    exact ⟨ty,by rw [ctors,List.map_singleton,rule]⟩

/-- The reference terms are the con-leche Eq pin and its rule, with
universe parameters renamed to the installer formals. -/
theorem pinSyntax {b : Block} {m : Member} {n : Names} (h : RecursorSyntax b m n) :
    (m.recursor.translate n b.recFormals).type =
      ConLeche.eqRecA.toConstantVal.type.instantiateLevelParams
        [ConLeche.u1N,ConLeche.uN] (Equality.block.recFormals.map .param) ∧
    m.ctors.map (blockRule b n) =
      [{ConLeche.Semantics.eqRecRule with
        rhs := ConLeche.Semantics.eqRecRule.rhs.instantiateLevelParams
          [ConLeche.u1N,ConLeche.uN] (Equality.block.recFormals.map .param) }] := by
  rw [h.1,h.2]
  exact ⟨rfl,rfl⟩

/-- After nominal alignment, reuse needs only the pinned full-record
replay, which also accounts for the declaration-agreement tables. -/
theorem reuse {V : Type _} [ConLeche.SetTheory V]
    {xs Γ Δ b n a auxiliary m c}
    (s : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames xs (.family b))
    (auth : ∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (canonical xs) b = true)
    (step : FamilyStep (Reserved.roles (canonical xs)) (Reserved.annotations (canonical xs)) Γ b Δ)
    (noRec : b.recursive = false) (identity : AlignedIdentity b m c n)
    (basis : RecursorSyntax b m n → Nonempty (FamilyReplay Γ Δ b n s.env))
    (pinned : PinnedNames (.family b :: xs) n) :
    Nonempty (HistoryModel V (.family b :: xs) Δ n a auxiliary) := by
  have named : PinnedNames xs n := s.interprets.1
  have syntaxEq := recursorSyntax step noRec identity (fun _ _ h => annotationsAligned named h)
  obtain ⟨replay⟩ := basis syntaxEq
  exact s.reuseFamily history fresh names auth step replay pinned

private def onlyEq : ConLeche.Expr → Prop
  | .const c _ => c = eqName
  | .proj c _ t => c = eqName ∧ onlyEq t
  | .fvar _ t => onlyEq t
  | .app a b | .lam a b | .forallE a b => onlyEq a ∧ onlyEq b
  | .letE t v b => onlyEq t ∧ onlyEq v ∧ onlyEq b
  | .bvar _ | .sort _ | .lit _ => True

private theorem namedEqOnly {e : Expr} {n n' : Names} (lps : n.levelParam = n'.levelParam)
    (names : ∀ i, n.constant i = eqName → n'.constant i = eqName)
    (h : onlyEq (term n id e)) : term n' id e = term n id e := by
  have lv (x : Level) : level n' x = level n x := by
    induction x <;> simp_all [level]
  induction e <;> simp_all [term,onlyEq,lv]

private def monoLevel : ConLeche.Level := .param (.num .anonymous 0)

private theorem renameLevel (n : Names) {u : Level} (h : lpb u ≤ 1) :
    ConLeche.Level.subst [uN] [monoLevel] (level (declarationNames n [uN]) u) =
      level (declarationNames n (familyFormals 1)) u := by
  induction u with
  | zero => rfl
  | param k =>
    have : k = 0 := by simp [lpb] at h; omega
    subst k
    rfl
  | succ x ih => exact congrArg ConLeche.Level.succ (ih h)
  | max x y ihx ihy =>
    change ConLeche.Level.max _ _ = ConLeche.Level.max _ _
    rw [ihx (Nat.le_trans (Nat.le_max_left _ _) h),ihy (Nat.le_trans (Nat.le_max_right _ _) h)]
  | imax x y ihx ihy =>
    change ConLeche.Level.imax _ _ = ConLeche.Level.imax _ _
    rw [ihx (Nat.le_trans (Nat.le_max_left _ _) h),ihy (Nat.le_trans (Nat.le_max_right _ _) h)]

private theorem renameTerm (n : Names) {t : Expr} (h : exprLpb t ≤ 1) :
    (term (declarationNames n [uN]) id t).instantiateLevelParams [uN] [monoLevel] =
      term (declarationNames n (familyFormals 1)) id t := by
  induction t <;> simp_all only [term,ConLeche.Expr.instantiateLevelParams,exprLpb,Nat.max_le]
  all_goals try rfl
  case sort l => exact congrArg ConLeche.Expr.sort (renameLevel n h)
  case const c ls =>
    apply congrArg (ConLeche.Expr.const (n.constant c))
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have bounds : lpb l ≤ 1 ∧ ls.foldr (fun u b => max (lpb u) b) 0 ≤ 1 := by
        simpa [List.foldr_cons,Nat.max_le] using h
      simp only [List.map_cons,renameLevel n bounds.1,ih bounds.2]

/-- The reserved test yields the nominal identity used by the
determinism theorem. It does not read the recursor or its equations. -/
theorem alignFromMatch {prior : List Declaration} {b : Block} {m : Member} {n : Names}
    (members : b.members = [m]) (name : m.former.name = eqName)
    (matchesEq : Reserved.blockMatches (canonical prior) b = true)
    (pinned : PinnedNames prior n)
    (names : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name)
    (closed : ∀ e ∈ b.entries, Closed e.universes e.constant.type) :
    ∃ c, AlignedIdentity b m c n := by
  obtain ⟨c,ctors,u,p,cname,ft,ct⟩ := eqMatchShape members name matchesEq
  have mAt : (m,0) ∈ b.members.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [members]; rfl)
  have fMem : (⟨m.former,.former 0,b.numUniverses⟩ : Entry) ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(m,0),mAt,rfl⟩))
  have cMem : (⟨c.toConstant,.ctor 0 0,b.numUniverses⟩ : Entry) ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(m,0),mAt,List.mem_map.mpr
        ⟨(c,0),List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [ctors]; rfl),rfl⟩⟩))
  let localNames := fun i => if i = m.former.index then some eqName else canonical prior i
  let src : Names := ⟨fun i => (localNames i).getD .anonymous,fun i => [uN][i]?.getD .anonymous⟩
  let dst := declarationNames n [uN]
  have translateName (i : Nat) (hit : src.constant i = eqName) : dst.constant i = eqName := by
    by_cases same : i = m.former.index
    · exact same ▸ ((names _ fMem).trans name)
    · change (localNames i).getD .anonymous = eqName at hit
      simp only [localNames,ite_eq_right same] at hit
      cases can : canonical prior i with
      | none => rw [can] at hit; cases hit
      | some k =>
        rw [can] at hit
        change k = eqName at hit
        subst k
        exact pinned i _ can (by decide)
  have rename (t : Expr) (pin : ConLeche.Expr) (ty : Reserved.namedTerm localNames [uN] t = pin)
      (refs : onlyEq pin) (arity : exprLpb t ≤ 1) :
      term (declarationNames n (familyFormals 1)) id t =
        pin.instantiateLevelParams [uN] [monoLevel] := by
    have srcTy : term src id t = pin := ty
    have transport := namedEqOnly (n := src) (n' := dst) rfl translateName
      (show onlyEq (term src id t) by rw [srcTy]; exact refs)
    rw [srcTy] at transport
    exact (renameTerm n arity).symm.trans
      (congrArg (ConLeche.Expr.instantiateLevelParams [uN] [monoLevel]) transport)
  refine ⟨c,⟨members,ctors,u,p,(names _ fMem).trans name,(names _ cMem).trans cname,?_,?_⟩⟩
  · rw [u]
    exact rename _ _ ft (by repeat' first | rfl | constructor) (u ▸ (closed _ fMem).2.2)
  · rw [u]
    exact rename _ _ ct (by repeat' first | rfl | constructor) (u ▸ (closed _ cMem).2.2)

/-- The remaining input is replay against the actual pinned constant and
projection records. The match, annotation alignment and canonical Eq
recursor syntax have all been accounted for before invoking it. -/
theorem reuseMatched {V : Type _} [ConLeche.SetTheory V]
    {xs Γ Δ b n a auxiliary m}
    (s : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames xs (.family b))
    (step : FamilyStep (Reserved.roles (canonical xs)) (Reserved.annotations (canonical xs)) Γ b Δ)
    (noRec : b.recursive = false) (members : b.members = [m]) (name : m.former.name = eqName)
    (matched : Reserved.blockMatches (canonical xs) b = true)
    (actualNames : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name)
    (basis : RecursorSyntax b m n → Nonempty (FamilyReplay Γ Δ b n s.env))
    (pinned : PinnedNames (.family b :: xs) n) :
    Nonempty (HistoryModel V (.family b :: xs) Δ n a auxiliary) := by
  have closed : ∀ e ∈ b.entries, Closed e.universes e.constant.type := by
    cases step <;> assumption
  obtain ⟨_,identity⟩ := alignFromMatch members name matched s.interprets.1 actualNames closed
  exact reuse s history fresh names (fun _ _ _ => matched) step noRec identity basis pinned

end VLean.TermAdmission.ReservedEquality
