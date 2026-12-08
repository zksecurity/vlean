/- Read the compiler-generated recursor out of a source singleton step.
The source is authenticated by its exported types, not by hashing its
generated recursor. -/
import Proof.TermAdmission.CertificateSingletonPins
import Proof.TermAdmission.CertificatePrelude
import Proof.TermAdmission.CanonicalDefinition
import Proof.TermAdmission.StructuralFamilyReplay
import Proof.Families.DirectOneFieldNamed

set_option autoImplicit false
namespace VLean.TermAdmission.CertificateSingleton
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (Name ConstantInfo Env)
open SmallBasis StructuralShape

structure Source (p : Pin) (b : Block) (m : Member) (c : Constructor) (n : Names) : Prop where
  ctors : m.ctors = [c]
  arity : b.numUniverses = p.arity
  params : b.numParams = p.params
  ctorName : c.name = p.ctor
  formerType : term (declarationNames n (familyFormals b.numUniverses)) id m.former.type = p.formerType
  ctorType : term (declarationNames n (familyFormals b.numUniverses)) id c.type = p.ctorType

theorem Pin.ctorNames {p : Pin} {prior : List Declaration} {b : Block} {m : Member}
    (one : b.members = [m]) (key : m.former.name = p.key)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ c, m.ctors = [c] ∧ c.name = p.ctor := by
  simp only [Reserved.blockMatches,one,key,p.record,Reserved.matchesType,Id.run_pure,List.length_cons,
    List.length_nil,Nat.zero_add,Bool.and_eq_true,beq_iff_eq] at matched
  obtain ⟨ctor,cs⟩ := List.length_eq_one_iff.mp matched.1.2.symm
  have ct := matched.2
  rw [cs] at ct
  simp [beq_iff_eq] at ct
  exact ⟨ctor,cs,ct.1.1⟩

theorem Pin.source (p : Pin) {prior : List Declaration} {b : Block} {m : Member} {n : Names} {base : Env}
    (vacant : base.find? .anonymous = none)
    (resolved : p.formerType.constsResolve base = true ∧ p.ctorType.constsResolve base = true)
    (one : b.members = [m]) (key : m.former.name = p.key)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (self : n.constant m.former.index = p.key)
    (names : ∀ i k, canonical prior i = some k → (base.find? k).isSome = true → n.constant i = k) :
    ∃ c, Source p b m c n := by
  let h : Reserved.History := fun i => if i = m.former.index then some p.key else canonical prior i
  have seen (i : Nat) (k : Name) (hit : h i = some k) (live : (base.find? k).isSome = true) :
      n.constant i = k := by
    by_cases test : i = m.former.index
    · subst i
      exact self.trans (Option.some.inj (by simpa only [h,ite_true] using hit))
    · exact names i k (by simpa only [h,ite_eq_right test] using hit) live
  obtain ⟨c,cs,ctor⟩ := p.ctorNames one key matched
  simp only [Reserved.blockMatches,one,key,p.record,Reserved.matchesType,Id.run_pure,List.length_cons,
    List.length_nil,Nat.zero_add,Bool.and_eq_true,beq_iff_eq,cs] at matched
  have u : b.numUniverses = p.arity := by simpa [familyFormals] using matched.1.1.2.1.2
  have np : b.numParams = p.params := matched.1.1.1.symm
  have ft : Reserved.namedTerm h (familyFormals p.arity) m.former.type = p.formerType := matched.1.1.2.2
  have ct := matched.2
  simp [beq_iff_eq] at ct
  have same (e : Expr) (T : ConLeche.Expr) (identity : Reserved.namedTerm h (familyFormals p.arity) e = T)
      (resolved : T.constsResolve base = true) :
      term (declarationNames n (familyFormals b.numUniverses)) id e = T := by
    rw [u]
    have live : (Reserved.namedTerm h (familyFormals p.arity) e).constsResolve base = true := by
      rw [identity]; exact resolved
    exact (sameTemplate vacant seen _ e live).symm.trans identity
  exact ⟨c,cs,u,np,ctor,same _ _ ft resolved.1,same _ _ ct.2 resolved.2⟩

theorem Source.formerSpine {p b m c n} (s : Source p b m c n) :
    ∃ u, PiTail m.former.type b.numParams (.sort u) := by
  let ns := declarationNames n (familyFormals b.numUniverses)
  have visible : (ConLeche.formerResSort p.formerType).isSome = true := by cases p <;> decide
  obtain ⟨k,u,raw⟩ := visibleSpine ns m.former.type (by rw [show term ns id m.former.type = _ from s.formerType]; exact visible)
  have count := namedPiCount_of raw rfl ns
  rw [show term ns id m.former.type = _ from s.formerType] at count
  have h : namedPiCount p.formerType = p.params := by cases p <;> rfl
  rw [h,← s.params] at count
  exact ⟨u,count ▸ raw⟩

theorem Source.fieldCount {p b m c n} (s : Source p b m c n) :
    namedPiCount (term (declarationNames n (familyFormals b.numUniverses)) id c.type) = b.numParams + p.fields := by
  rw [s.ctorType,s.params]
  cases p <;> rfl

theorem Source.notRecursive {p b m c n} (s : Source p b m c n) {roles ann Γ}
    (family : RecursiveMember roles ann Γ b m) (inj : Function.Injective n.constant)
    (former : n.constant m.former.index = p.key)
    (wrappers : ∀ i j, n.constant i = p.rawNames.constant j → ann i = none) : False := by
  obtain ⟨a,flagCount⟩ := family.frameWithCount
  have length : a.recursion.length = 1 := flagCount.trans (by simp [s.ctors])
  obtain ⟨u,spine⟩ := s.formerSpine
  let j : Fin m.ctors.length := ⟨0,by simp [s.ctors]⟩
  obtain ⟨_,_,_,_,_,_,cert⟩ := a.constructors j
  have atCtor : m.ctors[j] = c := by simp [j,s.ctors]
  rw [atCtor] at cert
  obtain ⟨shifted,fields,q,domains,ri,hyps,calls,walked,rf,md,mt,sorts,opening,_,_,_,_,_⟩ := cert.shape
  obtain ⟨k,z,raw,last⟩ := ctorSpine c.type
  have count := (namedPiCount_of raw last (declarationNames n (familyFormals b.numUniverses))).symm.trans s.fieldCount
  obtain ⟨_,sh,lastSh⟩ := PiTail.shiftRaw raw opening.shift last
  have opened := opening.telescope.rawLength sh lastSh (appsNotPi rfl (a.params ++ ri))
  rw [List.length_append,a.former.paramCount,opening.fieldCount] at opened
  have fieldsCount : c.numFields = p.fields := by omega
  have noFields := a.singletonNoRec n inj s.ctors length spine rfl p.rawNames wrappers p.formerOpening
    (s.params ▸ p.ctorOpening) (s.params ▸ p.positions.2.2)
    (s.formerType.trans p.rawCode.1.symm) (s.ctorType.trans p.rawCode.2.symm) (s.params ▸ p.positions.1)
    (by rw [s.params,fieldsCount]; exact p.positions.2.1)
    (by intro d mem; rw [former]; exact p.fieldsIndependent mem)
  rw [family.recursive] at noFields
  contradiction

structure Shape (p : Pin) (b : Block) (m : Member) (c : Constructor) (n : Names) : Prop where
  recursive : b.recursive = false
  large : b.large = p.large
  indices : m.numIndices = 0
  isK : m.isK = p.isK
  fields : c.numFields = p.fields
  type : (m.recursor.translate n b.recFormals).type = p.recType
  body : term (declarationNames n b.recFormals) id c.rhs = p.equation

private theorem fixedSort {e : ConLeche.Expr} {k : Nat} {ds : List ConLeche.Expr} {u : ConLeche.Level}
    (strip : e.stripPis k = some (ds,.sort u)) : ConLeche.formerResSort e = some u := by
  induction k generalizing e ds with
  | zero =>
    have eq : e = .sort u := (Prod.mk.inj (Option.some.inj strip)).2
    rw [eq]; rfl
  | succ k ih =>
    cases e <;> try contradiction
    rename_i A B
    change (B.stripPis k).map (fun p => (A :: p.1,p.2)) = _ at strip
    obtain ⟨⟨ys,z⟩,rest,eq⟩ := Option.map_eq_some_iff.mp strip
    obtain ⟨_,rfl⟩ := Prod.mk.inj eq
    change ConLeche.formerResSort B = some u
    exact ih rest

theorem Source.result {p b m c n} (s : Source p b m c n) {roles ann Γ}
    (a : IndexedFrame roles ann Γ b m) (q : Nat) :
    (level (declarationNames n b.recFormals) a.blockLevel).eval (fun _ => q) =
      ((ConLeche.formerResSort p.formerType).getD .zero).eval (fun _ => q) := by
  obtain ⟨ds,strip⟩ := visibleFormer a.former.shift a.former.telescope a.former.resultSort n (by
    rw [s.formerType]
    cases p <;> decide)
  have last := fixedSort strip
  rw [s.formerType] at last
  rw [last]
  exact (a.former.sameLevel.eval _ _).symm

theorem Source.indexedShape {p b m c n} (s : Source p b m c n) {roles ann Γ}
    (family : IndexedMember roles ann Γ b m)
    (former : n.constant m.former.index = p.key) (ctor : n.constant c.index = p.ctor)
    (wrappers : ∀ i j, n.constant i = p.rawNames.constant j → ann i = none)
    (special : m.numIndices = 0 → (p = .andProp ∨ p = .utf8) → b.large = p.large)
    (rc : m.recursor.type.fvb = 0) (rr : c.rhs.fvb = 0) : Shape p b m c n := by
  obtain ⟨a⟩ := family.frame
  obtain ⟨u,spine⟩ := s.formerSpine
  have indices : m.numIndices = 0 := by
    have cnt := family.binderCount spine
    omega
  let j : Fin m.ctors.length := ⟨0,by simp [s.ctors]⟩
  obtain ⟨_,_,_,_,cert⟩ := a.constructors j
  have cEq : m.ctors[j] = c := by simp [j,s.ctors]
  rw [cEq] at cert
  obtain ⟨k,z,raw,last⟩ := ctorSpine c.type
  have count := (namedPiCount_of raw last (declarationNames n (familyFormals b.numUniverses))).symm.trans s.fieldCount
  have fCount : c.numFields = p.fields := by
    have h := cert.fieldCount raw last
    rw [a.former.paramCount] at h
    omega
  have lg : b.large = p.large := by
    by_cases h : p = .trueProp
    · subst p
      exact family.singletonNullaryLarge s.ctors fCount
    · by_cases prop : p = .andProp ∨ p = .utf8
      · exact special indices prop
      have value : 0 < (level (declarationNames n b.recFormals) a.blockLevel).eval (fun _ => 0) := by
        rw [s.result a 0]
        cases p <;> first | decide | exact (prop (.inl rfl)).elim | exact (prop (.inr rfl)).elim | contradiction
      have positive := positiveOfValue (.inl rfl : BlockLevel a.blockLevel a.blockLevel)
        (by rwa [readLevel] at value)
      rw [a.eliminates.large,positive]
      have h : p.large = true := by cases p <;> first | exact (prop (.inr rfl)).elim | rfl
      exact h.symm
  have kval : m.isK = p.isK := by
    rw [a.eliminates.isK,s.ctors]
    change (a.blockLevel.isZero && true && ((c.numFields == 0) && true)) = p.isK
    rw [fCount]
    cases p <;> try simp [Pin.isK,Pin.fields]
    have ev := s.result a 1
    rw [readLevel] at ev
    have zero : value (fun _ => 1) a.blockLevel = 0 := ev
    have erased : a.blockLevel.isZero = true := by
      generalize a.blockLevel = w at zero ⊢
      induction w <;> simp_all [value,Level.isZero]
    exact erased
  obtain ⟨type,body⟩ := a.singletonNamed n s.ctors indices spine p.rawNames wrappers p.formerOpening
    (s.params ▸ p.ctorOpening) (s.formerType.trans p.rawCode.1.symm) (s.ctorType.trans p.rawCode.2.symm)
    (s.params ▸ p.positions.1) (by rw [s.params,fCount]; exact p.positions.2.1) rc rr
  rw [former,ctor,s.arity,lg] at type body
  exact ⟨family.nonrecursive,lg,indices,kval,fCount,type,body⟩

private theorem Pin.directArity {p : Pin} (zero : p.params = 0) : p.arity = 0 := by
  cases p <;> first | contradiction | rfl

theorem Source.noDirectRecursive {p b m c n} (s : Source p b m c n) {roles ann Γ}
    (family : DirectRecursiveMember roles ann Γ b m)
    (former : n.constant m.former.index = p.key) : False := by
  have pZero := s.params.symm.trans family.noParams
  have zero := s.arity.trans (Pin.directArity pZero)
  obtain ⟨l,minors,flags,_,_,rec,fCount,any,rows⟩ := family.shape
  obtain ⟨minor,hm⟩ := List.length_eq_one_iff.mp (rec.minorCount.trans (by simp [s.ctors]))
  obtain ⟨flag,hf⟩ := List.length_eq_one_iff.mp (fCount.trans (by simp [s.ctors]))
  have bit : flag = true := by simpa [hf] using any
  have row := rows 0 c minor flag (by simp [s.ctors]) (by simp [hm]) (by simp [hf])
  rw [bit] at row
  cases row with
  | recursive _ type _ _ _ =>
    have ct := s.ctorType
    rw [type] at ct
    simp only [zero,universes,List.range_zero,List.map_nil,term,Constant.translate,declarationNames,former] at ct
    have noSelf : p.ctorType ≠ .forallE (.const p.key []) (.const p.key []) := by cases p <;> decide
    exact noSelf ct.symm

private theorem closeTwo {A B C rhs : Expr}
    (h : LamPrefix (.pi A (.pi B C)) rhs 2 (.bvar 0)) :
    rhs = .lam A (.lam B (.bvar 0)) := by
  cases h with
  | lam_prefix_step _ _ _ _ _ rest =>
    cases rest with
    | lam_prefix_step _ _ _ _ _ stop =>
      cases stop; rfl

private theorem Source.directTrueShape {p b m c n} (s : Source p b m c n) {roles ann Γ}
    (family : DirectMember roles ann Γ b m)
    (former : n.constant m.former.index = p.key) (ctor : n.constant c.index = p.ctor)
    (pIsTrue : p = .trueProp) : Shape p b m c n := by
  subst p
  obtain ⟨l,minors,raw,elim,rec,rows⟩ := family.shape
  have sort := s.formerType
  rw [raw] at sort
  have zero : l = .zero := by
    change ConLeche.Expr.sort (level (declarationNames n (familyFormals b.numUniverses)) l) = .sort .zero at sort
    have lv := ConLeche.Expr.sort.inj sort
    cases l <;> first | rfl | contradiction
  subst l
  have ⟨lg,kval⟩ : b.large = true ∧ m.isK = true := by
    rcases elim with ⟨no,_,_⟩ | ⟨_,large,key⟩
    · cases no
    · simpa [s.ctors,large] using And.intro large key
  obtain ⟨minor,hm⟩ := List.length_eq_one_iff.mp (rec.minorCount.trans (by simp [s.ctors]))
  obtain ⟨field,form,ty,rhs⟩ := (rows 0 c minor (by simp [s.ctors]) (by simp [hm])).shape
  cases form with
  | field _ _ _ h _ _ _ _ _ =>
    have ct := s.ctorType
    rw [h] at ct
    contradiction
  | nullary fields _ =>
    have rt := rec.typeShape
    rw [hm,ty] at rt
    simp only [directMotive,directResult,directMajor,directMinor,universes,Pin.arity,
      List.range_zero,List.map_nil,List.foldr_cons,List.foldr_nil,List.length_singleton,s.ctors,lg,s.arity,
      Bool.toNat_true,ite_true] at rt
    rw [rt,s.ctors] at rhs
    have rb := closeTwo (show LamPrefix _ _ 2 (.bvar 0) from rhs)
    refine ⟨family.nonrecursive,lg,family.noIndices,kval,fields,?_,?_⟩
    · change term (declarationNames n b.recFormals) id m.recursor.type = _
      rw [rt]
      simp only [Block.recFormals,lg,s.arity,term,declarationNames,former,ctor,level]
      rfl
    · rw [rb]
      simp only [Block.recFormals,lg,s.arity,term,declarationNames,former,ctor,level]
      rfl

private theorem Source.directShape {p b m c n} (s : Source p b m c n) {roles ann Γ}
    (family : DirectMember roles ann Γ b m)
    (former : n.constant m.former.index = p.key) (ctor : n.constant c.index = p.ctor) : Shape p b m c n := by
  have zero := s.params.symm.trans family.noParams
  have arity := s.arity.trans (Pin.directArity zero)
  cases p with
  | trueProp => exact s.directTrueShape family former ctor rfl
  | uint8 | uint32 | byteArray =>
    obtain ⟨lg,k,fields,ty,body⟩ := family.oneFieldNamed n s.ctors arity s.formerType
      (s.ctorType.trans (show _ = ConLeche.Expr.forallE _ (.const (n.constant m.former.index) []) by rw [former]; rfl))
    rw [former,ctor] at ty body
    exact ⟨family.nonrecursive,lg,family.noIndices,k,fields,ty,body⟩
  | char | string =>
    obtain ⟨_,minors,_,_,rec,rows⟩ := family.shape
    obtain ⟨minor,hm⟩ := List.length_eq_one_iff.mp (rec.minorCount.trans (by simp [s.ctors]))
    obtain ⟨_,form,_,_⟩ := (rows 0 c minor (by simp [s.ctors]) (by simp [hm])).shape
    cases form with
    | nullary _ eq => have ty := s.ctorType; rw [eq] at ty; contradiction
    | field _ _ _ eq _ _ _ _ _ =>
      have ty := s.ctorType
      rw [eq] at ty
      simp only [arity,universes,List.range_zero,List.map_nil,term,Constant.translate,declarationNames,former] at ty
      have clash := (ConLeche.Expr.forallE.inj ty).2
      change ConLeche.Expr.const _ _ = ConLeche.Expr.forallE _ _ at clash
      contradiction
  | _ => contradiction

theorem Source.shapeOfStep {p b m c n} (s : Source p b m c n) {roles ann Γ Δ}
    (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m])
    (former : n.constant m.former.index = p.key) (ctor : n.constant c.index = p.ctor)
    (inj : Function.Injective n.constant)
    (wrappers : ∀ i j, n.constant i = p.rawNames.constant j → ann i = none)
    (special : IndexedMember roles ann (withColumns Γ b roles) b m → m.numIndices = 0 → (p = .andProp ∨ p = .utf8) → b.large = p.large) :
    Shape p b m c n ∧ MajorReplay b m n := by
  cases step with
  | nonrecursive m' shape _ _ _ closed bodies =>
    have eq := List.singleton_inj.mp (shape.single.symm.trans one)
    subst m'
    obtain ⟨a⟩ := shape.frame
    exact ⟨s.indexedShape shape former ctor wrappers (special shape) (closed _ (recEntry one)).1
      (bodies _ (by simp [s.ctors])).1,a.comparands one n⟩
  | recursive m' family =>
    have eq := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    exact (s.notRecursive family inj former wrappers).elim
  | direct m' family =>
    have eq := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    refine ⟨s.directShape family former ctor,?_⟩
    intro c us args major len closed dom body res
    exact family.comparands n c major (by simpa only [family.noIndices,Nat.add_zero] using len) closed res
  | directRecursive m' family =>
    have eq := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    exact (s.noDirectRecursive family former).elim
  | empty m' family =>
    have eq := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    have h := family.noConstructors
    rw [s.ctors] at h
    contradiction
  | «mutual» _ family =>
    have h := family.several
    rw [one] at h
    simp at h

theorem Source.records {p b m c n} (s : Source p b m c n) (shape : Shape p b m c n)
    (one : b.members = [m]) (fkey : n.constant m.former.index = p.key)
    (ckey : n.constant c.index = p.ctor) (rkey : n.constant m.recursor.index = p.key.str "rec") :
    replayFormer b m n = p.formerInfo ∧
    ConstantInfo.ctorInfo (c.translate n (familyFormals b.numUniverses)) b.numParams c.numFields
      (n.constant m.former.index) = p.ctorInfo ∧
    indexedRecursorInfo b m n = p.recInfo := by
  have f : m.former.translate n (familyFormals b.numUniverses) = p.cvFormer :=
    constantValEq fkey (congrArg familyFormals s.arity) s.formerType
  have v : c.translate n (familyFormals b.numUniverses) = p.cvCtor :=
    constantValEq ckey (congrArg familyFormals s.arity) s.ctorType
  have r : m.recursor.translate n b.recFormals = p.cvRec :=
    constantValEq rkey (by simp [Constant.translate,Block.recFormals,Pin.cvRec,shape.large,s.arity]) shape.type
  have nprefix : b.recPrefix = p.params+2 := by simp [Block.recPrefix,Block.constructors,one,s.ctors,s.params]
  have rule : blockRule b n c = p.rule := by
    unfold blockRule Pin.rule
    rw [ckey,shape.fields,shape.body]
  refine ⟨?_,?_,?_⟩
  · simp [replayFormer,replayShape,singleBlock,ConLeche.blockCapsAt,ConLeche.BlockShape.memberNames,
      f,v,s.ctors,s.params,shape.indices,shape.recursive,Pin.formerInfo,Pin.cvFormer,Pin.cvCtor]
  · rw [v,s.params,shape.fields,fkey]; rfl
  · simp [indexedRecursorInfo,r,nprefix,shape.indices,shape.isK,s.ctors,rule,Pin.recInfo]

end VLean.TermAdmission.CertificateSingleton
