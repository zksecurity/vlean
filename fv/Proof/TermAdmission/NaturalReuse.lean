import Proof.Families.NaturalExample
import Proof.Families.SingleBlock

set_option autoImplicit false
namespace VLean.TermAdmission.ReservedNatural
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (natName natZeroName natSuccName)

private abbrev reference := Example.Natural.block
private abbrev referenceMember := Example.Natural.member
private abbrev referenceNames := Example.Natural.names

/-- The Nat recursor type over arbitrary former and constructor indices. -/
def recTypeAt (f z s : Nat) : Expr :=
  let N := Expr.const f []
  .pi (.pi N (.sort (.param 0))) (.pi (.app (.bvar 0) (.const z []))
    (.pi (directRecursiveMinor N (.const s []) 1) (.pi N (.app (.bvar 3) (.bvar 0)))))

def wrapAt (f z s : Nat) (body : Expr) : Expr :=
  let N := Expr.const f []
  .lam (.pi N (.sort (.param 0))) (.lam (.app (.bvar 0) (.const z []))
    (.lam (directRecursiveMinor N (.const s []) 1) body))

def succBodyAt (f r : Nat) : Expr :=
  directRecursiveBody (.const f []) (.const r [.param 0]) 2 1

theorem referenceRaw :
    referenceMember.recursor.type = recTypeAt 0 1 2 ∧
    Example.Natural.zeroCtor.rhs = wrapAt 0 1 2 (.bvar 1) ∧
    Example.Natural.succCtor.rhs = wrapAt 0 1 2 (succBodyAt 0 3) := ⟨rfl,rfl,rfl⟩

/-- Everything an arbitrary matched direct-recursive Nat member fixes in
its raw syntax. Indices are the block's own. -/
structure Shape (b : Block) (m : Member) (z s : Constructor) : Prop where
  members : b.members = [m]
  ctors : m.ctors = [z,s]
  universes : b.numUniverses = 0
  params : b.numParams = 0
  large : b.large = true
  noK : m.isK = false
  indices : m.numIndices = 0
  recPrefix : b.recPrefix = 3
  formerType : m.former.type = .sort (.succ .zero)
  zeroType : z.type = .const m.former.index []
  succType : s.type = .pi (.const m.former.index []) (.const m.former.index [])
  zeroFields : z.numFields = 0
  succFields : s.numFields = 1
  zeroName : z.name = natZeroName
  succName : s.name = natSuccName
  recursorType : m.recursor.type = recTypeAt m.former.index z.index s.index
  zeroRhs : z.rhs = wrapAt m.former.index z.index s.index (.bvar 1)
  succRhs : s.rhs = wrapAt m.former.index z.index s.index (succBodyAt m.former.index m.recursor.index)

def localNames (h : Reserved.History) (m : Member) : Reserved.History :=
  fun i => if i = m.former.index then some natName else h i

theorem matchFields {h : Reserved.History} {b : Block} {m : Member}
    (members : b.members = [m]) (name : m.former.name = natName)
    (matched : Reserved.blockMatches h b = true) :
    ∃ z s, m.ctors = [z,s] ∧ b.numUniverses = 0 ∧ b.numParams = 0 ∧ z.name = natZeroName ∧ s.name = natSuccName ∧
      Reserved.namedTerm (localNames h m) [] m.former.type = .sort (.succ .zero) ∧
      Reserved.namedTerm (localNames h m) [] z.type = .const natName [] ∧
      Reserved.namedTerm (localNames h m) [] s.type = .forallE (.const natName []) (.const natName []) := by
  have record : Reserved.familyRecord natName = some
      ⟨[],0,(natName,.sort (.succ .zero)),
        [(natZeroName,.const natName []),(natSuccName,.forallE (.const natName []) (.const natName []))]⟩ := rfl
  simp [Reserved.blockMatches,members,name,record,Reserved.matchesType] at matched
  have two : m.ctors.length = 2 := matched.1.2.symm
  have nonempty : m.ctors ≠ [] := fun nil => by simp [nil] at two
  obtain ⟨x,xs,r⟩ := List.exists_cons_of_ne_nil nonempty
  have one : xs.length = 1 := by rw [r] at two; simpa using two
  obtain ⟨y,ry⟩ := List.length_eq_one_iff.mp one
  subst xs
  have xMatch := matched.2 x natZeroName (.const natName []) (by rw [r]; exact .head _)
  have yMatch := matched.2 y natSuccName (.forallE (.const natName []) (.const natName []))
    (by rw [r]; exact .tail _ (.head _))
  exact ⟨x,y,r,matched.1.1.2.1,matched.1.1.1.symm,xMatch.1.1,yMatch.1.1,matched.1.1.2.2,xMatch.2,yMatch.2⟩

private theorem predecessorLevel {n : Names} {l : Level} (h : level n l = .zero) : l = .zero := by
  cases l <;> simp_all [level]

theorem sourceSort {h : Reserved.History} {m : Member} {l : Level}
    (raw : m.former.type = .sort l)
    (read : Reserved.namedTerm (localNames h m) [] m.former.type = .sort (.succ .zero)) :
    l = .succ .zero := by
  rw [raw] at read
  have eq := ConLeche.Expr.sort.inj read
  cases l <;> simp only [level] at eq
  all_goals try contradiction
  case succ v => exact congrArg Level.succ (predecessorLevel (ConLeche.Level.succ.inj eq))

private theorem notZero : ¬ Zero (.succ .zero) := fun h => by cases h

private theorem prefixThree {A₁ A₂ A₃ B e z : Expr}
    (h : LamPrefix (.pi A₁ (.pi A₂ (.pi A₃ B))) e 3 z) : e = .lam A₁ (.lam A₂ (.lam A₃ z)) := by
  cases h with
  | lam_prefix_step _ _ e₁ _ _ h₁ =>
    cases h₁ with
    | lam_prefix_step _ _ e₂ _ _ h₂ =>
      cases h₂ with
      | lam_prefix_step _ _ e₃ _ _ h₃ =>
        cases h₃
        rfl

/-- The match and the direct-recursive certificate fix the raw member. -/
theorem shapeOfMatch {roles ann before b m} {h : Reserved.History}
    (family : DirectRecursiveMember roles ann before b m) (name : m.former.name = natName)
    (matched : Reserved.blockMatches h b = true) :
    ∃ z s, Shape b m z s := by
  obtain ⟨z,s,ctors,u,p,zName,sName,formerRead,zRead,sRead⟩ := matchFields family.single name matched
  obtain ⟨l,minors,flags,raw,flag,⟨size,rt,_⟩,flagCount,anyFlag,rows⟩ := family.shape
  have sortEq := sourceSort raw formerRead
  subst sortEq
  have large : b.large = true := by
    rcases flag with ⟨_,yes⟩ | ⟨zero,_⟩
    · exact yes
    · exact (notZero zero).elim
  have twoMinors : minors.length = 2 := by rw [size,ctors]; rfl
  have twoFlags : flags.length = 2 := by rw [flagCount,ctors]; rfl
  obtain ⟨mz,ms,rfl⟩ : ∃ a c, minors = [a,c] := by
    match minors, twoMinors with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  obtain ⟨fz,fs,rfl⟩ : ∃ a c, flags = [a,c] := by
    match flags, twoFlags with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  have zAt : m.ctors[0]? = some z := by rw [ctors]; rfl
  have sAt : m.ctors[1]? = some s := by rw [ctors]; rfl
  have zRow := rows 0 z mz fz zAt rfl rfl
  have sRow := rows 1 s ms fs sAt rfl rfl
  have len : m.ctors.length = 2 := by rw [ctors]; rfl
  have mU : universes b.numUniverses 0 = [] := by rw [u]; rfl
  have mU1 : universes b.numUniverses b.large.toNat = [] := by rw [u]; rfl
  have rU : universes (b.numUniverses + b.large.toNat) 0 = [.param 0] := by rw [u,large]; rfl
  have major : directMajor b m = .const m.former.index [] := by simp only [directMajor,mU1]
  -- The zero constructor is nonrecursive and nullary.
  have zeroCase : fz = false ∧ z.numFields = 0 ∧ z.type = .const m.former.index [] ∧
      mz = .app (.bvar 0) (.const z.index []) ∧
      LamPrefix m.recursor.type z.rhs 3 (.bvar 1) := by
    cases zRow with
    | recursive _ typeShape _ _ _ =>
      rw [typeShape] at zRead
      cases zRead
    | ordinary step =>
      obtain ⟨field,shape,minor,body⟩ := step.shape
      cases shape with
      | field _ _ _ typeShape _ _ _ _ _ _ =>
        rw [typeShape] at zRead
        cases zRead
      | nullary count typeShape =>
        refine ⟨rfl,count,typeShape.trans (by rw [mU]),?_,?_⟩
        · rw [minor,mU1]; rfl
        · rw [len] at body; exact body
  obtain ⟨rfl,zFields,zType,zMinor,zBody⟩ := zeroCase
  have fsTrue : fs = true := by simpa using anyFlag
  subst fsTrue
  cases sRow with
  | recursive fieldCount typeShape minorShape bodyShape _ =>
    have sType : s.type = .pi (.const m.former.index []) (.const m.former.index []) := by
      rw [typeShape,mU]
    have sMinor : ms = directRecursiveMinor (.const m.former.index []) (.const s.index []) 1 := by
      rw [minorShape,major,mU1]
    have recType : m.recursor.type = recTypeAt m.former.index z.index s.index := by
      rw [rt,zMinor,sMinor]
      simp only [directMotive,directResult,major,large,len,List.foldr,ite_true]
      rfl
    rw [len,major,rU] at bodyShape
    rw [recType] at zBody bodyShape
    refine ⟨z,s,⟨family.single,ctors,u,p,large,family.noK,family.noIndices,?_,raw,zType,sType,
      zFields,fieldCount,zName,sName,recType,prefixThree zBody,prefixThree bodyShape⟩⟩
    simp [Block.recPrefix,Block.constructors,family.single,p,ctors,List.zipIdx]

def RecursorSyntax (b : Block) (m : Member) (n : Names) : Prop :=
  (m.recursor.translate n b.recFormals).type =
    (referenceMember.recursor.translate referenceNames reference.recFormals).type ∧
  m.ctors.map (blockRule b n) = referenceMember.ctors.map (blockRule reference referenceNames)

/-- Under names that agree with the block's declared names, the raw shape
gives the reference recursor type and ordered rules. -/
theorem recursorSyntaxOfShape {b : Block} {m : Member} {z s : Constructor} {n : Names}
    (shape : Shape b m z s) (name : m.former.name = natName)
    (recName : m.recursor.name = m.former.name.str "rec")
    (names : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) :
    RecursorSyntax b m n := by
  have mAt : (m,0) ∈ b.members.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [shape.members]; rfl)
  have fMem : (⟨m.former,.former 0,b.numUniverses⟩ : Entry) ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(m,0),mAt,rfl⟩))
  have cMem (j : Nat) (k : Constructor) (atJ : m.ctors[j]? = some k) :
      (⟨k.toConstant,.ctor 0 j,b.numUniverses⟩ : Entry) ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(m,0),mAt,List.mem_map.mpr ⟨(k,j),List.mk_mem_zipIdx_iff_getElem?.mpr atJ,rfl⟩⟩))
  have rMem : (⟨m.recursor,.recursor 0,b.numUniverses+b.large.toNat⟩ : Entry) ∈ b.entries :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(m,0),mAt,rfl⟩)
  have fN : n.constant m.former.index = natName := (names _ fMem).trans name
  have zN : n.constant z.index = natZeroName :=
    (names _ (cMem 0 z (by rw [shape.ctors]; rfl))).trans shape.zeroName
  have sN : n.constant s.index = natSuccName :=
    (names _ (cMem 1 s (by rw [shape.ctors]; rfl))).trans shape.succName
  have rN : n.constant m.recursor.index = natName.str "rec" := by
    rw [names _ rMem,recName,name]
  have formals : b.recFormals = reference.recFormals := by
    simp [Block.recFormals,shape.large,shape.universes]; rfl
  refine ⟨?_,?_⟩
  · simp only [Constant.translate,formals,shape.recursorType]
    simp [recTypeAt,term,directRecursiveMinor,declarationNames,fN,zN,sN,level]
    rfl
  · rw [shape.ctors]
    simp only [List.map_cons,List.map_nil,blockRule,formals,shape.zeroRhs,shape.succRhs,
      shape.zeroFields,shape.succFields,zN,sN]
    simp [wrapAt,succBodyAt,directRecursiveBody,apps,term,directRecursiveMinor,declarationNames,
      fN,zN,sN,rN,level,List.range_succ]
    rfl

/-- Reserved identity plus the direct-recursive certificate determines
the recursor type and ordered equations. -/
theorem recursorSyntaxOfMatch {roles ann before b m n} {h : Reserved.History}
    (family : DirectRecursiveMember roles ann before b m) (name : m.former.name = natName)
    (recName : m.recursor.name = m.former.name.str "rec")
    (matched : Reserved.blockMatches h b = true)
    (names : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) :
    RecursorSyntax b m n := by
  obtain ⟨_,_,shape⟩ := shapeOfMatch family name matched
  exact recursorSyntaxOfShape shape name recName names

/-- The reference terms are the con-leche Nat pins, with the universe
parameter renamed to the installer's motive formal. -/
theorem pinSyntax {b : Block} {m : Member} {n : Names} (h : RecursorSyntax b m n) :
    (m.recursor.translate n b.recFormals).type =
      ConLeche.natRecA.toConstantVal.type.instantiateLevelParams
        [ConLeche.uN] (reference.recFormals.map .param) ∧
    m.ctors.map (blockRule b n) =
      [{ConLeche.Semantics.natRecZeroRule with
          rhs := ConLeche.Semantics.natRecZeroRule.rhs.instantiateLevelParams
            [ConLeche.uN] (reference.recFormals.map .param) },
       {ConLeche.Semantics.natRecSuccRule with
          rhs := ConLeche.Semantics.natRecSuccRule.rhs.instantiateLevelParams
            [ConLeche.uN] (reference.recFormals.map .param) }] := by
  rw [h.1,h.2]
  exact ⟨rfl,rfl⟩

end VLean.TermAdmission.ReservedNatural
