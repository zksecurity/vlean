import Proof.Families.DirectDeterminism
import Proof.Families.Enumeration
import Proof.TermAdmission.ReservedFamily

set_option autoImplicit false
namespace VLean.TermAdmission.ReservedBoolean
open Core Core.Admission Core.Families CoreSoundness
open Core.Families.Example
open ConLeche (boolName boolFalseName boolTrueName)

private abbrev reference := Enumeration.exampleBlock true
private abbrev referenceMember := Enumeration.exampleMember true

def referenceNames : Names :=
  ⟨fun i => [boolName,boolFalseName,boolTrueName,boolName.str "rec"][i]?.getD (.num .anonymous i),
    .num .anonymous⟩

def localNames (h : Reserved.History) (m : Member) : Reserved.History :=
  fun i => if i = m.former.index then some boolName else h i

theorem matchFields {h : Reserved.History} {b : Block} {m : Member}
    (members : b.members = [m]) (name : m.former.name = boolName)
    (matched : Reserved.blockMatches h b = true) :
    ∃ c₀ c₁, m.ctors = [c₀,c₁] ∧ b.numUniverses = 0 ∧ b.numParams = 0 ∧ c₀.name = boolFalseName ∧ c₁.name = boolTrueName ∧
      Reserved.namedTerm (localNames h m) [] m.former.type = .sort (.succ .zero) ∧
      Reserved.namedTerm (localNames h m) [] c₀.type = .const boolName [] ∧
      Reserved.namedTerm (localNames h m) [] c₁.type = .const boolName [] := by
  have record : Reserved.familyRecord boolName = some
      ⟨[],0,(boolName,.sort (.succ .zero)),
        [(boolFalseName,.const boolName []),(boolTrueName,.const boolName [])]⟩ := rfl
  simp [Reserved.blockMatches,members,name,record,Reserved.matchesType] at matched
  have two : m.ctors.length = 2 := matched.1.2.symm
  have nonempty : m.ctors ≠ [] := fun nil => by simp [nil] at two
  obtain ⟨x,xs,r⟩ := List.exists_cons_of_ne_nil nonempty
  have one : xs.length = 1 := by rw [r] at two; simpa using two
  obtain ⟨y,ry⟩ := List.length_eq_one_iff.mp one
  subst xs
  have xMatch := matched.2 x boolFalseName (.const boolName []) (by rw [r]; exact .head _)
  have yMatch := matched.2 y boolTrueName (.const boolName []) (by rw [r]; exact .tail _ (.head _))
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

private theorem sourceCtor {ann : Nat → Option Nat} {before after : Context} {b : Block}
    {m : Member} {l : Level} {j : Nat} {c : Constructor} {ty : Expr}
    (member : DirectConstructor ann before after b m l j c ty)
    {h : Reserved.History} (read : Reserved.namedTerm (localNames h m) [] c.type = .const boolName []) :
    c.type = .const m.former.index (universes b.numUniverses 0) := by
  obtain ⟨f,cert,_,_⟩ := member.shape
  cases cert with
  | nullary _ eq => exact eq
  | field _ _ _ eq _ _ _ _ _ _ =>
    rw [eq] at read
    contradiction

def RecursorSyntax (b : Block) (m : Member) (n : Names) : Prop :=
  (m.recursor.translate n b.recFormals).type =
    (referenceMember.recursor.translate referenceNames reference.recFormals).type ∧
  m.ctors.map (blockRule b n) = referenceMember.ctors.map (blockRule reference referenceNames)

/-- For the direct arm used by the circuit for Bool, reserved identity
determines the recursor type and ordered equations. -/
theorem recursorSyntaxOfMatch {roles ann before b m n} {h : Reserved.History}
    (family : DirectMember roles ann before b m) (name : m.former.name = boolName)
    (matched : Reserved.blockMatches h b = true)
    (names : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) :
    RecursorSyntax b m n := by
  obtain ⟨a,c,ctors,u,_,aName,cName,formerRead,aRead,cRead⟩ := matchFields family.single name matched
  have mAt : (m,0) ∈ b.members.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [family.single]; rfl)
  have fMem : (⟨m.former,.former 0,b.numUniverses⟩ : Entry) ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(m,0),mAt,rfl⟩))
  have cMem (j : Nat) (k : Constructor) (atJ : m.ctors[j]? = some k) :
      (⟨k.toConstant,.ctor 0 j,b.numUniverses⟩ : Entry) ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(m,0),mAt,List.mem_map.mpr ⟨(k,j),List.mk_mem_zipIdx_iff_getElem?.mpr atJ,rfl⟩⟩))
  have oldNames : n.constant m.former.index = boolName := (names _ fMem).trans name
  obtain ⟨l,minors,raw,_,shape,cert⟩ := family.shape
  have sortEq := sourceSort raw formerRead
  have typer (j : Nat) (k : Constructor) (atJ : m.ctors[j]? = some k)
      (read : Reserved.namedTerm (localNames h m) [] k.type = .const boolName []) :
      (k.translate n (familyFormals b.numUniverses)).type = .const boolName [] := by
    have jLt := (List.getElem?_eq_some_iff.mp atJ).1
    have lt : j < minors.length := by simpa only [shape.minorCount] using jLt
    have raw := sourceCtor (cert j k minors[j] atJ (List.getElem?_eq_getElem lt)) read
    change term (declarationNames n (familyFormals b.numUniverses)) id k.type = _
    rw [raw,u]
    simp [universes,term,oldNames,declarationNames]
  have ref : DirectMember (fun _ _ => none) (fun _ => none) (withColumns empty reference (fun _ _ => none))
      reference referenceMember :=
    Enumeration.exampleDirectCertificate true (fun _ _ => none) (fun _ => none) empty
  have aAt : m.ctors[0]? = some a := by rw [ctors]; rfl
  have cAt : m.ctors[1]? = some c := by rw [ctors]; rfl
  apply family.nullaryDeterminism ref n referenceNames (by rw [ctors]; rfl)
    (by intro k mem; simp only [referenceMember,Enumeration.exampleMember,List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl <;> rfl) u oldNames
  · change term (declarationNames n (familyFormals b.numUniverses)) id m.former.type = _
    rw [raw,sortEq]
    rfl
  · intro j hj hj'
    rcases j with _ | _ | j
    · have aEq : m.ctors[0] = a := by simp [ctors]
      change n.constant m.ctors[0].index = boolFalseName ∧
        (m.ctors[0].translate n (familyFormals b.numUniverses)).type = .const boolName []
      simpa only [aEq] using And.intro ((names _ (cMem _ _ aAt)).trans aName) (typer _ _ aAt aRead)
    · have cEq : m.ctors[1] = c := by simp [ctors]
      change n.constant m.ctors[1].index = boolTrueName ∧
        (m.ctors[1].translate n (familyFormals b.numUniverses)).type = .const boolName []
      simpa only [cEq] using And.intro ((names _ (cMem _ _ cAt)).trans cName) (typer _ _ cAt cRead)
    · simp [ctors] at hj
      omega

/-- The basis replay must supply the actual stored Bool records and tables.
This adapter requires the direct step, rather than assuming a recursor from
the former and constructor match. -/
theorem reuseDirect {V : Type _} [ConLeche.SetTheory V]
    {xs Γ b n a auxiliary m}
    (s : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames xs (.family b))
    (certificate : DirectMember (Reserved.roles (canonical xs)) (Reserved.annotations (canonical xs))
      (withColumns Γ b (Reserved.roles (canonical xs))) b m)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (declNames : (b.entries.map (·.constant.name)).Nodup)
    (recName : m.recursor.name = .str m.former.name "rec")
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (name : m.former.name = boolName)
    (matched : Reserved.blockMatches (canonical xs) b = true)
    (actualNames : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name)
    (basis : RecursorSyntax b m n →
      Nonempty (FamilyReplay Γ (published (Reserved.roles (canonical xs)) Γ b) b n s.env))
    (pinned : PinnedNames (.family b :: xs) n) :
    Nonempty (HistoryModel V (.family b :: xs) (published (Reserved.roles (canonical xs)) Γ b) n a auxiliary) := by
  obtain ⟨replay⟩ := basis (recursorSyntaxOfMatch certificate name matched actualNames)
  exact s.reuseFamily history fresh names (fun _ _ _ => matched)
    (.direct m certificate indexNames declNames recName types) replay pinned

end VLean.TermAdmission.ReservedBoolean
