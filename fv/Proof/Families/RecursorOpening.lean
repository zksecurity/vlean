import Proof.Families.ConstructorInputs
import Proof.Families.MajorDomain

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

/-- All the equation checks and the recursor type use the same choice of
parameters, motive and minors that supplies the constructor field bounds. -/
structure RecursorOpening {ann Γ b member} (o : FormerOpening ann Γ b member) where
  motiveDepth : Nat
  majorDepth : Nat
  minors : List Expr
  erasure : List Bool

def RecursorOpening.majorType {ann Γ b member} {o : FormerOpening ann Γ b member} (_ : RecursorOpening o) :=
  apps (.const member.former.index (universes b.numUniverses b.large.toNat)) o.params

def RecursorOpening.motive {ann Γ b member} {o : FormerOpening ann Γ b member} (r : RecursorOpening o) :=
  Expr.fvar r.motiveDepth (.pi r.majorType (.sort (if b.large then .param 0 else .zero)))

def RecursorOpening.pre {ann Γ b member} {o : FormerOpening ann Γ b member} (r : RecursorOpening o) :=
  o.params ++ r.motive :: r.minors

def RecursorOpening.major {ann Γ b member} {o : FormerOpening ann Γ b member} (r : RecursorOpening o) :=
  Expr.fvar r.majorDepth r.majorType

structure RecursorOpening.Checked {ann Γ b member} {o : FormerOpening ann Γ b member}
    (r : RecursorOpening o) (roles : Roles) : Prop where
  order : LocalsAfter (r.pre ++ [r.major]) 0
  large : b.large = (positive o.blockLevel || member.ctors.isEmpty || (member.ctors.length == 1 && r.erasure.all id))
  k : member.isK = (o.blockLevel.isZero && member.ctors.length == 1 && member.ctors.all (fun c => c.numFields == 0))
  count : r.minors.length = member.ctors.length
  flags : r.erasure.length = member.ctors.length
  rows : ∀ (i : Nat) c x flag, member.ctors[i]? = some c → r.minors[i]? = some x → r.erasure[i]? = some flag →
    PlainConstructor ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
      b member c o.params r.pre r.motive x o.blockLevel flag
  close : ClosePi Abs (.app r.motive r.major) (r.pre ++ [r.major]) member.recursor.type
  typed : ∃ u, let G := withTypes Γ b roles b.entries
    CoreSoundness.Checked.Check G.1 G.2 member.recursor.type (.sort u)


def FormerReplay (ann : Nat → Option Nat) (Γ : Context) (b : Block) (member : Member) (roles : Roles) : Prop :=
  ∀ {shifted terminal : Expr} {params domains : List Expr} {u : Level},
    LInst member.former.type (universes b.numUniverses b.large.toNat) shifted →
    (let G := withTypes Γ b roles b.formers;
      Opens ann G false 0 shifted params domains terminal → Reduces G terminal (.sort u) →
      Opens ann Γ false 0 shifted params domains terminal ∧ Reduces Γ terminal (.sort u))

theorem PlainMember.openRecursor {ann Γ b member roles} (family : PlainMember roles ann Γ b member)
    (replay : FormerReplay ann Γ b member roles) :
    ∃ (o : FormerOpening ann Γ b member) (r : RecursorOpening o), r.Checked roles := by
  obtain ⟨w,l,ps,ds,mns,md,k,t,z,es,np,order,shift,op,res,levels,lg,isk,lm,le,rows,cl,typed⟩ := family.shape
  obtain ⟨opened,terminal⟩ := replay shift op res
  exact ⟨⟨w,l,ps,ds,t,z,np,shift,opened,terminal,levels⟩,⟨md,k,mns,es⟩,order,lg,isk,lm,le,rows,cl,typed⟩

theorem RecursorOpening.Checked.prefixLength {ann Γ b m roles} {o : FormerOpening ann Γ b m}
    {r : RecursorOpening o} (h : r.Checked roles) (single : b.members = [m]) :
    r.pre.length = b.recPrefix := by
  simp [pre,Block.recPrefix,Block.constructors,single,o.count,h.count,List.zipIdx]
  omega

theorem RecursorOpening.Checked.certifies {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) : o.Certifies roles := by
  intro c hc
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hc
  have bound := (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨_,_,_,_,h.rows i _ _ _ hi (List.getElem?_eq_getElem (h.count ▸ bound))
    (List.getElem?_eq_getElem (h.flags ▸ bound))⟩

-- The raw recursor returns the motive applied to the major. Both positions
-- are determined by the list of binders, even with gaps in local depths.
theorem RecursorOpening.Checked.resultType {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (single : b.members = [member]) (n : Names) :
    b.numParams < b.recPrefix ∧ ∃ ds, (member.recursor.translate n b.recFormals).type.stripPis (b.recPrefix+1) =
      some (ds,.app (.bvar (b.recPrefix-b.numParams)) (.bvar 0)) := by
  let ns := declarationNames n b.recFormals
  let xs := r.pre ++ [r.major]
  have ord : OrderedBinders xs := orderedOfLocals h.order
  have size := h.prefixLength single
  have lt : o.params.length < r.pre.length := by simp [pre]
  have atM : xs[o.params.length]? = some r.motive := by simp [xs,List.getElem?_append_left lt,pre]
  have atJ : xs[r.pre.length]? = some r.major := by simp [xs]
  have distinct := ord.increasing.imp (fun lt => Nat.ne_of_lt lt)
  have motive := bindAt distinct (show (xs.map localDepth)[o.params.length]? = some r.motiveDepth by
    simp [List.getElem?_map,atM,motive,localDepth]) (term ns id (localDomain r.motive))
  have major := bindAt distinct (show (xs.map localDepth)[r.pre.length]? = some r.majorDepth by
    simp [List.getElem?_map,atJ,major,localDepth]) (term ns id r.majorType)
  obtain ⟨ds,body⟩ := closedTail ns xs ord.locals (.app (term ns id r.motive) (term ns id r.major))
  change bindLocals _ (term ns id r.motive) = _ at motive
  change bindLocals _ (term ns id r.major) = _ at major
  rw [bindApp,motive,major] at body
  have cl := closePiEq (fun _ _ _ _ _ => id) h.close ns id Function.injective_id
  rw [o.count,size] at lt
  refine ⟨lt,ds,?_⟩
  change (term ns id member.recursor.type).stripPis _ = _
  rw [cl]
  simpa [xs,size,o.count,term] using body

end VLean.Core.Families
