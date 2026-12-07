/- A single unindexed constructor shares its parameters with the former.
A raw opened reference records only named expressions, with all locals
numbered by position. The admitted step supplies the actual typing. -/
import Proof.Families.NamedReplay
import Proof.Families.DeterministicNullary
import Proof.Families.RecursiveFrame

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission NamedReplay
abbrev CE := ConLeche.Expr

def singletonMajor (key : ConLeche.Name) (arity : Nat) (params : List CE) : CE :=
  ConLeche.Expr.mkAppN (.const key ((familyFormals arity).map .param)) params

def singletonMotive (key : ConLeche.Name) (arity : Nat) (params : List CE) (large : Bool) : CE :=
  .fvar params.length (.forallE (singletonMajor key arity params)
    (.sort (if large then .param motiveFormal else .zero)))

def singletonMinor (key : ConLeche.Name) (arity : Nat) (params fields : List CE) (motive : CE) : CE :=
  .fvar (params.length + 1)
    (closePis fields (.app motive (singletonMajor key arity (params ++ fields))))

private theorem positionsAppend {xs ys : List Expr} {r : Nat → Nat}
    (slots : (xs ++ ys).map (r ∘ localDepth) = List.range (xs.length + ys.length)) :
    xs.map (r ∘ localDepth) = List.range xs.length ∧
    ys.map (r ∘ localDepth) = List.range' xs.length ys.length := by
  rw [List.range_eq_range',List.map_append,← List.range'_append] at slots
  have front := congrArg (List.take xs.length) slots
  have first : xs.map (r ∘ localDepth) = List.range' 0 xs.length := by
    simpa only [List.take_left' (List.length_map ..),List.take_left' (List.length_range' ..)] using front
  rw [first,Nat.one_mul,Nat.zero_add] at slots
  exact ⟨List.range_eq_range' ▸ first,List.append_cancel_left slots⟩

private theorem closeNil {A B : Expr} (close : ClosePi Abs A [] B) : B = A := by
  generalize eq : ([] : List Expr) = xs at close
  cases close with
  | close_pi_nil => rfl
  | close_pi_snoc => simp at eq

theorem IndexedFrame.singletonNamed {roles ann Γ b m} (a : IndexedFrame roles ann Γ b m)
    (n : Names) {c : Constructor} (ctors : m.ctors = [c]) (unindexed : m.numIndices = 0)
    {k : Nat} {u : Level} (spine : PiTail m.former.type k (.sort u))
    {ann' : Nat → Option Nat} (n' : Names)
    (wrappers : ∀ i j, n.constant i = n'.constant j → ann i = ann' j)
    {T U : Expr} {ps fs pds ds : List Expr} {tail target : Expr}
    (formerRef : RawOpening ann' 0 T ps pds tail)
    (ctorRef : RawOpening ann' b.numParams U (ps ++ fs) ds target)
    (formerMatch : term (declarationNames n (familyFormals b.numUniverses)) id m.former.type = term n' id T)
    (ctorMatch : term (declarationNames n (familyFormals b.numUniverses)) id c.type = term n' id U)
    (paramPos : ps.map localDepth = List.range b.numParams)
    (fieldPos : fs.map localDepth = List.range' (b.numParams+2) c.numFields)
    (rc : m.recursor.type.fvb = 0) (rr : c.rhs.fvb = 0) :
    let Ps := ps.map (term n' id)
    let Fs := fs.map (term n' id)
    let Mot := singletonMotive (n.constant m.former.index) b.numUniverses Ps b.large
    let Min := singletonMinor (n.constant c.index) b.numUniverses Ps Fs Mot
    let Pre := Ps ++ [Mot, Min]
    (m.recursor.translate n b.recFormals).type =
      closePis Pre (.forallE (singletonMajor (n.constant m.former.index) b.numUniverses Ps) (.app Mot (.bvar 0))) ∧
    term (declarationNames n b.recFormals) id c.rhs =
      closeLams (Pre ++ Fs) (ConLeche.Expr.mkAppN Min Fs) := by
  intro Ps Fs Mot Min Pre
  have ix : a.indices = [] := List.length_eq_zero_iff.mp (a.former.indexCount.trans unindexed)
  let j : Fin m.ctors.length := ⟨0,by simp [ctors]⟩
  obtain ⟨minor,flag,hit,_,cert⟩ := a.constructors j
  have cEq : m.ctors[j] = c := by simp [j,ctors]
  rw [cEq] at cert
  have atMinor : a.minors = [minor] := by
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (a.minorCount.trans (by simp [ctors]))
    change a.minors[0]? = some minor at hit
    rw [hv] at hit
    exact hv.trans (congrArg (fun x => [x]) (Option.some.inj hit))
  obtain ⟨s⟩ := cert.syntax
  have ordAll := orderedOfLocals a.recursor.localOrder
  have ordPre : OrderedBinders a.prefixVars := ordAll.left.left
  obtain ⟨r,ir,positions⟩ := s.positioned n ordPre
  have plen : a.prefixVars.length = b.numParams+2 := by simp [IndexedFrame.prefixVars,atMinor,a.former.paramCount]
  rw [← s.fieldCount] at positions
  change (a.prefixVars ++ s.fields).map (r ∘ localDepth) = _ at positions
  have ⟨prePos,fields⟩ := positionsAppend positions
  have front : (a.params ++ [a.motive,minor]).map (r ∘ localDepth) = List.range (a.params.length+2) := by
    simpa [IndexedFrame.prefixVars,atMinor] using prePos
  have ⟨pPos,tailPos⟩ := positionsAppend front
  have md : r a.motiveDepth = b.numParams := by
    rw [a.former.paramCount] at tailPos
    exact (List.cons.inj tailPos).1
  have nd : r s.minorDepth = b.numParams + 1 := by
    rw [a.former.paramCount,s.kind.localExpr] at tailPos
    exact (List.cons.inj (List.cons.inj tailPos).2).1
  let ns := declarationNames n b.recFormals
  obtain ⟨v,head⟩ := shiftedFormer spine a.former.shift
  have oa := (syntacticOpening ⟨_,_,head⟩ a.former.telescope).rawOpening
  rw [ix,List.append_nil] at oa
  have pars : a.params.map (term ns r) = Ps :=
    (RawOpening.translateUnique (n := ns) (n' := n') wrappers oa formerRef
      ((translatedShift b n r a.former.shift).trans formerMatch)
      (by rw [pPos,a.former.paramCount]; exact paramPos.symm) rfl).1
  have psLength : ps.length = a.params.length := by
    have := congrArg List.length paramPos
    simpa [a.former.paramCount] using this
  have noIdx : s.indices = [] := List.length_eq_zero_iff.mp (s.indexCount.trans unindexed)
  rw [← a.former.paramCount] at ctorRef
  have fieldEq : s.fields.map (term ns r) = Fs := by
    apply s.alignFields n n' r id wrappers ctorRef ctorMatch _ psLength pars
    change List.map (r ∘ localDepth) (a.params ++ s.fields) = List.map localDepth (ps ++ fs)
    rw [List.map_append,List.map_append,pPos,a.former.paramCount,fields,plen,s.fieldCount,paramPos,fieldPos]
  have major : term ns r a.majorType = singletonMajor (n.constant m.former.index) b.numUniverses Ps := by
    unfold IndexedFrame.majorType apps
    rw [ix,List.append_nil,RecursorProof.translateApps,pars]
    simp only [term,show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n]
    rfl
  have motType : a.motiveType = .pi a.majorType (.sort (if b.large then .param 0 else .zero)) := by
    have h : ClosePi Abs (.pi a.majorType (.sort (if b.large then .param 0 else .zero))) a.indices a.motiveType :=
      a.recursor.motiveShape
    rw [ix] at h
    exact closeNil h
  have mot : term ns r a.motive = Mot := by
    simp only [IndexedFrame.motive,term,motType,major,md,Mot,singletonMotive]
    have plen : Ps.length = b.numParams := by simp [Ps,psLength,a.former.paramCount]
    rw [plen]
    cases h : b.large <;> simp [h,ns,level,declarationNames,Block.recFormals]
  have min : term ns r minor = Min := by
    rw [s.kind.localExpr]
    change ConLeche.Expr.fvar (r s.minorDepth) (term ns r s.minorType) = _
    rw [nd,show term ns r s.minorType = _ from s.minorType_eq n r ir,closePis_names,noIdx,
      List.map_nil,List.map_append,pars,fieldEq]
    change .fvar (b.numParams + 1) (closePis Fs (.app (term ns r a.motive)
      (singletonMajor (n.constant c.index) b.numUniverses (Ps ++ Fs)))) = Min
    rw [mot]
    have plen : Ps.length = b.numParams := by simp [Ps,psLength,a.former.paramCount]
    simp only [Min,singletonMinor,plen]
  have pre : a.prefixVars.map (term ns r) = Pre := by
    simp only [Pre,IndexedFrame.prefixVars,atMinor,List.map_append,List.map_cons,List.map_nil,pars,mot,min]
  constructor
  · have ne : r a.motiveDepth ≠ r a.majorDepth := by
      intro eq
      have raw := ir eq
      have h := ordAll.increasing
      change ((a.prefixVars ++ a.indices ++ [a.major]).map localDepth).Pairwise (· < ·) at h
      rw [ix,List.append_nil,List.map_append,List.pairwise_append] at h
      have mem : a.motiveDepth ∈ a.prefixVars.map localDepth := by simp [IndexedFrame.prefixVars,IndexedFrame.motive,localDepth]
      have lt := h.2.2 _ mem (localDepth a.major) (by simp)
      change a.motiveDepth < a.majorDepth at lt
      omega
    rw [a.readRecursorType n r ir rc,ix,List.append_nil,List.map_append,List.map_singleton,pre,mot]
    change closePis (Pre ++ [.fvar (r a.majorDepth) (term ns r a.majorType)])
      (.app (ConLeche.Expr.mkAppN Mot []) (.fvar (r a.majorDepth) (term ns r a.majorType))) = _
    change closePis (Pre ++ [.fvar (r a.majorDepth) (term ns r a.majorType)])
      (.app Mot (.fvar (r a.majorDepth) (term ns r a.majorType))) = _
    have plen : Ps.length = r a.motiveDepth := by simp [Ps,psLength,a.former.paramCount,md]
    simp only [closePis,List.foldr_append,List.foldr_cons,List.foldr_nil,
      major,ConLeche.Expr.abstract1,Mot,singletonMotive,plen,ne,ite_false,ite_true]
  · rw [s.readEquation n r ir rr,List.map_append]
    change closeLams (a.prefixVars.map (term ns r) ++ s.fields.map (term ns r))
      (ConLeche.Expr.mkAppN (term ns r minor) (s.fields.map (term ns r))) = _
    rw [pre,fieldEq,min]

theorem RecursiveMember.frameWithCount {roles ann Γ b m} (h : RecursiveMember roles ann Γ b m) :
    ∃ a : RecursiveFrame roles ann Γ b m, a.recursion.length = m.ctors.length := by
  obtain ⟨result,l,ps,is,pds,ids,minors,d,e,t,r,mt,erasure,recursion,former,elim,nm,ne,nr,any,ctors,rec⟩ := h.shape
  refine ⟨⟨ps,is,pds,ids,minors,d,e,mt,t,r,result,l,erasure,recursion,any,former,elim,nm,rec,?_⟩,nr⟩
  intro j
  have ml : j.val < minors.length := by rw [nm]; exact j.isLt
  have el : j.val < erasure.length := by rw [ne]; exact j.isLt
  have rl : j.val < recursion.length := by rw [nr]; exact j.isLt
  exact ⟨minors[j.val],erasure[j.val],List.getElem?_eq_getElem ml,List.getElem?_eq_getElem el,
    recursion[j.val],List.getElem?_eq_getElem rl,
    ctors j m.ctors[j] _ _ _ (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem ml)
      (List.getElem?_eq_getElem el) (List.getElem?_eq_getElem rl)⟩

/-- The recursive presentation of a singleton cannot set its recursive
flag if none of its admitted field domains refers to the former. -/
theorem RecursiveFrame.singletonNoRec {roles ann Γ b m} (a : RecursiveFrame roles ann Γ b m)
    (n : Names) (inj : Function.Injective n.constant) {c : Constructor} (ctors : m.ctors = [c])
    (length : a.recursion.length = 1)
    {k : Nat} {u : Level} (spine : PiTail m.former.type k (.sort u)) (count : k = b.numParams)
    {ann' : Nat → Option Nat} (n' : Names)
    (wrappers : ∀ i j, n.constant i = n'.constant j → ann i = ann' j)
    {T U : Expr} {ps fs pds qds fds : List Expr} {tail target : Expr}
    (formerRef : RawOpening ann' 0 T ps pds tail)
    (ctorRef : RawOpening ann' b.numParams U (ps ++ fs) (qds ++ fds) target)
    (qLen : qds.length = b.numParams)
    (formerMatch : term (declarationNames n (familyFormals b.numUniverses)) id m.former.type = term n' id T)
    (ctorMatch : term (declarationNames n (familyFormals b.numUniverses)) id c.type = term n' id U)
    (paramPos : ps.map localDepth = List.range b.numParams)
    (fieldPos : fs.map localDepth = List.range' (b.numParams+2) c.numFields)
    (noRec : ∀ d ∈ fds, (term n' id d).nestOcc [n.constant m.former.index] 0 0 = false) :
    b.recursive = false := by
  let ns := declarationNames n b.recFormals
  obtain ⟨v,head⟩ := shiftedFormer spine a.former.shift
  have raw := syntacticOpening ⟨_,_,head⟩ a.former.telescope
  have idx : a.indices = [] := by
    have len := (raw.sortSpine head a.former.resultSort).1
    rw [List.length_append,a.former.paramCount, count] at len
    exact List.length_eq_zero_iff.mp (by omega)
  let j : Fin m.ctors.length := ⟨0,by simp [ctors]⟩
  obtain ⟨minor,erase,_,_,flag,atFlag,cert⟩ := a.constructors j
  have cEq : m.ctors[j] = c := by simp [j,ctors]
  rw [cEq] at cert
  obtain ⟨shifted,fields,q,domains,ri,hyps,calls,walked,rf,md,mt,sorts,opening,_,fold,_,_,_⟩ := cert.shape
  let pre := a.params ++ Expr.fvar a.motiveDepth a.motiveType :: a.minors
  have order : OrderedBinders pre := (orderedOfLocals a.recursor.localOrder).left.left
  obtain ⟨r,_,all⟩ := OrderedBinders.positions n (order.join opening.fieldOrder)
  rw [List.length_append] at all
  have ⟨prePos,fieldSlots⟩ := positionsAppend all
  have preHead : ((a.params ++ (Expr.fvar a.motiveDepth a.motiveType :: a.minors)).map (r ∘ localDepth)) =
      List.range (a.params.length + (Expr.fvar a.motiveDepth a.motiveType :: a.minors).length) := by
    simpa only [pre,List.length_append] using prePos
  have ⟨aPos,_⟩ := positionsAppend preHead
  have preLen : pre.length = b.numParams+2 := by simp [pre,a.former.paramCount,a.minorCount,ctors]
  have oa := raw.rawOpening
  rw [idx,List.append_nil] at oa
  have pars : a.params.map (term ns r) = ps.map (term n' id) :=
    (RawOpening.translateUnique (n := ns) (n' := n') wrappers oa formerRef
      ((translatedShift b n r a.former.shift).trans formerMatch)
      (by rw [aPos,a.former.paramCount]; exact paramPos.symm) rfl).1
  have psLength : ps.length = a.params.length := by
    have eq := congrArg List.length paramPos
    simpa [a.former.paramCount] using eq
  have psAgree : ((a.params ++ fields).take a.params.length).map (term ns r) =
      ((ps ++ fs).take a.params.length).map (term n' id) := by
    rw [List.take_append_length,pars]
    conv => rhs; rw [← psLength,List.take_append_length]
  have slots : (a.params ++ fields).map (r ∘ localDepth) = (ps ++ fs).map (id ∘ localDepth) := by
    change (a.params ++ fields).map (r ∘ localDepth) = (ps ++ fs).map localDepth
    rw [List.map_append,List.map_append,aPos,a.former.paramCount,fieldSlots,preLen,opening.fieldCount,paramPos,fieldPos]
  rw [← a.former.paramCount] at ctorRef
  have idom := (RawOpening.translateUnique (n := ns) (n' := n') wrappers opening.telescope.rawOpening ctorRef
      ((translatedShift b n r opening.shift).trans ctorMatch) slots psAgree).2.1
  have dl : domains.map (term ns r) = fds.map (term n' id) := by
    rw [List.map_append,List.map_append] at idom
    have left : (q.map (term ns r)).length = a.params.length := by simp [opening.paramCount]
    have right : (qds.map (term n' id)).length = a.params.length := by simp [qLen,a.former.paramCount]
    calc
      _ = ((q.map (term ns r)) ++ domains.map (term ns r)).drop a.params.length := by
        rw [← left,List.drop_append_length]
      _ = ((qds.map (term n' id)) ++ fds.map (term n' id)).drop a.params.length := congrArg _ idom
      _ = _ := by rw [← right,List.drop_append_length]
  have off : flag = false := fold.flagOff ns inj r (fun d hd => by
    have hit := List.mem_map_of_mem (f := term ns r) hd
    rw [dl] at hit
    obtain ⟨rd,mem,eq⟩ := List.mem_map.mp hit
    rw [← eq]
    exact noRec rd mem)
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp length
  change a.recursion[0]? = some flag at atFlag
  rw [hx] at atFlag
  have xf : x = false := (Option.some.inj atFlag).trans off
  rw [a.recursive,hx,xf]
  rfl

end VLean.Core.Families
