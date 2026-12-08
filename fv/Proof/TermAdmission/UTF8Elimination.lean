/- IsValidUTF8 has an informative List Char field. The checked constructor
telescope therefore cannot mark its unindexed Prop elimination as large. -/
import Proof.TermAdmission.StringSingletonReads
import Proof.TermAdmission.OrReplayShape
import Proof.TermAdmission.ListReplay

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.StringCertificate.UTF8
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (Name listName charName)
open ReservedListShape (instPlug plugId lgetSingle noPiRed)
open ReservedOrShape (readApp readPi readConst)
open Core.Families.Example (plug)

private theorem sortStuck {Γ : Context} {u : Level} {out : Expr}
    (h : Core.Red Γ.1 Γ.2 (.sort u) out) : False := by
  have d : Recursive.Full Γ.1 Γ.2 (.red (.sort u) out) := h
  clear h
  generalize he : Core.Recursive.Fact.red (.sort u) out = fact at d
  induction d generalizing out with
  | step _ row _ ih =>
    cases he
    cases row with
    | core row =>
      cases row with
      | reduce r => cases r
      | base row => cases row with | red_trans _ _ _ red _ _ => exact ih _ red rfl
    | iota row => cases row <;>
      (have sp := (show RecursorRows.Prefix _ _ _ _ from by assumption).2.2.1; cases sp)
    | lift row => cases row with | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ => cases fire.1
    | ind row => cases row with | red_quot_ind _ _ _ _ _ _ _ _ fire _ => cases fire.1

private def L : Level := .succ .zero
private def U : Level := .succ (.param 0)

private theorem instantiateLevel {u : Level} (h : LInstLS U [.zero] u) : u = L := by
  cases h with
  | linstls_skip _ _ bad => contradiction
  | linstls_succ _ _ _ h =>
    cases h with
    | linstls_skip _ _ bad => contradiction
    | linstls_param _ _ _ hit => simp [L,(lgetSingle hit).2]

private theorem instantiateListType {out : Expr}
    (h : LInstS (.pi (.sort U) (.sort U)) [.zero] out) :
    out = .pi (.sort L) (.sort L) := by
  cases h with
  | linsts_skip _ _ _ bad => contradiction
  | linsts_pi _ _ _ _ _ _ dom cod =>
    have sort {e : Expr} (s : LInstS (.sort U) [.zero] e) : e = .sort L := by
      cases s with
      | linsts_skip _ _ _ bad => contradiction
      | linsts_sort _ _ _ _ u => rw [instantiateLevel u]
    rw [sort dom,sort cod]

private abbrev ListType (G : Context) (l : Nat) : Prop :=
  ∀ arity t q, G.1.constType l arity t q → t = .pi (.sort U) (.sort U)

private theorem listCheck {G : Context} {l : Nat} {t : Expr}
    (lookup : ListType G l) (check : Core.Check G.1 G.2 (.const l [.zero]) t) :
    t = .pi (.sort L) (.sort L) := by
  cases check with
  | step _ row reads =>
    cases row with
    | core row =>
      cases row with
      | base row =>
        cases row with
        | check_const _ _ _ _ _ _ _ hit inst _ =>
          exact instantiateListType (lookup _ _ _ hit ▸ inst)

private theorem listCharCheck {G : Context} {l c : Nat} {t : Expr}
    (lookup : ListType G l) (check : Core.Check G.1 G.2 (.app (.const l [.zero]) (.const c [])) t) :
    t = .sort L := by
  have invert {ft a b out : Expr} (h : Core.Check G.1 G.2 (.const l [.zero]) ft)
      (head : ft = .pi a b ∨ Core.Red G.1 G.2 ft (.pi a b))
      (s : Inst b [.const c []] 0 out) : out = .sort L := by
    rw [listCheck lookup h] at head
    rcases head with e | bad
    · obtain ⟨_,rfl⟩ := Expr.pi.inj e
      exact (instPlug s).trans rfl
    · exact (noPiRed bad).elim
  cases check with
  | step _ row reads =>
    cases row with
    | core row =>
      cases row with
      | base row =>
        cases row with
        | check_app _ _ _ _ _ _ _ h pi _ _ inst _ =>
          exact invert (reads _ h) (pi.imp id (reads _)) inst
        | check_app_open _ _ _ _ _ _ _ h pi _ _ _ inst _ =>
          exact invert (reads _ h) (pi.imp id (reads _)) inst

private theorem listCharSort {G : Context} {l c : Nat} {u : Level}
    (lookup : ListType G l) (h : HasSort G (.app (.const l [.zero]) (.const c [])) u) :
    u = L := by
  obtain ⟨t,check,red⟩ := h
  rw [listCharCheck lookup check] at red
  exact red.elim (fun h => Expr.sort.inj h.symm) (fun h => (sortStuck h).elim)

private theorem readLevelZero {ns : Names} {u : Level} (eq : level ns u = .zero) :
    u = .zero := by cases u <;> first | rfl | contradiction

private theorem readList {ns : Names} {e : Expr}
    (eq : term ns id e = .const listName [.zero]) :
    ∃ l, e = .const l [.zero] ∧ ns.constant l = listName := by
  cases e <;> try contradiction
  rename_i l us
  obtain ⟨key,lv⟩ := ConLeche.Expr.const.inj eq
  cases us with
  | nil => contradiction
  | cons u tail =>
    have single := List.cons.inj lv
    obtain rfl : tail = [] := List.map_eq_nil_iff.mp single.2
    exact ⟨l,by rw [readLevelZero single.1],key⟩

private theorem listLookup {V : Type _} [ConLeche.SetTheory V] {prior Γ n a base b m roles}
    (s : HistoryModel V prior Γ n a base) (one : b.members = [m])
    (former : n.constant m.former.index = CertificateSingleton.Pin.utf8.key)
    (keep : Keeps environment s.env) {l : Nat} (name : n.constant l = listName) :
    ListType (withTypes (withColumns Γ b roles) b roles b.formers) l := by
  intro ar t q hit
  change Γ.1.constType l ar t q ∨ _ at hit
  rcases hit with old | ⟨e,mem,eq,_,_⟩
  · obtain ⟨ci,loc,_,_,ty⟩ := s.agreements.environment.typeLookup _ _ _ _ old
    have checked : environment.find? listName =
        some SmallBasis.listFormer := by decide
    rw [name,keep _ _ checked] at loc
    obtain rfl := Option.some.inj loc
    have id : term (declarationNames n (familyFormals 1)) id t =
        .forallE (.sort (.succ (.param (.num .anonymous 0)))) (.sort (.succ (.param (.num .anonymous 0)))) :=
      ty.symm
    obtain ⟨d,r,rfl,dt,rt⟩ := readPi id
    have one : d = .sort U ∧ r = .sort U := by
      cases d <;> cases r <;> try contradiction
      rename_i u v
      change ConLeche.Expr.sort (level (declarationNames n (familyFormals 1)) u) = _ at dt
      change ConLeche.Expr.sort (level (declarationNames n (familyFormals 1)) v) = _ at rt
      have read (u : Level) (eq : level (declarationNames n (familyFormals 1)) u =
          .succ (.param (.num .anonymous 0))) : u = U := by
        cases u <;> try contradiction
        rename_i v
        have child := ConLeche.Level.succ.inj eq
        cases v <;> try contradiction
        rename_i i
        cases i with
        | zero => rfl
        | succ i =>
          have formals : familyFormals 1 = [.num .anonymous 0] := rfl
          simp [level,declarationNames,formals] at child
      exact ⟨congrArg Expr.sort (read _ (ConLeche.Expr.sort.inj dt)),
        congrArg Expr.sort (read _ (ConLeche.Expr.sort.inj rt))⟩
    rw [one.1,one.2]
  · have sole : e.constant = m.former := by
      simp [Block.formers,one] at mem
      rw [mem]
    rw [sole] at eq
    exact (by have clash := former.symm.trans (eq ▸ name); contradiction : False).elim

private theorem secondDomain {ann G X D B A end' vars ds}
    (opening : Opens ann G true 1 (.pi X (.pi D B)) vars (A :: ds) end')
    (closed : D.lbr = 0) (last : end'.isPi = false) : ds[0]? = some D := by
  cases opening with
  | pi read _ _ _ _ _ _ inst rest =>
    have head := Expr.pi.inj (read.resolve_right (fun h => Bool.noConfusion h.1))
    obtain ⟨_,rfl⟩ := head
    rw [instPlug inst] at rest
    simp only [plug] at rest
    cases rest with
    | nil => contradiction
    | pi head _ _ _ _ _ _ _ _ =>
      have eq := Expr.pi.inj (head.resolve_right (fun h => Bool.noConfusion h.1))
      rw [← eq.1,plugId _ _ _ (Nat.le_of_eq closed)]
      rfl

set_option maxHeartbeats 1500000 in
theorem notLarge {V : Type _} [ConLeche.SetTheory V] {prior Γ n a base b m c roles ann}
    (s : HistoryModel V prior Γ n a base) (keep : Keeps environment s.env)
    (one : b.members = [m]) (fk : n.constant m.former.index = CertificateSingleton.Pin.utf8.key)
    (src : CertificateSingleton.Source .utf8 b m c n)
    (family : IndexedMember roles ann (withColumns Γ b roles) b m) :
    b.large = false := by
  obtain ⟨frame⟩ := family.frame
  have indexFree : m.numIndices = 0 := by
    obtain ⟨u,sp⟩ := src.formerSpine
    have count := family.binderCount sp
    omega
  have prop : (level (declarationNames n b.recFormals) frame.blockLevel).eval (fun _ => 0) = 0 :=
    src.result frame 0
  have nonpos : positive frame.blockLevel = false := by
    cases h : positive frame.blockLevel
    · rfl
    · rw [readLevel] at prop
      change value (fun _ => 0) frame.blockLevel = 0 at prop
      have yes := positiveValue (fun _ => 0) frame.blockLevel h
      omega
  cases large : b.large
  · rfl
  · have erased := frame.eliminates.large.symm.trans large
    simp only [nonpos,src.ctors,List.isEmpty_cons,Bool.false_or,List.length_singleton,
      beq_self_eq_true,Bool.true_and] at erased
    let j : Fin m.ctors.length := ⟨0,by simp [src.ctors]⟩
    obtain ⟨minor,flag,_,atFlag,row⟩ := frame.constructors j
    have truth := List.all_eq_true.mp erased flag (List.mem_of_getElem? atFlag)
    have cEq : m.ctors[j] = c := by simp [j,src.ctors]
    rw [cEq] at row
    obtain ⟨shifted,fields,params,domains,indices,_,_,sorts,opening,typing,_,_⟩ := row.shape
    have dp : params.length = 1 :=
      opening.paramCount.trans (frame.former.paramCount.trans src.params)
    obtain ⟨A,rfl⟩ := List.length_eq_one_iff.mp dp
    have hd := (translatedShift b n id opening.shift).trans src.ctorType
    let ns := declarationNames n b.recFormals
    change term ns id shifted = _ at hd
    obtain ⟨X,Y,rfl,_,readY⟩ := readPi hd
    obtain ⟨D,B,rfl,readD,_⟩ := readPi readY
    obtain ⟨ls,ch,rfl,left,right⟩ := readApp readD
    obtain ⟨l,rfl,lKey⟩ := readList left
    obtain ⟨ch,rfl,_⟩ := readConst right
    have dom : domains[0]? = some (.app (.const l [.zero]) (.const ch [])) := by
      have tel := opening.telescope
      rw [frame.former.paramCount,src.params] at tel
      exact secondDomain tel rfl (appsNotPi rfl _)
    have posDom : 0 < domains.length := (List.getElem?_eq_some_iff.mp dom).choose
    have someSort : ∃ u, sorts[0]? = some u := by
      have pos : 0 < sorts.length := typing.count ▸ posDom
      exact ⟨sorts[0],List.getElem?_eq_getElem pos⟩
    obtain ⟨u,uAt⟩ := someSort
    obtain ⟨formed,_⟩ := typing.formed 0 _ u dom uAt
    have uEq := listCharSort (listLookup s one fk keep lKey) formed
    have fieldsLen := opening.telescope.domainCount
    have fieldSome : ∃ x, fields[0]? = some x := by
      have plen : frame.params.length = 1 := frame.former.paramCount.trans src.params
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,plen] at fieldsLen
      have pos : 0 < fields.length := by omega
      exact ⟨fields[0],List.getElem?_eq_getElem pos⟩
    obtain ⟨x,xAt⟩ := fieldSome
    have none : indices = [] := List.length_eq_zero_iff.mp (opening.indexCount.trans indexFree)
    have would := (typing.visible.mp truth) 0 x u xAt uAt
    simp [none,uEq,L,Level.isZero] at would

end VLean.TermAdmission.StringCertificate.UTF8
