import Proof.K.Nested.Generator.Rules

/-! The generated constructors (buses 355, 356 and 373), the walk over the
classes (bus 370) and the generator input itself (bus 371). The constructors of
a class are read off the con-leche block and view through `pubMajors`, whose
value the external bus 349 supplies. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl Expressions Core
open Core.Families.Nested.PublicCheck
open CoreSoundness
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {C : Cert}

private theorem mapM_getElem {α β : Type} {f : α → Option β} {l : List α} {ys : List β}
    (mapped : l.mapM f = some ys) {i : Nat} {y : β} (at_ : ys[i]? = some y) : ∃ a ∈ l, f a = some y := by
  induction l generalizing ys i with
  | nil =>
    obtain rfl : [] = ys := by simpa using mapped
    simp at at_
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨z, value, zs, rest, rfl⟩ := mapped
    cases i with
    | zero => exact ⟨a, .head _, by simpa using value.trans at_⟩
    | succ i =>
      obtain ⟨b, mem, same⟩ := ih rest (i := i) (by simpa using at_)
      exact ⟨b, .tail _ mem, same⟩

private theorem mapM_of_getElem {α β : Type} {f : α → Option β} {l : List α} {ys : List β}
    (length : ys.length = l.length)
    (each : ∀ (i : Nat) a, l[i]? = some a → ∃ y, ys[i]? = some y ∧ f a = some y) : l.mapM f = some ys := by
  induction l generalizing ys with
  | nil => simp [List.length_eq_zero_iff.mp length]
  | cons a l ih =>
    obtain ⟨y, first_, value⟩ := each 0 a rfl
    cases ys with
    | nil => simp at length
    | cons z ys =>
      obtain rfl : z = y := by simpa using first_
      have rest := ih (ys := ys) (by simpa using length) fun i b at_ => by
        simpa using each (i + 1) b (by simpa using at_)
      simp [List.mapM_cons, value, rest]

/-! ## Constructors of the class majors -/

/-- A member class carries the member's constructors. -/
theorem major_member {fe : ConLeche.FEnv} {p : ConLeche.BlockShape} {ps : List ConLeche.Expr}
    {rd : ConLeche.ClassRead} {Ms : List ConLeche.TargetMajor} {i t : Nat} {M : ConLeche.TargetMajor}
    (majors : pubMajors fe p ps rd = some Ms) (at_ : Ms[i]? = some M) (member : M.member = some t) :
    ∃ m, p.members[t]? = some m ∧ M.ctors = m.ctors := by
  obtain ⟨a, _, value⟩ := mapM_getElem majors at_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at value
  obtain ⟨key, _, value⟩ := value
  rw [pubMajor] at value
  split at value
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at value
    obtain ⟨m, there, value⟩ := value
    split at value
    · obtain rfl := Option.some.inj value
      obtain rfl := Option.some.inj member
      exact ⟨m, there, rfl⟩
    · cases value
  · split at value
    · cases value
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at value
      obtain ⟨⟨np, cs⟩, _, value⟩ := value
      dsimp only at value
      split at value
      · simp only [Option.bind_eq_some_iff] at value
        obtain ⟨_, _, value⟩ := value
        obtain rfl := Option.some.inj value
        cases member
      · cases value

private theorem targetCtorsOf_stored {view : ConLeche.Env} {I : ConLeche.Name} {np : Nat}
    {cs : List (ConLeche.ConstantVal × Nat)}
    (ctors : ConLeche.targetCtorsOf (ConLeche.mkFEnv view) I = some (np, cs)) :
    ∀ q ∈ cs, ∃ np' parent, view.find? q.1.name = some (.ctorInfo q.1 np' q.2 parent) := by
  intro q mem
  simp only [ConLeche.targetCtorsOf, ConLeche.nestContainer, ConLeche.mkFEnv_find?] at ctors
  split at ctors
  · rename_i caps _
    have listed : q ∈ (caps.ctors.filterMap fun n =>
        (view.find? n).bind (ConLeche.nestCtorEntry I)).map fun e => (e.1, e.2.2) := by
      split at ctors
      · cases ctors
        cases mem
      · cases ctors
        exact mem
    obtain ⟨e, entry, rfl⟩ := List.mem_map.mp listed
    obtain ⟨n, _, entry⟩ := List.mem_filterMap.mp entry
    obtain ⟨ci, found, entry⟩ := Option.bind_eq_some_iff.mp entry
    cases ci with
    | ctorInfo cv np' nF parent =>
      have name := ConLeche.Env.find?_name found
      simp only [ConLeche.nestCtorEntry] at entry
      split at entry
      · split at entry
        · split at entry
          · obtain rfl := Option.some.inj entry
            exact ⟨np', parent, by rw [← found]; exact congrArg view.find? name⟩
          · cases entry
        · cases entry
      · cases entry
    | _ => cases entry
  · cases ctors

/-- The constructors of an outside class are stored in the view under their names. -/
theorem major_outside {view : ConLeche.Env} {p : ConLeche.BlockShape} {ps : List ConLeche.Expr}
    {rd : ConLeche.ClassRead} {Ms : List ConLeche.TargetMajor} {i : Nat} {M : ConLeche.TargetMajor}
    (majors : pubMajors (ConLeche.mkFEnv view) p ps rd = some Ms) (at_ : Ms[i]? = some M)
    (outside : M.member = none) :
    ∀ q ∈ M.ctors, ∃ np parent, view.find? q.1.name = some (.ctorInfo q.1 np q.2 parent) := by
  obtain ⟨a, _, value⟩ := mapM_getElem majors at_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at value
  obtain ⟨key, _, value⟩ := value
  rw [pubMajor] at value
  split at value
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at value
    obtain ⟨m, there, value⟩ := value
    split at value
    · obtain rfl := Option.some.inj value
      cases outside
    · cases value
  · split at value
    · cases value
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at value
      obtain ⟨⟨np, cs⟩, stored, value⟩ := value
      dsimp only at value
      split at value
      · simp only [Option.bind_eq_some_iff] at value
        obtain ⟨_, _, value⟩ := value
        obtain rfl := Option.some.inj value
        exact targetCtorsOf_stored stored
      · cases value

/-! ## Field kinds -/

private theorem bit_eq {b : Bool} : (0 = Occur.bit b → b = false) ∧ (1 = Occur.bit b → b = true) := by
  cases b <;> decide

/-- `NpFieldsOf`: from field `l` on, the opened fields have the recorded kinds,
at the inductive hypotheses of slot `s`. -/
theorem npFieldsOf_of_request (S : Setting key params pvs heights traces events d block first C)
    {i j s fvs l : F} (sent : Unit events 355 [block, first, i, j, s, fvs, l])
    {x : ConLeche.ClassCtor} (at_ : C.ctor i.val j.val = some x)
    {n : Nat} {ctor' : ConLeche.Name} {ihs : List (Nat × Nat)}
    (slot : C.read.slots[s.val]? = some (.minor n ctor' ihs)) (ctor : ConLeche.Name) :
    ConLeche.classFieldsOf (m := Except ConLeche.CheckError) C.shape ctor ihs l.val
      ((readA C d traces fvs).drop l.val) = .ok (x.kinds.drop l.val) := by
  induction rank : 2 ^ 28 - l.val using Nat.strong_induction_on generalizing l with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [fieldsNil, fieldsOrd, fieldsRec])
      (by simp [buses]) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · simp only [fieldsNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      obtain ⟨_, x', _, at', _, _, _, kinds, _⟩ := S.reads.genCtor (show Unit events 234 [cell r.cur 65,
          cell r.cur 75, cell r.cur 72, cell r.cur 133, cell r.cur 88, cell r.cur 136, cell r.cur 112,
          cell r.cur 121, cell r.cur 85] from live.request (bus := 234) (message := [c 65, c 75, c 72,
          c 133, c 88, c 136, c 112, c 121, c 85]) (by decide))
      obtain rfl : x' = x := Option.some.inj (at'.symm.trans at_)
      obtain ⟨length, bound⟩ := (show (readA C d traces (cell r.cur 78)).length = (cell r.cur 82).val ∧
          (cell r.cur 82).val < 2 ^ 28 from array_length S.store live (start := 78) (by decide))
      have opened := le_of_split live bound (value := c 82 *ₑ k (-1) +ₑ c 130) (lo := 142)
        (y := (cell r.cur 130)) (by decide) (by simp only [total]; grind)
      have fields := le_of_split live (live.natBound (col := 136) (by decide)) (value :=
          c 130 +ₑ c 136 *ₑ k (-1)) (lo := 144)
        (y := (cell r.cur 130)) (by decide) (by simp only [total]; grind)
      rw [List.drop_eq_nil_of_le (by rw [length]; exact opened),
        List.drop_eq_nil_of_le (by rw [kinds]; exact fields)]
      rfl
    · simp only [fieldsOrd, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 97) (by decide))
      have rest := ih _ (by rw [← rank, val_succ small]; omega) (show Unit events 355 [cell r.cur 65,
          cell r.cur 87, cell r.cur 72, cell r.cur 100, cell r.cur 109, cell r.cur 90,
          1 + cell r.cur 97] from live.request (bus := 355) (message := [c 65, c 87, c 72, c 100, c 109,
          c 90, k 1 +ₑ c 97]) (by decide)) rfl
      obtain ⟨x', y, at', kind, code⟩ := S.reads.kind (show Unit events 235 [cell r.cur 65,
          cell r.cur 87, cell r.cur 72, cell r.cur 100, cell r.cur 97, 0, cell r.cur 103,
          cell r.cur 106] from live.request (bus := 235) (message := [c 65, c 87, c 72, c 100, c 97,
          k 0, c 103, c 106]) (by decide))
      obtain rfl : x' = x := Option.some.inj (at'.symm.trans at_)
      obtain rfl := code.1 rfl
      obtain ⟨_, _, ihs', slot', hits, _⟩ := npIhScan_of_request S (show Unit events 354 [cell r.cur 65,
          cell r.cur 87, cell r.cur 109, cell r.cur 97, 0, 0, 0] from live.request (bus := 354)
          (message := [c 65, c 87, c 109, c 97, k 0, k 0, k 0]) (by decide))
      obtain ⟨-, -, rfl⟩ : _ ∧ _ ∧ ihs' = ihs := by
        simpa using slot'.symm.trans slot
      have field := S.helpers.get (show Unit events 8 [cell r.cur 90, cell r.cur 97, cell r.cur 75] from
          live.request (bus := 8) (message := [c 90, c 97, c 75]) (by decide))
      have occurs := bit_eq.1 (S.helpers.occurs (show Unit events 181 [cell r.cur 112, cell r.cur 65, 0,
          0, 0] from live.request (bus := 181) (message := [c 112, c 65, k 0, k 0, k 0]) (by decide)))
      have opened := Tele.fvar_at C.names S.store live (start := 75) (type := 112)
        (index := c 84) (by decide) (by decide) (by decide) (by decide)
      change readE C d traces (cell r.cur 75) = .fvar _ (readE C d traces (cell r.cur 112)) at opened
      rw [S.reads.members] at occurs
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp field
      obtain ⟨inside', value'⟩ := List.getElem?_eq_some_iff.mp kind
      rw [val_succ small] at rest
      rw [List.drop_eq_getElem_cons inside, List.drop_eq_getElem_cons inside', value, value', opened,
        ConLeche.classFieldsOf]
      have none_ := List.length_eq_zero_iff.mp hits
      rw [show (0 : F).val = 0 from rfl, List.drop_zero] at none_
      simp only [ConLeche.Expr.fvarTypeD, occurs, none_, rest]
      rfl
    · simp only [fieldsRec, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 97) (by decide))
      have rest := ih _ (by rw [← rank, val_succ small]; omega) (show Unit events 355 [cell r.cur 65,
          cell r.cur 87, cell r.cur 72, cell r.cur 100, cell r.cur 119, cell r.cur 90,
          1 + cell r.cur 97] from live.request (bus := 355) (message := [c 65, c 87, c 72, c 100, c 119,
          c 90, k 1 +ₑ c 97]) (by decide)) rfl
      obtain ⟨x', y, at', kind, code⟩ := S.reads.kind (show Unit events 235 [cell r.cur 65,
          cell r.cur 87, cell r.cur 72, cell r.cur 100, cell r.cur 97, 1, cell r.cur 122,
          cell r.cur 125] from live.request (bus := 235) (message := [c 65, c 87, c 72, c 100, c 97,
          k 1, c 122, c 125]) (by decide))
      obtain rfl : x' = x := Option.some.inj (at'.symm.trans at_)
      obtain rfl := code.2 rfl
      obtain ⟨_, _, ihs', slot', hits, head⟩ := npIhScan_of_request S
          (show Unit events 354 [cell r.cur 65, cell r.cur 87, cell r.cur 119, cell r.cur 97, 0, 1,
          cell r.cur 122] from live.request (bus := 354) (message := [c 65, c 87, c 119, c 97, k 0, k 1,
          c 122]) (by decide))
      obtain ⟨-, -, rfl⟩ : _ ∧ _ ∧ ihs' = ihs := by
        simpa using slot'.symm.trans slot
      have field := S.helpers.get (show Unit events 8 [cell r.cur 90, cell r.cur 97, cell r.cur 75] from
          live.request (bus := 8) (message := [c 90, c 97, c 75]) (by decide))
      have occurs := bit_eq.2 (S.helpers.occurs (show Unit events 181 [cell r.cur 128, cell r.cur 65, 0,
          0, 1] from live.request (bus := 181) (message := [c 128, c 65, k 0, k 0, k 1]) (by decide)))
      have tele := S.helpers.piAll (show Unit events 201 [cell r.cur 128, cell r.cur 125,
          cell r.cur 103, cell r.cur 110] from live.request (bus := 201) (message := [c 128, c 125,
          c 103, c 110]) (by decide))
      have opened := Tele.fvar_at C.names S.store live (start := 75) (type := 128)
        (index := c 84) (by decide) (by decide) (by decide) (by decide)
      change readE C d traces (cell r.cur 75) = .fvar _ (readE C d traces (cell r.cur 128)) at opened
      rw [S.reads.members] at occurs
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp field
      obtain ⟨inside', value'⟩ := List.getElem?_eq_some_iff.mp kind
      rw [val_succ small] at rest
      rw [List.drop_eq_getElem_cons inside, List.drop_eq_getElem_cons inside', value, value', opened,
        ConLeche.classFieldsOf]
      obtain ⟨⟨a, t⟩, one⟩ := List.length_eq_one_iff.mp hits
      have target := head (a, t) (by rw [one]; rfl)
      rw [show (0 : F).val = 0 from rfl, List.drop_zero] at one
      dsimp only at target
      subst target
      simp only [ConLeche.Expr.fvarTypeD, occurs, one, rest, tele.1, ← tele.2]
      rfl

/-! ## Constructors -/

/-- The recorded constructor `j` of class `i` is the generated one. -/
def CtorOk (C : Cert) (i j : Nat) : Prop :=
  ∃ M x, C.classes[i]? = some M ∧ C.ctor i j = some x ∧ M.ctors[j]? = some (x.cv, x.nF) ∧
    pubCtorWith C.shape C.read M i (x.cv, x.nF) x.tyN = some x

private theorem ctor_of_parts {i : Nat} {M : ConLeche.TargetMajor} {x : ConLeche.ClassCtor} {s n : Nat}
    {ihs : List (Nat × Nat)} {fvs : List ConLeche.Expr} {body : ConLeche.Expr}
    (inst : ConLeche.instPisWith M.ds (ConLeche.targetCtorAt M x.cv) = some x.tyD)
    (slot : ConLeche.classMinorSlot (m := Except ConLeche.CheckError) C.read i x.cv.name = .ok (s, ihs))
    (opened : ConLeche.openPisAtFvars x.nF x.tyN n = some (fvs, body)) (depth : n =
        C.shape.nP + C.shape.k)
    (kinds : ConLeche.classFieldsOf (m := Except ConLeche.CheckError) C.shape x.cv.name ihs 0 fvs =
      .ok x.kinds) :
    pubCtorWith C.shape C.read M i (x.cv, x.nF) x.tyN = some x := by
  subst depth
  simp only [pubCtorWith, inst, slot, opened, kinds, Except.toOption, Option.bind_eq_bind,
    Option.bind_some]
  rfl

/-- `NpCtorGen`: constructor `j` of class `i` is the generated one, for classes
which are the majors of the class reading. -/
theorem npCtorGen_of_request (S : Setting key params pvs heights traces events d block first C)
    (majors : pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes)
    {i j : F} (sent : Unit events 356 [block, first, i, j]) : CtorOk C i.val j.val := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [ctorMember, ctorOutside])
    (by simp [buses]) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [ctorMember, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
    obtain ⟨M, _, class_, _, _, ds, _, _, _, _, isMember, _⟩ := S.reads.cls
        (show Unit events 232 [cell r.cur 65, cell r.cur 109, cell r.cur 81, cell r.cur 180,
        cell r.cur 207, cell r.cur 102, cell r.cur 222, cell r.cur 219, 1 + cell r.cur 252,
        cell r.cur 213, cell r.cur 112] from live.request (bus := 232) (message := [c 65, c 109, c 81,
        c 180, c 207, c 102, c 222, c 219, k 1 +ₑ c 252, c 213, c 112]) (by decide))
    obtain ⟨M', x, class', at_, listed, name, nF, _, tyD, tyN⟩ := S.reads.genCtor
        (show Unit events 234 [cell r.cur 65, cell r.cur 109, cell r.cur 81, cell r.cur 204,
        cell r.cur 228, cell r.cur 216, cell r.cur 255, cell r.cur 264, cell r.cur 225] from
        live.request (bus := 234) (message := [c 65, c 109, c 81, c 204, c 228, c 216, c 255, c 264,
        c 225]) (by decide))
    obtain rfl : M' = M := Option.some.inj (class'.symm.trans class_)
    have member := isMember _ (live.natBound (col := 252) (by decide)) rfl
    obtain ⟨m', there, ctors⟩ := major_member majors class_ member
    obtain ⟨m'', cv, there', listed', type⟩ := S.reads.memberCtor (show Unit events 227 [cell r.cur 65,
        cell r.cur 109, cell r.cur 252, cell r.cur 204, cell r.cur 228, cell r.cur 216, cell r.cur 84,
        cell r.cur 93] from live.request (bus := 227) (message := [c 65, c 109, c 252, c 204, c 228,
        c 216, c 84, c 93]) (by decide))
    obtain rfl : m'' = m' := Option.some.inj (there'.symm.trans there)
    obtain ⟨rfl, -⟩ : cv = x.cv ∧ _ := by
      rw [ctors] at listed
      simpa using listed'.symm.trans listed
    have inst := S.helpers.instPis (show Unit events 203 [cell r.cur 102, cell r.cur 93,
        cell r.cur 255] from live.request (bus := 203) (message := [c 102, c 93, c 255]) (by decide))
    obtain ⟨ihs, slot, unique⟩ := npMinorSlot_of_request S (show Unit events 353 [cell r.cur 65,
        cell r.cur 109, cell r.cur 81, cell r.cur 228, cell r.cur 225] from live.request (bus := 353)
        (message := [c 65, c 109, c 81, c 228, c 225]) (by decide))
    obtain ⟨numParams, numMembers, _⟩ := S.reads.header (show Unit events 222 [cell r.cur 65,
        cell r.cur 109, cell r.cur 164, cell r.cur 161, cell r.cur 146, cell r.cur 134, cell r.cur 131,
        cell r.cur 149, cell r.cur 137, cell r.cur 155, cell r.cur 140, cell r.cur 143, cell r.cur 152,
        cell r.cur 158, cell r.cur 167, cell r.cur 173, cell r.cur 128, cell r.cur 170] from
        live.request (bus := 222) (message := [c 65, c 109, c 164, c 161, c 146, c 134, c 131, c 149,
        c 137, c 155, c 140, c 143, c 152, c 158, c 167, c 173, c 128, c 170]) (by decide))
    have opened := S.helpers.opens (show Unit events 202 [cell r.cur 264, cell r.cur 216,
        cell r.cur 131 + cell r.cur 146, cell r.cur 121, cell r.cur 72] from live.request (bus := 202)
        (message := [c 264, c 216, c 131 +ₑ c 146, c 121, c 72]) (by decide))
    have kinds := npFieldsOf_of_request S (show Unit events 355 [cell r.cur 65, cell r.cur 109,
        cell r.cur 81, cell r.cur 204, cell r.cur 225, cell r.cur 121, 0] from live.request (bus := 355)
        (message := [c 65, c 109, c 81, c 204, c 225, c 121, k 0]) (by decide)) at_ slot x.cv.name
    refine ⟨M', x, class_, at_, listed, ctor_of_parts (s := ((cell r.cur 225)).val) (ihs := ihs)
      (n := ((cell r.cur 131) + (cell r.cur 146)).val) (body :=
          readE C d traces (cell r.cur 72)) ?_ ?_ ?_ ?_ kinds⟩
    · rw [ds, tyD, ← inst, ConLeche.targetCtorAt, member, type]
    · rw [name]; exact unique
    · rw [nF, tyN]; exact opened
    · rw [val_add (live.natBound (col := 131) (by decide)) (live.natBound (col := 146) (by decide)),
          numParams, numMembers, Nat.add_comm]
  · simp only [ctorOutside, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
    obtain ⟨M, _, class_, _, lvls, ds, _, _, _, outside, _⟩ := S.reads.cls
        (show Unit events 232 [cell r.cur 77, cell r.cur 103, cell r.cur 93, cell r.cur 174,
        cell r.cur 201, cell r.cur 96, cell r.cur 216, cell r.cur 213, 0, cell r.cur 207,
        cell r.cur 106] from live.request (bus := 232) (message := [c 77, c 103, c 93, c 174, c 201,
        c 96, c 216, c 213, k 0, c 207, c 106]) (by decide))
    obtain ⟨M', x, class', at_, listed, name, nF, _, tyD, tyN⟩ := S.reads.genCtor
        (show Unit events 234 [cell r.cur 77, cell r.cur 103, cell r.cur 93, cell r.cur 198,
        cell r.cur 246, cell r.cur 210, cell r.cur 270, cell r.cur 279, cell r.cur 243] from
        live.request (bus := 234) (message := [c 77, c 103, c 93, c 198, c 246, c 210, c 270, c 279,
        c 243]) (by decide))
    obtain rfl : M' = M := Option.some.inj (class'.symm.trans class_)
    have noMember := outside rfl
    obtain ⟨_, _, stored⟩ := major_outside majors class_ noMember _ (List.mem_of_getElem? listed)
    obtain ⟨cv, stored', levels, type, bound⟩ := S.reads.viewCtor (show Unit events 242 [cell r.cur 77,
        cell r.cur 103, 0, cell r.cur 246, cell r.cur 65, cell r.cur 294, cell r.cur 291,
        cell r.cur 288, cell r.cur 219] from live.request (bus := 242) (message := [c 77, c 103, k 0,
        c 246, c 65, c 294, c 291, c 288, c 219]) (by decide))
    obtain rfl : cv = x.cv := by
      dsimp only at stored
      rw [name, stored'] at stored
      injection stored with stored
      injection stored
    have enough : ((cell r.cur 65)).val ≤ (Arrays.readLevels traces (cell r.cur 201)).length := by
      rw [levels_length S.store live (start := 201) (by decide)]
      exact le_of_split live (live.natBound (col := 65) (by decide)) (value :=
          c 65 *ₑ k (-1) +ₑ c 205) (lo := 303)
        (by decide) (by simp only [total]; grind)
    have special := S.helpers.instantiate (show Unit events 174 [cell r.cur 294, cell r.cur 201,
        cell r.cur 68] from live.request (bus := 174) (message := [c 294, c 201, c 68])
        (by decide)) bound enough
    have inst := S.helpers.instPis (show Unit events 203 [cell r.cur 96, cell r.cur 68,
        cell r.cur 270] from live.request (bus := 203) (message := [c 96, c 68, c 270]) (by decide))
    obtain ⟨ihs, slot, unique⟩ := npMinorSlot_of_request S (show Unit events 353 [cell r.cur 77,
        cell r.cur 103, cell r.cur 93, cell r.cur 246, cell r.cur 243] from live.request (bus := 353)
        (message := [c 77, c 103, c 93, c 246, c 243]) (by decide))
    obtain ⟨numParams, numMembers, _⟩ := S.reads.header (show Unit events 222 [cell r.cur 77,
        cell r.cur 103, cell r.cur 158, cell r.cur 155, cell r.cur 140, cell r.cur 128, cell r.cur 125,
        cell r.cur 143, cell r.cur 131, cell r.cur 149, cell r.cur 134, cell r.cur 137, cell r.cur 146,
        cell r.cur 152, cell r.cur 161, cell r.cur 167, cell r.cur 122, cell r.cur 164] from
        live.request (bus := 222) (message := [c 77, c 103, c 158, c 155, c 140, c 128, c 125, c 143,
        c 131, c 149, c 134, c 137, c 146, c 152, c 161, c 167, c 122, c 164]) (by decide))
    have opened := S.helpers.opens (show Unit events 202 [cell r.cur 279, cell r.cur 210,
        cell r.cur 125 + cell r.cur 140, cell r.cur 115, cell r.cur 84] from live.request (bus := 202)
        (message := [c 279, c 210, c 125 +ₑ c 140, c 115, c 84]) (by decide))
    have kinds := npFieldsOf_of_request S (show Unit events 355 [cell r.cur 77, cell r.cur 103,
        cell r.cur 93, cell r.cur 198, cell r.cur 243, cell r.cur 115, 0] from live.request (bus := 355)
        (message := [c 77, c 103, c 93, c 198, c 243, c 115, k 0]) (by decide)) at_ slot x.cv.name
    refine ⟨M', x, class_, at_, listed, ctor_of_parts (s := ((cell r.cur 243)).val) (ihs := ihs)
      (n := ((cell r.cur 125) + (cell r.cur 140)).val) (body :=
          readE C d traces (cell r.cur 84)) ?_ ?_ ?_ ?_ kinds⟩
    · rw [ds, tyD, ← inst, ConLeche.targetCtorAt, noMember, special, levels, type, lvls]
    · rw [name]; exact unique
    · rw [nF, tyN]; exact opened
    · rw [val_add (live.natBound (col := 125) (by decide)) (live.natBound (col := 140) (by decide)),
          numParams, numMembers, Nat.add_comm]

/-- The recorded constructors of class `i` are as many as the class's, and from
`j` on they are the generated ones. -/
def CtorsFrom (C : Cert) (i j : Nat) : Prop :=
  ∃ M xs, C.classes[i]? = some M ∧ C.ctors[i]? = some xs ∧ xs.length = M.ctors.length ∧
    ∀ j', j ≤ j' → j' < xs.length → CtorOk C i j'

/-- The scan issues a constructor-generation request at every covered
position. This lets a consumer identify the minor-slot column of the
constructor with the index used by the generator. -/
def Visits (events : List Event) (block first : F) (C : Cert) (i start : Nat) : Prop :=
  ∀ j, start ≤ j → ∀ {x}, C.ctor i j = some x →
    ∃ a b : F, a.val = i ∧ b.val = j ∧ Unit events 356 [block, first, a, b]

/-- `NpCtorGenAll`: the constructors of class `i` from `j` on. -/
theorem ctor_scan (S : Setting key params pvs heights traces events d block first C)
    (majors : pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes)
    {i j : F} (sent : Unit events 373 [block, first, i, j]) :
    CtorsFrom C i.val j.val ∧ Visits events block first C i.val j.val := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [ctorgenallNil, ctorgenallCons])
      (by simp [buses]) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [ctorgenallNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
      obtain ⟨M, xs, class_, _, _, _, _, _, size, _, _, _, row, size'⟩ := S.reads.cls
          (show Unit events 232 [cell r.cur 65, cell r.cur 82, cell r.cur 72, cell r.cur 94,
          cell r.cur 118, cell r.cur 75, cell r.cur 133, cell r.cur 130, cell r.cur 124, cell r.cur 127,
          cell r.cur 85] from live.request (bus := 232) (message := [c 65, c 82, c 72, c 94, c 118,
          c 75, c 133, c 130, c 124, c 127, c 85]) (by decide))
      refine ⟨⟨M, xs, class_, row, size'.trans size.symm, fun j' low high => by omega⟩, ?_⟩
      intro j' low x at_
      simp only [Cert.ctor, row, Option.bind_some] at at_
      have high := (List.getElem?_eq_some_iff.mp at_).1
      omega
    · simp only [ctorgenallCons, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 40) (by decide))
      obtain ⟨⟨M, xs, class_, row, size, rest⟩, visits⟩ :=
        ih _ (by rw [← rank, val_succ small]; omega) (show Unit events 373 [cell r.cur 27,
            cell r.cur 37, cell r.cur 34, 1 + cell r.cur 40] from live.request (bus := 373) (message :=
            [c 27, c 37, c 34, k 1 +ₑ c 40]) (by decide)) rfl
      have here := npCtorGen_of_request S majors (show Unit events 356 [cell r.cur 27, cell r.cur 37,
          cell r.cur 34, cell r.cur 40] from live.request (bus := 356) (message := [c 27, c 37, c 34,
          c 40]) (by decide))
      constructor
      · refine ⟨M, xs, class_, row, size, fun j' low high => ?_⟩
        rcases Nat.eq_or_lt_of_le low with rfl | low
        · exact here
        · exact rest j' (by rw [val_succ small]; omega) high
      · intro j' low x at_
        rcases Nat.eq_or_lt_of_le low with rfl | low
        · refine ⟨cell r.cur 34, cell r.cur 40, rfl, rfl, ?_⟩
          exact live.request (bus := 356) (message := [c 27, c 37, c 34, c 40]) (by decide)
        · exact visits j' (by rw [val_succ small]; omega) at_

theorem npCtorGenAll_of_request (S : Setting key params pvs heights traces events d block first C)
    (majors : pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes)
    {i j : F} (sent : Unit events 373 [block, first, i, j]) : CtorsFrom C i.val j.val :=
  (ctor_scan S majors sent).1

/-! ## Classes -/

/-- The recorded former type and constructors of class `i` are the generated ones. -/
def ClassOk (C : Cert) (i : Nat) : Prop :=
  (∃ M ty, C.classes[i]? = some M ∧ C.formerTys[i]? = some ty ∧
    pubFormerTy (ConLeche.mkFEnv C.view) C.shape M = some ty) ∧ CtorsFrom C i 0

/-- `NpGenStep`: the classes from `i` on. -/
theorem class_scan (S : Setting key params pvs heights traces events d block first C)
    (majors : pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes)
    {i : F} (sent : Unit events 370 [block, first, i]) :
    ∀ i', i.val ≤ i' → i' < C.classes.length → ClassOk C i' ∧ Visits events block first C i' 0 := by
  induction rank : 2 ^ 28 - i.val using Nat.strong_induction_on generalizing i with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [genstepNil, genstepStep])
      (by simp [buses]) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [genstepNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl⟩ := msg
      obtain ⟨_, _, _, count, _⟩ := S.reads.header (show Unit events 222 [cell r.cur 65, cell r.cur 72,
          cell r.cur 111, cell r.cur 108, cell r.cur 93, cell r.cur 81, cell r.cur 78, cell r.cur 96,
          cell r.cur 84, cell r.cur 102, cell r.cur 87, cell r.cur 90, cell r.cur 99, cell r.cur 105,
          cell r.cur 114, cell r.cur 120, cell r.cur 75, cell r.cur 117] from live.request (bus := 222)
          (message := [c 65, c 72, c 111, c 108, c 93, c 81, c 78, c 96, c 84, c 102, c 87, c 90, c 99,
          c 105, c 114, c 120, c 75, c 117]) (by decide))
      intro i' low high
      omega
    · simp only [genstepStep, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 72) (by decide))
      have rest := ih _ (by rw [← rank, val_succ small]; omega) (show Unit events 370 [cell r.cur 65,
          cell r.cur 75, 1 + cell r.cur 72] from live.request (bus := 370) (message := [c 65, c 75,
          k 1 +ₑ c 72]) (by decide)) rfl
      have former := npFormerTy_of_request S (show Unit events 357 [cell r.cur 65, cell r.cur 75,
          cell r.cur 72] from live.request (bus := 357) (message := [c 65, c 75, c 72]) (by decide))
      have ctors := ctor_scan S majors (show Unit events 373 [cell r.cur 65,
          cell r.cur 75, cell r.cur 72, 0] from live.request (bus := 373) (message := [c 65, c 75, c 72,
          k 0]) (by decide))
      intro i' low high
      rcases Nat.eq_or_lt_of_le low with rfl | low
      · exact ⟨⟨former, ctors.1⟩, ctors.2⟩
      · exact rest i' (by rw [val_succ small]; omega) high

theorem npGenStep_of_request (S : Setting key params pvs heights traces events d block first C)
    (majors : pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes)
    {i : F} (sent : Unit events 370 [block, first, i]) :
    ∀ i', i.val ≤ i' → i' < C.classes.length → ClassOk C i' :=
  fun i' low high => (class_scan S majors sent i' low high).1

/-! ## The generator input -/

/-- The walked data of the recorded constructors. -/
def Cert.walked (C : Cert) : List (List ConLeche.Expr) := C.ctors.map (·.map (·.tyN))

theorem gen_of_parts (majors : pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read =
    some C.classes)
    (formers : C.formerTys.length = C.classes.length) (rows : C.ctors.length = C.classes.length)
    (classes : ∀ i < C.classes.length, ClassOk C i) (pre : C.gen.prefixBinders = some C.pre) :
    pubGenWithData (ConLeche.mkFEnv C.view) C.shape C.params C.read C.walked = some C.gen := by
  have ctors : pubCtorsWith C.shape C.read C.classes C.walked = some C.ctors := by
    refine mapM_of_getElem (by simpa using rows) fun i a at_ => ?_
    obtain ⟨inside, rfl⟩ : i < C.classes.length ∧ i = a :=
        by simpa using List.getElem?_eq_some_iff.mp at_
    obtain ⟨_, M, xs, class_, row, size, each⟩ := classes i inside
    refine ⟨xs, row, ?_⟩
    simp only [Cert.walked, List.getD_eq_getElem?_getD, class_, List.getElem?_map, row, Option.map_some,
      Option.getD_some, List.length_map, size, ite_true]
    refine mapM_of_getElem (by simp [size]) fun j q at_ => ?_
    have inside : j < xs.length := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simp at this
      omega
    obtain ⟨M', x, class', here, listed, value⟩ := each j (Nat.zero_le _) inside
    obtain rfl : M' = M := Option.some.inj (class'.symm.trans class_)
    have here : xs[j]? = some x := by simpa [Cert.ctor, row] using here
    refine ⟨x, here, ?_⟩
    obtain ⟨left, right⟩ := List.getElem?_zip_eq_some.mp at_
    rw [← Option.some.inj (listed.symm.trans left),
      ← Option.some.inj ((by simp [here] : _ = some x.tyN).symm.trans right)]
    exact value
  have types : C.classes.mapM (pubFormerTy (ConLeche.mkFEnv C.view) C.shape) = some C.formerTys := by
    refine mapM_of_getElem formers fun i M at_ => ?_
    obtain ⟨⟨M', ty, class_, former, value⟩, _⟩ := classes i (List.getElem?_eq_some_iff.mp at_).1
    obtain rfl : M' = M := Option.some.inj (class_.symm.trans at_)
    exact ⟨ty, former, value⟩
  have binders : (ConLeche.ClassGen.mk C.shape.nP C.params C.classes C.formerTys C.read.slots C.ctors
      (ConLeche.structElimLevel C.shape.elim C.shape.large) []).prefixBinders = some C.pre := pre
  simp only [pubGenWithData, majors, ctors, types, binders, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- `NpGen`: the recorded tables are the generator input of the block, its
parameters, the source view and the class reading over the recorded walked data. -/
theorem generated_and_visited (S : Setting key params pvs heights traces events d block first C)
    (sent : Unit events 371 [block, first]) :
    pubGenWithData (ConLeche.mkFEnv C.view) C.shape C.params C.read C.walked = some C.gen ∧
      ∀ i, Visits events block first C i 0 := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [gen]) (by simp [buses]) (by decide)
  obtain rfl := List.mem_singleton.mp among
  simp only [gen, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl⟩ := msg
  obtain ⟨numParams, _, slots, count, formers, rows⟩ := S.reads.header
      (show Unit events 222 [cell r.cur 65, cell r.cur 79, cell r.cur 118, cell r.cur 115,
      cell r.cur 100, cell r.cur 88, cell r.cur 85, cell r.cur 103, cell r.cur 91, cell r.cur 109,
      cell r.cur 94, cell r.cur 97, cell r.cur 106, cell r.cur 112, cell r.cur 121, cell r.cur 127,
      cell r.cur 82, cell r.cur 124] from live.request (bus := 222) (message := [c 65, c 79, c 118,
      c 115, c 100, c 88, c 85, c 103, c 91, c 109, c 94, c 97, c 106, c 112, c 121, c 127, c 82,
      c 124]) (by decide))
  have majors := S.reads.classes (show Unit events 349 [cell r.cur 65, cell r.cur 79] from
      live.request (bus := 349) (message := [c 65, c 79]) (by decide))
  have classes := class_scan S majors (show Unit events 370 [cell r.cur 65, cell r.cur 79,
      0] from live.request (bus := 370) (message := [c 65, c 79, k 0]) (by decide))
  obtain ⟨pre, size, _⟩ := S.reads.prefix_ (show Unit events 224 [cell r.cur 65, cell r.cur 79,
      cell r.cur 228, cell r.cur 235] from live.request (bus := 224) (message := [c 65, c 79, c 228,
      c 235]) (by decide))
  obtain ⟨parameters, _⟩ := S.reads.arrays (show Unit events 223 [cell r.cur 65, cell r.cur 79,
      cell r.cur 175, cell r.cur 148, cell r.cur 208, cell r.cur 182, cell r.cur 134, cell r.cur 155,
      cell r.cur 202, cell r.cur 189, cell r.cur 141, cell r.cur 168, cell r.cur 195,
      cell r.cur 161] from live.request (bus := 223) (message := [c 65, c 79, c 175, c 148, c 208,
      c 182, c 134, c 155, c 202, c 189, c 141, c 168, c 195, c 161]) (by decide))
  have binders := S.helpers.annotations (show Unit events 175 [9, 0, 0, 0, cell r.cur 72,
      cell r.cur 215, cell r.cur 175, cell r.cur 221] from live.request (bus := 175) (message := [k 9,
      k 0, k 0, k 0, c 72, c 215, c 175, c 221]) (by decide))
  have rest := S.helpers.drop (show Unit events 198 [cell r.cur 228, cell r.cur 100,
      cell r.cur 242] from live.request (bus := 198) (message := [c 228, c 100, c 242]) (by decide))
  have front := S.helpers.concat (show Unit events 60 [cell r.cur 221, cell r.cur 242,
      cell r.cur 228] from live.request (bus := 60) (message := [c 221, c 242, c 228]) (by decide))
  have all := npPreAll_of_request S (show Unit events 372 [cell r.cur 65, cell r.cur 79,
      cell r.cur 109] from live.request (bus := 372) (message := [c 65, c 79, c 109]) (by decide))
  rw [slots] at all
  rw [pre, numParams] at rest
  rw [pre, binders, parameters, rest] at front
  suffices visits : ∀ i, Visits events (cell r.cur 65) (cell r.cur 79) C i 0 from by
    refine ⟨gen_of_parts majors formers rows (fun i inside => (classes i (Nat.zero_le _) inside).1)
      (prefixBinders_of_slots all ?_ size), visits⟩
    have split := (List.take_append_drop C.shape.nP C.pre).trans front
    exact List.append_cancel_right split
  intro i j low x at_
  obtain ⟨xs, hit, _⟩ := Option.bind_eq_some_iff.mp at_
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  rw [rows] at inside
  exact (classes i (Nat.zero_le _) inside).2 j low at_

theorem npGen_of_request (S : Setting key params pvs heights traces events d block first C)
    (sent : Unit events 371 [block, first]) :
    pubGenWithData (ConLeche.mkFEnv C.view) C.shape C.params C.read C.walked = some C.gen :=
  (generated_and_visited S sent).1

/-- The generator reads the minor premise at exactly the slot that it
reads from the generated constructor table, for both kinds of class. -/
theorem ctor_requests (S : Setting key params pvs heights traces events d block first C)
    {i j : F} (sent : Unit events 356 [block, first, i, j]) :
    ∃ slot nf tyD tyN s, Unit events 234 [block, first, i, j, slot, nf, tyD, tyN, s] ∧
      Unit events 353 [block, first, i, slot, s] := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [ctorMember, ctorOutside])
    (by simp [buses]) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    simp only [ctorMember, ctorOutside, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
    exact ⟨_, _, _, _, _, live.request (bus := 234) (message := [c 65, c 109, c 81, c 204, c 228,
      c 216, c 255, c 264, c 225]) (by decide), live.request (bus := 353)
      (message := [c 65, c 109, c 81, c 228, c 225]) (by decide)⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
    exact ⟨_, _, _, _, _, live.request (bus := 234) (message := [c 77, c 103, c 93, c 198, c 246,
      c 210, c 270, c 279, c 243]) (by decide), live.request (bus := 353)
      (message := [c 77, c 103, c 93, c 246, c 243]) (by decide)⟩

end VLean.K.Nested.Generator
