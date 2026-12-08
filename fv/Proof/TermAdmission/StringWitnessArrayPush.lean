/- The exported Array projection and append-to-end implementation. -/
import Proof.TermAdmission.StringWitnessArrayEmpty

set_option autoImplicit false
namespace VLean.TermAdmission.StringWitnessArrayPush
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)
open StringWitnessArrayEmpty (arrayFormer arrayCtor)

private abbrev u : Level := .param 0
private abbrev T : Expr := .sort (.succ u)
private def A (x : Expr) := Expr.app (.const 281 [u]) x
private def L (x : Expr) := Expr.app (.const 200 [u]) x
def toListType : Expr := .pi T (.pi (A (.bvar 0)) (L (.bvar 1)))
def toListValue : Expr := .lam T (.lam (A (.bvar 0)) (.proj 281 0 (.bvar 0)))
def toListName : ConLeche.Name := (ConLeche.Name.str .anonymous "Array").str "toList"
def toListPoint : Point := ⟨382,toListName,1,toListType,.definition toListValue⟩

def concatType : Expr := .pi T (.pi (L (.bvar 0)) (.pi (.bvar 1) (L (.bvar 2))))
def pushType : Expr := .pi T (.pi (A (.bvar 0)) (.pi (.bvar 1) (A (.bvar 2))))
def pushAt (a t x : Expr) := apps (.const 282 [u]) [a,
  apps (.const 370 [u]) [a,apps (.const 382 [u]) [a,t],x]]
def pushValue : Expr := .lam T (.lam (A (.bvar 0)) (.lam (.bvar 1) (pushAt (.bvar 2) (.bvar 1) (.bvar 0))))
def pushName : ConLeche.Name := (ConLeche.Name.str .anonymous "Array").str "push"
def pushPoint : Point := ⟨383,pushName,1,pushType,.definition pushValue⟩

structure Slots (G : Context) : Prop where
  data : G.2.indData 281 1 0 1 0
  parent : G.2.ctorOf 282 281 0
  fields : G.2.ctorData 282 1 1 0
  universes : G.2.universeCount 281 = 1
  former : G.1.constType 281 1 arrayFormer 0
  ctor : G.1.constType 282 1 arrayCtor 0
  list : G.1.constType 200 1 ListStringSlots.formerType 0

private def a := Expr.fvar 0 T
private def arr := Expr.fvar 1 (A a)
private def el := Expr.fvar 2 a

local macro "lv" : tactic => `(tactic|
  (repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param))
local macro "app0" "(" f:term "," x:term ")" : term => `(appCheck $f $x rfl (by decide) ⟨rfl,rfl⟩)

section
variable {G : Context}

private theorem tT : Core.Check G.1 G.2 T (.sort (.succ (.succ u))) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem ta : Core.Check G.1 G.2 a T := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem tr : Core.Check G.1 G.2 arr (A a) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem te : Core.Check G.1 G.2 el a := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem lvF : LInstS arrayFormer [u] arrayFormer := by unfold arrayFormer; lv
private theorem lvC : LInstS arrayCtor [u] arrayCtor := by
  change LInstS (.pi T (.pi (L (.bvar 0)) (A (.bvar 1)))) [u] (.pi T (.pi (L (.bvar 0)) (A (.bvar 1))))
  unfold L A
  lv
private theorem tA (s : Slots G) : Core.Check G.1 G.2 (A a) T := by
  have f : Core.Check G.1 G.2 (.const 281 [u]) arrayFormer :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.former lvF ⟨rfl,rfl⟩)
  exact app0(f,ta)
private theorem tL (s : Slots G) : Core.Check G.1 G.2 (L a) T := by
  have f : Core.Check G.1 G.2 (.const 200 [u]) (.pi T T) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.list (by unfold ListStringSlots.formerType ListStringSlots.v; lv) ⟨rfl,rfl⟩)
  exact app0(f,ta)

theorem projection (s : Slots G) : Core.Check G.1 G.2 (.proj 281 0 arr) (L a) := by
  have f : Core.Infer G.1 G.2 (.const 281 [u]) arrayFormer :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.former lvF ⟨rfl,rfl⟩)
  have read := appInfer (Γ := G) (B := T) f (x := a) rfl (by decide) ⟨rfl,rfl⟩
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨A a,A a,arrayCtor,arrayCtor,282,1,0,0,[u],[a],[],[],s.universes.symm,
    by decide,s.parent,IotaWitness.spine 281 [u] [a],rfl,lvC,tr,.inl rfl,s.data,s.fields,s.ctor,?_,
    rfl,arrayFormer,0,1,.succ u,s.former,.inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_nil _),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data (L a) (A a)
  · exact ⟨_,.succ u,read,.inl rfl,rfl⟩
  · exact .proj_cursor_param [] a T (.pi (L (.bvar 0)) (A (.bvar 1))) (.pi (L a) (A a))
      .proj_cursor_nil (show 0 < 1 by decide) (plugCorrect [a] rfl _ 0 (by decide))

private theorem domMore : LIMaxS (.succ (.succ u)) (.succ u) (.succ (.succ u)) := by
  let base : LOffset u u 0 := .loffset_base _ (by intro w h; cases h)
  let a : LOffset (.succ u) u 1 := .loffset_succ _ _ _ base
  exact .limax_pos _ _ _ rfl (.lmax_offset _ _ u 2 1 (.loffset_succ _ _ _ a) a)

local macro "closeP" "(" i:term "," d:term "," b:term "," imax:term ")" : term => `(
  piAt (d := $i) $d $b $imax (by decide) (by decide) rfl (by decide))

local macro "closeL" "(" i:term "," d:term "," b:term "," v:term ")" : term => `(
  lamCheck (d := $i) (b := $v) $d $b (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,Example.plug,Expr.lbr,a,arr,A,L]) (by decide))

theorem formedToList (s : Slots G) : HasSort G toListType (.succ (.succ u)) := by
  have p := closeP(1,tA s,tL s,.limax_same _)
  exact ⟨_,closeP(0,tT,p,domMore),.inl rfl⟩

theorem checkedToList (s : Slots G) : Core.Check G.1 G.2 toListValue toListType := by
  have v := closeL(1,tA s,projection s,.proj 281 0 (.bvar 0))
  exact closeL(0,tT,v,.lam (A (.bvar 0)) (.proj 281 0 (.bvar 0)))

theorem formedPush (s : Slots G) : HasSort G pushType (.succ (.succ u)) := by
  have a₂ := closeP(2,ta (G := G),tA s,.limax_same _)
  have a₁ := closeP(1,tA s,a₂,.limax_same _)
  exact ⟨_,closeP(0,tT,a₁,domMore),.inl rfl⟩

theorem checkedPush (s : Slots G) (toList : G.1.constType 382 1 toListType 0)
    (concat : G.1.constType 370 1 concatType 0) : Core.Check G.1 G.2 pushValue pushType := by
  have v : Core.Check G.1 G.2 (.const 382 [u]) toListType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl toList (by unfold toListType A L; lv) ⟨rfl,rfl⟩)
  have c : Core.Check G.1 G.2 (.const 370 [u]) concatType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl concat (by unfold concatType L; lv) ⟨rfl,rfl⟩)
  have mk : Core.Check G.1 G.2 (.const 282 [u]) arrayCtor :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.ctor lvC ⟨rfl,rfl⟩)
  have lA := app0(app0(v,ta),tr)
  have lB := app0(app0(app0(c,ta),lA),te)
  have upper : Core.Check G.1 G.2 (pushAt a arr el) (A a) := app0(app0(mk,ta),lB)
  have r₂ := closeL(2,ta (G := G),upper,pushAt a arr (.bvar 0))
  have r₁ := closeL(1,tA s,r₂,.lam a (pushAt a (.bvar 1) (.bvar 0)))
  exact closeL(0,tT,r₁,.lam (A (.bvar 0)) (.lam (.bvar 1) (pushAt (.bvar 2) (.bvar 1) (.bvar 0))))

local macro "admitExact" "(" formed:term "," checked:term "," fresh:term "," matched:term "," value:term ")" : tactic =>
  `(tactic| (refine .admit $fresh $matched ⟨rfl,rfl,by decide⟩ _ $formed ?_ (fun _ h => nomatch h)
             intro body h
             have eq : $value = body := Option.some.inj h
             subst body
             exact ⟨⟨rfl,rfl,by decide⟩,_,$checked,.inl rfl⟩))

theorem toListStep {auth : Point → Prop} (s : Slots G) (f : Fresh G 382) (h : auth toListPoint) :
    PointStep auth G toListPoint (publishPoint G toListPoint) := by
  admitExact(formedToList s,checkedToList s,f,h,toListValue)

theorem pushStep {auth : Point → Prop} (s : Slots G) (vl : G.1.constType 382 1 toListType 0)
    (ct : G.1.constType 370 1 concatType 0) (f : Fresh G 383) (h : auth pushPoint) :
    PointStep auth G pushPoint (publishPoint G pushPoint) := by
  admitExact(formedPush s,checkedPush s vl ct,f,h,pushValue)

end

private def ref : Reserved.History := fun i =>
  let A := ConLeche.Name.str .anonymous
  match i with
  | 200 => some ConLeche.listName
  | 281 => some (A "Array")
  | 282 => some ((A "Array").str "mk")
  | 370 => some (ConLeche.listName.str "concat")
  | 382 => some toListName
  | _ => none

theorem matched : Reserved.pointMatches ref toListPoint = true ∧ Reserved.pointMatches ref pushPoint = true := by decide

end VLean.TermAdmission.StringWitnessArrayPush
