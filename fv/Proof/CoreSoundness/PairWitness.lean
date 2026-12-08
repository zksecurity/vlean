import Proof.CoreSoundness.LargeEliminationEnv
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.CoreSoundness.DataWitness
open VLean.Core
open VLean.Core.Recursive (Full baseFull deriveFull openOne openInst)

private abbrev J := Full Large.source Large.tables
def prop := Expr.sort .zero
def pp := pairFamily prop prop
def x := Expr.fvar 0 pp
def eta := pairConstructor prop prop (.proj 9 0 x) (.proj 9 1 x)

private theorem openClosed (v : Expr) {a : Expr} {k : Nat} (h : a.lbr ≤ k) : openOne v k a = a := by
  induction a generalizing k <;> simp_all [openOne,Expr.lbr]
  case bvar i => omega
  all_goals grind

private theorem typeFamily {a b : Expr} (ca : a.lbr = 0) (cb : b.lbr = 0) : J (.infer (pairFamily a b) typeSort) := by
  have c := baseFull (s := Large.source) (ds := Large.tables) (.infer_const 9 0 1 [] pairType pairType rfl
    (.inr ⟨rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩) (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have f : J (.infer (.app (.const 9 []) a) (.pi typeSort typeSort)) :=
    baseFull (.infer_app _ _ pairType typeSort (.pi typeSort typeSort) _ c (.inl rfl)
      (.inst_skip _ _ _ (by simp [arrayLbr,ca]) (by decide)) ⟨by simp [Expr.lbr,ca],rfl⟩)
  exact baseFull (.infer_app _ _ _ _ _ _ f (.inl rfl)
    (.inst_skip _ _ _ (by simp [arrayLbr,cb]) (by decide)) ⟨by simp [Expr.lbr,ca,cb],rfl⟩)

private theorem project {a b x : Expr} (ca : a.lbr = 0) (cb : b.lbr = 0) (cx : x.lbr = 0)
    (ht : J (.check x (pairFamily a b))) (second : Bool) :
    J (.check (.proj 9 (if second then 1 else 0) x) (if second then b else a)) := by
  let family := pairFamily a b
  have cur : ProjectionRows.Cursor (Core.Recursive.Infer J) (Core.Recursive.Red J) 9 x 2 false mkType [a,b]
      (.pi a (.pi b family)) := by
    apply ProjectionRows.Cursor.proj_cursor_param [a] b
    · apply ProjectionRows.Cursor.proj_cursor_param [] a
      · exact .proj_cursor_nil
      · decide
      · exact openInst _ _ _ ca (by decide)
    · exact Nat.lt_succ_self 1
    · change Inst (.pi a (.pi (.bvar 1) (pairFamily a (.bvar 2)))) [b] 0 (.pi a (.pi b family))
      simpa [openOne,pairFamily,family,openClosed b (k := 0) (by omega : a.lbr ≤ 0),
        openClosed b (k := 2) (by omega : a.lbr ≤ 2)] using
        (openInst (.pi a (.pi (.bvar 1) (pairFamily a (.bvar 2)))) b 0 cb (by simp [pairFamily,Expr.lbr,ca]))
  have row {i : Nat} (hi : i < 2) (fs : List Expr) (len : fs.length = i) {out rest : Expr}
      (co : ProjectionRows.Cursor (Core.Recursive.Infer J) (Core.Recursive.Red J) 9 x 2 false mkType
        ([a,b] ++ fs) (.pi out rest)) (cl : out.lbr = 0) : J (.check (.proj 9 i x) out) := by
    apply deriveFull
    apply Core.Recursive.FullRow.core
    apply Core.Recursive.CoreRow.check_proj
    · apply projectionView.mpr
      exact ⟨family,family,mkType,mkType,pairType,10,2,1,0,1,2,[],[a,b],fs,.succ .zero,rfl,hi,
        ⟨rfl,.inr ⟨rfl,rfl⟩⟩,IotaWitness.spine 9 [] [a,b],len,.linsts_skip _ _ rfl rfl,ht,.inl rfl,
        ⟨rfl,rfl,rfl,.inr ⟨rfl,rfl⟩⟩,⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩,.inr ⟨rfl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩,
        .proj_result_data _ _ ⟨typeSort,.succ .zero,typeFamily ca cb,.inl rfl,rfl⟩ co,trivial,
        .inr ⟨rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩,.inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _)),rfl⟩⟩
    · exact ⟨cx,cl⟩
  cases second with
  | false => exact row (i := 0) (by decide) [] rfl cur ca
  | true =>
    refine row (i := 1) (rest := family) (by decide) [.proj 9 0 x] rfl ?_ cb
    exact .proj_cursor_field [a,b] _ _ _ cur (Nat.le_refl 2) (fun h => nomatch h)
      (.inst_skip _ _ _ (by simp [arrayLbr,Expr.lbr,cx]) (by simp [family,pairFamily,Expr.lbr,ca,cb]))

theorem secondField : J (.check (.proj 9 1 x) prop) :=
  project rfl rfl rfl (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) true

def outer := Expr.fvar 1 (pairFamily pp prop)
theorem nestedProjection : J (.check (.proj 9 0 (.proj 9 0 outer)) prop) :=
  project (a := prop) (b := prop) rfl rfl rfl
    (project (a := pp) (b := prop) rfl rfl rfl (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) false) false

private theorem checkPP : J (.check pp typeSort) := by
  have c := baseFull (s := Large.source) (ds := Large.tables) (.check_const 9 0 1 [] pairType pairType rfl
    (.inr ⟨rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩) (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have p := baseFull (s := Large.source) (ds := Large.tables) (.check_sort .zero ⟨rfl,rfl⟩)
  have t := baseFull (s := Large.source) (ds := Large.tables) (.check_app _ _ pairType typeSort (.pi typeSort typeSort)
    typeSort _ c (.inl rfl) p (fun h => (h rfl).elim) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  exact baseFull (.check_app _ _ _ typeSort typeSort typeSort _ t (.inl rfl) p (fun h => (h rfl).elim)
    (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)

theorem underLambda : J (.check (.lam pp (.proj 9 1 (.bvar 0))) (.pi pp prop)) :=
  baseFull (.check_lam _ _ _ prop prop typeSort 0 (.succ .zero) (by decide) (openInst _ _ _ rfl (by decide))
    checkPP (.inl rfl) secondField (.abs_skip _ _ _ _ (.snoc [] 0 pp (.nil _)) (by decide)) (by decide) ⟨rfl,rfl⟩)

private theorem applyType {f x a b : Expr} (t : J (.infer f (.pi a b))) (cx : x.lbr = 0)
    (cb : b.lbr ≤ 1) (closed : closedPair (.app f x) (openOne x 0 b)) :
    J (.infer (.app f x) (openOne x 0 b)) :=
  baseFull (.infer_app _ _ _ a b _ t (.inl rfl) (openInst b x 0 cx cb) closed)

theorem pairRoot : Recursive.UsesStructure Large.source Large.tables .struct x eta true := by
  have k := baseFull (s := Large.source) (ds := Large.tables) (.infer_const 10 0 1 [] mkType mkType rfl
    (.inr ⟨rfl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩) (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have app1 := applyType (x := prop) k rfl (by decide) ⟨rfl,rfl⟩
  have app2 := applyType (x := prop) app1 rfl (by decide) ⟨rfl,rfl⟩
  have app3 := applyType (x := .proj 9 0 x) app2 rfl (by decide) ⟨rfl,rfl⟩
  have app4 := applyType (x := .proj 9 1 x) app3 rfl (by decide) ⟨rfl,rfl⟩
  have hd : Spine x x [] := .spine_head _ (fun _ _ h => nomatch h)
  have ctor := IotaWitness.spine 10 [] [prop,prop,.proj 9 0 x,.proj 9 1 x]
  refine ⟨J,?_,fun _ h => h⟩
  apply Core.Recursive.StructureStep.defeq_struct _ _ pp pp 9 10 [] [prop,prop] [.proj 9 0 x,.proj 9 1 x] true true
  · exact ⟨x,[],hd,trivial⟩
  · exact ⟨ctor,⟨rfl,.inr ⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl,.inr ⟨rfl,rfl⟩⟩,1,⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩⟩
  · exact baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  · exact app4
  · exact fun h => (h rfl).elim
  · exact .eta_fields_snoc [_] _ (.eta_fields_snoc [] _ .eta_fields_nil (fun _ => rfl) (fun h => (h rfl).elim))
      (fun _ => rfl) (fun h => (h rfl).elim)
  · exact baseFull (.normal_stuck _ _ true (.inr rfl) (baseFull (.stuck_fvar _ _ _ [] rfl hd)))
  · exact baseFull (.normal_shape _ _ (.inr rfl) (.shape_const _ _ _ _ ctor rfl (by decide) (by decide)))
  · exact ⟨pp,[],[prop,prop],.inl rfl,IotaWitness.spine 9 [] [prop,prop],rfl,.inl rfl,
      .cons (fun h => (h rfl).elim) (.cons (fun h => (h rfl).elim) .nil)⟩
  · exact ⟨rfl,rfl,.inr rfl⟩

theorem compares : J (.defeq x eta true) := by
  obtain ⟨inputs,row,der⟩ := pairRoot
  exact .step inputs (.core (.structureEq row)) der

end VLean.CoreSoundness.DataWitness
