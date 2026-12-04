import Proof.CoreSoundness.LargeEliminationEnv

set_option autoImplicit false
namespace VLean.CoreSoundness.DataWitness.Large
open VLean.Core VLean.CoreSoundness.AccExample
open VLean.CoreSoundness.Recursive (baseFull deriveFull openOne openInst)
private abbrev J := Recursive.Full source tables
def u := Level.succ .zero
def v := Level.succ u
def prop := Expr.sort .zero
def alpha := Expr.fvar 0 (.sort u)
def rel := Expr.fvar 1 (.pi alpha (.pi alpha prop))
def index := Expr.fvar 2 alpha
def lowerTy := Expr.pi alpha (.pi (apps rel [.bvar 0,index]) (family u alpha rel (.bvar 1)))
def lower := Expr.fvar 3 lowerTy
def major := introTerm u alpha rel index lower
def motive := Expr.lam alpha (.lam (family u alpha rel (.bvar 0)) (.sort u))
def minor := Expr.lam alpha (.lam (.pi alpha (.pi (apps rel [.bvar 0,.bvar 1]) (family u alpha rel (.bvar 1)))) (.lam
  (.pi alpha (.pi (apps rel [.bvar 0,.bvar 2]) (.sort u))) prop))
def args := [alpha,rel,motive,minor]
def call := apps (.const 14 [v,u]) (args ++ [index,major])
def result := apps (rhs v u) (args ++ [index,lower])
def row : RecursorRows.Row := ⟨14,13,1,0,[v,u],[u],args,[index],[],major,major,[alpha,rel],[index,lower],rawAccRhs,rhs v u⟩

private theorem eqPairs {x y : Expr} {eq : Expr → Expr → Prop} :
    Recursive.ParameterPairs eq [x,y] [x,y] :=
  .cons (fun h => (h rfl).elim) (.cons (fun h => (h rfl).elim) .nil)

-- All universe occurrences in the stored templates are plain parameters.
local macro "walkUniverses" : tactic => `(tactic|
  repeat' first
    | exact .linst_skip _ _ rfl rfl | exact .linsts_skip _ _ rfl rfl
    | apply LInst.linst_pi _ _ _ _ _ rfl | apply LInstS.linsts_pi _ _ _ _ _ rfl
    | apply LInst.linst_app _ _ _ _ _ rfl | apply LInstS.linsts_app _ _ _ _ _ rfl
    | apply LInstS.linsts_lam _ _ _ _ _ rfl
    | apply LInst.linst_sort _ _ _ rfl | apply LInstS.linsts_sort _ _ _ rfl
    | apply LInst.linst_const _ _ _ _ rfl | apply LInstS.linsts_const _ _ _ _ rfl
    | apply LInstA.linsta_snoc [_] [_] | apply LInstAS.linstas_snoc [_] [_]
    | apply LInstA.linsta_snoc [] [] | apply LInstAS.linstas_snoc [] []
    | exact .linsta_nil _ | exact .linstas_nil _
    | apply LInstL.linstl_param | apply LInstLS.linstls_param
    | exact .lget_last [] _ _ rfl | exact .lget_last [_] _ _ rfl
    | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl))

local macro "peelAny" : tactic => `(tactic|
  repeat' first | apply Recursive.PeelArgs.step _ _ _ _ _ _ trivial (openInst _ _ _ rfl (by decide)) | exact .nil _)
local macro "peelChecked" : tactic => `(tactic|
  repeat' first | apply Recursive.PeelArgs.step _ _ _ _ _ _ ⟨_,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),fun h => (h rfl).elim⟩
                    (openInst _ _ _ rfl (by decide)) | exact .nil _)

set_option maxHeartbeats 1500000 in
theorem certificate : Recursive.IotaCertificate source tables J row := by
  let f := family u alpha rel index
  refine ⟨12,0,1,rawAccRec,apps (.bvar 3) [.bvar 1,.bvar 0],recType v u,f,apps motive [index,.bvar 0],
    constructorType (.param 0),constructorType u,f,[u],[alpha,rel],[index],[alpha,rel],[index],.const 12 [u],
    ⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,?_,?_,?_,IotaWitness.spine 12 [u] _,rfl,.inl rfl,eqPairs,
    ⟨rfl,rfl,rfl⟩,?_,?_,fun _ => ⟨IotaWitness.spine 12 [u] _,rfl,.cons (fun h => (h rfl).elim) .nil⟩⟩
  · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · walkUniverses
  · peelAny
  · walkUniverses
  · peelChecked

set_option maxHeartbeats 1500000 in
theorem accIota : J (.red call result) := by
  apply deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨rfl,rfl,IotaWitness.spine _ _ _,rfl,rfl,rfl⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact IotaWitness.spine _ _ _
  · refine ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    walkUniverses
  · exact .inr certificate
  · exact ⟨rfl,rfl⟩

def clsArg := Expr.fvar 0 (.const 6 [])
def clsMajor := Expr.app (.const 16 []) clsArg
def clsArgs := [Expr.lam classType (.sort u),Expr.lam (.const 6 []) prop]
def clsCall := apps (.const 17 [v]) (clsArgs ++ [clsMajor])
def clsResult := apps (classRhs v) (clsArgs ++ [clsArg])
private def clsRow : RecursorRows.Row := ⟨17,16,1,0,[v],[],clsArgs,[],[],clsMajor,clsMajor,[],[clsArg],classRhs (.param 0),classRhs v⟩

theorem classIota : J (.red clsCall clsResult) := by
  apply deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ clsRow
  · exact ⟨rfl,rfl,IotaWitness.spine _ _ _,rfl,rfl,rfl⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact IotaWitness.spine 16 [] [clsArg]
  · refine ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    walkUniverses
  · refine .inl ⟨15,0,1,0,1,0,classRec (.param 0),.app (.bvar 2) (.bvar 0),typeSort,u,
      ⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,?_,⟨rfl,rfl,rfl⟩,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

theorem accComputes : J (.red call prop) :=
  baseFull (.red_trans _ _ _ accIota (Recursive.betaChainRow (k := 8) rfl rfl) ⟨rfl,rfl⟩)
theorem classComputes : J (.red clsCall prop) :=
  baseFull (.red_trans _ _ _ classIota (Recursive.betaChainRow (k := 3) rfl rfl) ⟨rfl,rfl⟩)

def application (e : Expr) := Expr.app (.fvar 5 (.pi prop prop)) (.fvar 4 e)

theorem checkUsing {e : Expr} (cl : e.lbr = 0) (red : J (.red e prop)) : J (.check (application e) prop) := by
  have cmp : J (.defeq e prop true) := baseFull (.defeq_red _ _ _ true true false red
    (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨cl,rfl,.inr rfl⟩)
  exact baseFull (.check_app _ _ _ prop prop e _ (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (.inl rfl) (baseFull (.check_fvar _ _ ⟨rfl,cl⟩)) (fun _ => cmp) (.inst_skip _ _ _ (by simp [arrayLbr,Expr.lbr]) (by decide)) ⟨rfl,rfl⟩)

end VLean.CoreSoundness.DataWitness.Large
