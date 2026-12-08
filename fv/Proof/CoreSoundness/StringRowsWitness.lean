import Proof.CoreSoundness.LargeEliminationEnv
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.CoreSoundness.DataWitness
open VLean.Core VLean.Core.Examples
open VLean.Core.Recursive (Full baseFull deriveFull)

private abbrev J := Full Large.source Large.tables
def chars := charCons 'λ' charNil
def expanded := Expr.app (.const 1 []) chars
private theorem literalSlots : StringSlots Large.source :=
  ⟨⟨⟨18,1,_,rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩,⟨19,1,_,rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩⟩,
    ⟨1,1,rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩,⟨2,1,rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩,
    ⟨3,1,rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩,⟨5,1,rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩⟩

theorem expands : J (.expansion "λ" expanded) := by
  have chars0 : StringList Large.source "λ" 1 charNil := .string_list_nil _ 2 4 1 1 rfl
    ⟨rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩ ⟨rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩
  have chars1 : StringList Large.source "λ" 0 chars := .string_list_cons _ 3 4 5 1 1 1 _ _ chars0
    ⟨rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩ ⟨rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩
    ⟨rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩ rfl
  exact baseFull (.string_expand _ _ _ 1 1 chars1 ⟨rfl,.inl ⟨by decide,rfl,rfl,rfl⟩⟩
    (baseFull (.check_string _ 0 1 _ rfl (.inl ⟨by decide,rfl,rfl,rfl⟩) literalSlots ⟨rfl,rfl⟩)))

theorem stringFieldRoot : Recursive.UsesProjection Large.source Large.tables .string (.proj 0 0 (.strLit "λ")) chars := by
  refine ⟨J,?_,fun _ h => h⟩
  apply ProjectionRows.Reduction.red_proj_string _ _ _ expanded expanded _ "λ" (.inl rfl) expands (.inl rfl)
  · apply fieldView.mpr
    exact ⟨1,0,1,1,0,[],[chars],⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,by decide,⟨rfl,.inl ⟨rfl,rfl⟩⟩,
      IotaWitness.spine 1 [] [chars],getOfLookup rfl,⟨rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem stringFieldRed : J (.red (.proj 0 0 (.strLit "λ")) chars) := by
  obtain ⟨inputs,row,der⟩ := stringFieldRoot
  exact .step inputs (.core (.reduce row)) der

private def one := Level.succ .zero
def stringPrefix := [Expr.lam (.const 0 []) stringField,Expr.lam stringField (.bvar 0)]
def stringCall := (stringPrefix ++ [Expr.strLit "λ"]).foldl Expr.app (.const 8 [one])
def stringResult := (stringPrefix ++ [chars]).foldl Expr.app (stringRhs one)
private def stringRow : RecursorRows.Row := ⟨8,1,1,0,[one],[],stringPrefix,[],[],.strLit "λ",expanded,[],
  [chars],stringRhs (.param 0),stringRhs one⟩

theorem stringIotaRoot : Recursive.UsesIota Large.source Large.tables .string stringCall stringResult := by
  refine ⟨J,?_,fun _ h => h⟩
  apply Core.Recursive.IotaStep.red_iota_string _ _ expanded "λ" stringRow
  · exact ⟨rfl,rfl,IotaWitness.spine _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact expands
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact IotaWitness.spine 1 [] [chars]
  · refine ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    repeat' first | exact .linsts_skip _ _ rfl rfl | apply LInstS.linsts_lam _ _ _ _ _ rfl
                  | apply LInstS.linsts_pi _ _ _ _ _ rfl
                  | exact .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
  · refine .inl ⟨0,0,1,0,1,0,stringRecType (.param 0),.app (.bvar 2) (.bvar 0),typeSort,one,
      ⟨rfl,.inl ⟨rfl,rfl⟩⟩,⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,.inr ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,?_,
      .inl ⟨by decide,rfl,rfl,rfl⟩,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

theorem stringIota : J (.red stringCall stringResult) := by
  obtain ⟨inputs,row,der⟩ := stringIotaRoot
  exact .step inputs (.iota row) der

theorem stringComputes : J (.red stringCall chars) :=
  baseFull (.red_trans _ _ _ stringIota (Recursive.betaChainRow (k := 3) rfl rfl) ⟨rfl,rfl⟩)

end VLean.CoreSoundness.DataWitness
