/- This witness reaches a nested declaration from the empty history through
Admits, after one unprotected list family. It publishes the original recursor
and the auxiliary recursor and fires the latter on the earlier list's nil.

This tests the raw mirror of crates/vlean-circuit/src/rule/nested.rs and
rule/nested/*.rs at 0e63d942, pinned by fv/nested-rule-sources.json. It neither
extends Covered nor asserts general nested soundness. -/
import Spec.TermAdmission.Admitted

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested

theorem nestedRoseWitness :
    ∃ (Γ : Context) (list : Block) (tree : PublicBlock) (args : List Expr) (rhs : Expr),
      Admits [.nested tree,.family list] Γ ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,.str .anonymous "UserList")] ∧
      tree.original.members.map (fun m => (m.former.index,m.former.name)) = [(4,.str .anonymous "Rose")] ∧
      tree.recursors.map (fun r => (r.constant.index,r.constant.name)) =
        [(6,.str (.str .anonymous "Rose") "rec"),(7,.str (.str .anonymous "Rose") "rec_1")] ∧
      args.length = 5 ∧ Γ.2.ctorOf 1 0 0 ∧ Γ.2.recItem 7 0 0 1 rhs ∧
      let nil := Expr.app (.const 1 [.zero]) (.const 4 [])
      let cons := Expr.app (.const 2 [.zero]) (.const 4 [])
      let chosen := apps cons [.app (.const 5 []) nil,nil]
      Red Γ.1 Γ.2 (apps (.const 7 [.succ .zero]) (args ++ [nil])) chosen := by sorry

end VLean.TermAdmission
