import Proof.NestedAdmission.Rose

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested

def familyUniverse : Level := .param 0

def source : SourceGroup :=
  let sort := Expr.sort (.succ familyUniverse)
  let family (a : Expr) := Expr.app (.const 0 [familyUniverse]) a
  ⟨1,1,[⟨⟨0,listName,.pi sort sort⟩,0,
    [⟨1,listName.str "nil",.pi sort (family (.bvar 0))⟩,
     ⟨2,listName.str "cons",.pi sort (.pi (.bvar 0)
          (.pi (family (.bvar 1)) (family (.bvar 2))))⟩]⟩],true⟩

end VLean.FamilySoundness.NestedRose
