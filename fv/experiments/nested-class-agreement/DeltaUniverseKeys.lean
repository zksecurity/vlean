set_option genSizeOf false
set_option linter.checkUnivs false

def F.{u,v,w} (α : Type u) : Type u := Nonempty PUnit.{imax v w} → α

inductive W.{u,v,w} (α : Type u) : Type u
  | mk : F.{u,v,w} α → W α

inductive T.{u,v} : Type (max u v)
  | node : W.{max u v,max u v,0} T → W.{max u v,max v u,0} T → T
