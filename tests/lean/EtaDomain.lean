def Alias (α : Type) : Type := α

theorem witness (α : Type) (f : Alias α → Prop) :
    (fun (x : α) => f x) = f := rfl
