set_option genSizeOf false

inductive UserList (α : Type u) : Type u where
  | nil : UserList α
  | cons : α → UserList α → UserList α

inductive Rose : Type where
  | node : UserList Rose → Rose
