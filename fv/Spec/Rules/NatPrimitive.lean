/-
Natural primitives in the closed core. Reduction contains all 27 literal-operation
rows and both delta fallbacks, and Stuck contains the successor guard. Typing
contains primitive delta equality. NatLiteral and NatArithmetic supply the
decoded operands and limb certificates. The Rust link is by inspection at
389aed5b in rule/{natural,product,power,shift,guard}.rs and literal.rs.
-/
import Spec.Rules.Typing
