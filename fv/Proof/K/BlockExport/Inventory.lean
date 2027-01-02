import Proof.J0.AddressHeader
import Proof.K.ExportCore.Inventory

set_option autoImplicit false

namespace VLean.K.ExportCore

open Swirl

namespace BlockExport

def blockMemberAir (air : Nat) : Bool :=
  [212, 213, 214, 242].contains air

inductive AddressHeader where
  | row (role member ordinal : Swirl.Expr)
  | setup (isRecursor : Bool)

def addressHeader : Nat → Nat → Option AddressHeader
  | 212, 141 => some (.row (.lit 0) (.cur 89) (.lit 0))
  | 212, 159 => some (.row (.lit 2) (.cur 89) (.lit 0))
  | 212, 320 => some (.row (.lit 1) (.cur 148) (.cur 163))
  | 213, 60 | 213, 142 | 213, 225 => some (.setup false)
  | 213, 74 | 213, 156 | 213, 239 => some (.setup true)
  | 214, 55 => some (.row (.lit 1) (.lit 0) (.add (.lit (-1)) (.cur 170)))
  | 214, 128 => some (.row (.lit 1) (.lit 0) (.add (.lit (-1)) (.cur 178)))
  | 214, 202 => some (.row (.lit 1) (.lit 0) (.add (.lit (-1)) (.cur 184)))
  | 242, 1905 => some (.row (.lit 2) (.cur 121) (.lit 0))
  | 242, 1930 => some (.row (.lit 0) (.cur 121) (.lit 0))
  | 242, 2039 => some (.row (.lit 2) (.cur 110) (.lit 0))
  | 242, 2148 => some (.row (.lit 1) (.cur 128) (.cur 134))
  | _, _ => none

def headerWords (role member ordinal : Swirl.Expr) : List Swirl.Expr :=
  addressExpr![.lit 54, role, member, ordinal]

def headerInteraction (gate address : Nat) (role member ordinal : Swirl.Expr) :
    Interaction :=
  ⟨2, List.replicate 8 (.lit 0) ++ headerWords role member ordinal ++
    (Limbs.row (address - 8)).exprs, .cur gate, 1⟩

def AddressHeader.slot (recursor : Bool) : Nat := if recursor then 15 else 14

def AddressHeader.state (source : AddressHeader) (address : Nat) : Limbs :=
  match source with
  | .row .. => .row (address - 8)
  | .setup recursor => .params (16 * AddressHeader.slot recursor)

def AddressHeader.negative (source : AddressHeader) (address i : Nat) : Swirl.Expr :=
  match source with
  | .row .. => .mul (.cur (address - 8 + i)) (.lit (-1))
  | .setup recursor => .param (16 * AddressHeader.slot recursor + (2 * i + 1))

/-- A setup header has no state columns before the address. -/
def AddressHeader.payloadOffset (source : AddressHeader) : Nat :=
  match source with
  | .row .. => 24
  | .setup _ => 16

def AddressHeader.payloadExpr (source : AddressHeader) (address i : Nat) : Swirl.Expr :=
  let offset := source.payloadOffset
  .add (.cur (address - offset + i)) (.cur (address - (offset - 8) + i))

def addressInteraction (gate address : Nat) (source : AddressHeader) : Interaction :=
  ⟨2, (source.state address).exprs ++
    (List.range 8).map (source.payloadExpr address) ++
    (List.range 8).map (fun i => .add (source.negative address i) (.cur (address + i))),
    .cur gate, 1⟩

def checkAddress (a : Air) (route : Route) : Bool :=
  match addressHeader route.air route.register, route.computation with
  | some source, .chain _ (.row address) _ _ _ =>
    decide (a.interactions[route.register - 5]? =
      some (addressInteraction route.gateCol address source)) &&
    match source with
    | .setup _ => true
    | .row role member ordinal =>
      decide (a.interactions[route.register - 6]? =
        some (headerInteraction route.gateCol address role member ordinal))
  | _, _ => false

end BlockExport

open BlockExport

/-- Check the address compression registers on every grouped block-member provider
in the decoded key, including the header request when computed on the row. -/
def checkBlockAddresses (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    if blockMemberAir a.id then
      (routes.filter fun route => route.air == a.id).all (checkAddress a)
    else true

end VLean.K.ExportCore
