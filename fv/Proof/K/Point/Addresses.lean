import Proof.K.Point.Build

/-! Address preimages of all four point rows. Both transparent and opaque
declarations hash the body. A theorem address binds its statement only. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl J0 Expressions ExportCore Core.Admission
open private point_routes address_logged row_logged from Proof.K.Point.Opening

def addressRegisters (air : Nat) : List (Nat × Interaction) :=
  match air with
  | 201 => [(21, addressStep 48 23 103), (22, rowStep 103 29), (23, rowStep 111 95)]
  | 202 => [(24, addressStep 49 32 129), (25, rowStep 129 38), (26, rowStep 137 113),
            (27, rowStep 145 121)]
  | 203 => [(23, addressStep 50 32 121), (24, rowStep 121 38), (25, rowStep 129 113)]
  | 204 => [(24, addressStep 51 32 129), (25, rowStep 129 38), (26, rowStep 137 113),
            (27, rowStep 145 121)]
  | _ => []

def checkAddresses (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    (addressRegisters a.id).all (fun (i, request) => decide (a.interactions[i]? = some request))

def addressBlocks (air : Nat) (r : Frame) : List Digest :=
  [addressHeader (ofNat (air - 201 + 48)) (cell r.cur (arityCol air)),
    digest r (if air = 201 then 29 else 38), digest r (digestCol air)] ++
    if air = 202 ∨ air = 204 then [digest r 121] else []

variable {key : OracleCircuit} {params : Array F} {events : List Event} {log : Log}

set_option maxRecDepth 4096 in
theorem address_opening {route : Route} {a : Air} {r : Frame} {out : List Event}
    (member : a ∈ key.circuit.airs) (h : ActiveRow route a params r out events)
    (point : route.air ∈ [201,202,203,204])
    (checked : checkAddresses key = true) (compress : UnitCompressLogged log events) :
    Absorb log zero (addressBlocks route.air r) (route.entry params r).address := by
  have inv := List.all_eq_true.mp checked a member
  rw [h.airId] at inv
  have sent (i : Nat) (it : Interaction) (req : (i,it) ∈ addressRegisters route.air) :
      emit params r it ∈ events :=
    h.included _ (L.row_emit h.accepted (List.mem_of_getElem?
      (of_decide_eq_true (List.all_eq_true.mp inv (i,it) req))))
  rcases point_routes h.listed point with rfl | rfl | rfl | rfl
  · exact .step (address_logged 48 23 103 compress h.live (sent 21 _ (by decide)))
      (.step (row_logged 103 29 compress h.live (sent 22 _ (by decide)))
      (.step (row_logged 111 95 compress h.live (sent 23 _ (by decide))) .done))
  · exact .step (address_logged 49 32 129 compress h.live (sent 24 _ (by decide)))
      (.step (row_logged 129 38 compress h.live (sent 25 _ (by decide)))
      (.step (row_logged 137 113 compress h.live (sent 26 _ (by decide)))
      (.step (row_logged 145 121 compress h.live (sent 27 _ (by decide))) .done)))
  · exact .step (address_logged 50 32 121 compress h.live (sent 23 _ (by decide)))
      (.step (row_logged 121 38 compress h.live (sent 24 _ (by decide)))
      (.step (row_logged 129 113 compress h.live (sent 25 _ (by decide))) .done))
  · exact .step (address_logged 51 32 129 compress h.live (sent 24 _ (by decide)))
      (.step (row_logged 129 38 compress h.live (sent 25 _ (by decide)))
      (.step (row_logged 137 113 compress h.live (sent 26 _ (by decide)))
      (.step (row_logged 145 121 compress h.live (sent 27 _ (by decide))) .done)))

end VLean.K.Point
