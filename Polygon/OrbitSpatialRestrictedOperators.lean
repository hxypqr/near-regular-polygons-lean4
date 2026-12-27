import Polygon.OrbitSpatialSupportTrace
import Polygon.OrbitSpatialCandidate

/-! # Restrict every output to the support of the preceding partition multiplier -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric


namespace Mesh
variable {Z : Slab} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

def restrictedOp (Y : Mesh P) (Z : Slab) (C D : Cutoff) (p : space N) (h : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (i : Fin (S.degree+1)) :=
  (Y.A.supportMask (w (previous i))).multiplier * Y.slotOp p Z C D h (S.label i,w i)

theorem slot_absorb (H : Y.A.Valid K (displaced p) P.radius) (G : Tail.Fan.NormalData K p)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) (hh : 0 < h)
    (a : Y.Tag) : Y.slotOp p Z C D h a * (Y.A.supportMask a.2).multiplier =
      Y.slotOp p Z C D h a := by
  unfold slotOp
  rw [H.window G (Y.slot_confined hz a.1).short (a.1.bandpass_away hc hd) hh,
    mul_assoc,Y.A.absorb_support]

theorem restricted_trace (b : HilbertBasis ι ℂ Ambient)
    (H : Y.A.Valid K (displaced p) P.radius) (G : Tail.Fan.NormalData K p)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) (hh : 0 < h)
    (w : Y.SlotWord S) :
    spatialTrace b (List.ofFn (Y.restrictedOp Z C D p h S w)).prod =
      spatialTrace b (List.ofFn fun i => Y.slotOp p Z C D h (S.label i,w i)).prod := by
  let X := fun i => Y.slotOp p Z C D h (S.label i,w i)
  let F := fun i => (Y.A.supportMask (w (previous i))).multiplier
  have hx (i) : Angular.IntegralOp (X i) := ⟨_,Y.slot_kernels H G hz hc hd hh (S.label i,w i)⟩
  refine Angular.closed_product b X F (S.enough (by linarith [P.steps])) hx
    ((hx 0).restrict Y.A (w (previous 0))) ?_ ?_
  · intro i
    simpa only [X,F,previous,Fin.cases_succ] using slot_absorb H G hz hc hd hh
      (S.label i.castSucc,w i.castSucc)
  simpa only [X,F,previous,Fin.cases_zero] using slot_absorb H G hz hc hd hh
    (S.label (Fin.last _),w (Fin.last _))

end Mesh
end Polygon.Transfer.NormalForm.Sectors

