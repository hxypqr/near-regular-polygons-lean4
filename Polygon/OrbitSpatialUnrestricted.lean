import Polygon.OrbitSpatialPass

/-! # The trace as an alternating sum with isolated unrestricted time cuts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)

variable (b : HilbertBasis ι ℂ Ambient)

def unrestricted (r : ℝ) (C D : Cutoff) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    spatialTrace b (layers (Y.A.window (h • s • x) Y.W D h P.t)
      (Y.A.window (h • s • x) Y.W C h P.t) P.n (Y.passMask r E))

theorem unrestricted_eq {M : ℝ} {s : ℝ} (r : ℝ) (x : space N)
    (hs : ∀ w, TraceBound (Y.A.product C D (h • s • x) Y.W h P.t P.n w) M) :
    Y.unrestricted b r C D x h s = Y.selected b r C D x h s := by
  unfold unrestricted selected
  refine Finset.sum_congr rfl ?_
  intro S _
  have ht (f : Fin (P.n+1) → Fin Y.A.count → ℂ) :=
    layers_trace (Y.A.window (h • s • x) Y.W D h P.t)
      (Y.A.window (h • s • x) Y.W C h P.t) b P.n f hs
  simp_rw [ht,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [Y.select_expand,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc ..).symm

theorem unrestricted_rate (H : Y.ClearMesh r) (hc : Away C) (hd : Surrounds D C)
    (x : space N) (q : ℝ) :
    Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
      Y.unrestricted b r C D x h s) := by
  obtain ⟨_,_,he⟩ := Y.confined.trace Y.fine hc hd x P.steps P.duration
  obtain ⟨_,hh⟩ := he 0
  obtain ⟨M,hM⟩ := Y.selected_rate b H hc hd x q
  refine ⟨M,?_⟩
  filter_upwards [hh,hM] with h hu hm s hs
  rw [Y.unrestricted_eq b r x (hu s hs).1]
  exact hm s hs

end Mesh
end Polygon.Transfer.NormalForm.Sectors
