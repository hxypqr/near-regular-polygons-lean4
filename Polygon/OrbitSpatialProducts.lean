import Polygon.OrbitSpatialLayers
import Polygon.OrbitSpatialVisitsSum

/-! # Reassemble the selected words into a finite family of operator products -/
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

def selected (r : ℝ) (C D : Cutoff) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, spatialTrace b
    (layers (Y.A.window (h • s • x) Y.W D h P.t)
      (Y.A.window (h • s • x) Y.W C h P.t) P.n (Y.selectMask r S))

theorem selected_eq {M : ℝ} {s : ℝ} (r : ℝ) (x : space N)
    (hs : ∀ w, TraceBound (Y.A.product C D (h • s • x) Y.W h P.t P.n w) M) :
    Y.selected b r C D x h s =
      ∑ w ∈ Y.spacedWords r, Y.value b C D x h s w := by
  unfold selected
  rw [Y.select_sum]
  exact Finset.sum_congr rfl fun S _ => layers_trace _ _ b _ _ hs

theorem selected_rate (H : Y.ClearMesh r) (hc : Away C) (hd : Surrounds D C)
    (x : space N) (q : ℝ) :
    Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
      Y.selected b r C D x h s) := by
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨_,_,he⟩ := Y.confined.trace Y.fine hc hd x P.steps P.duration
  obtain ⟨M,hM⟩ := he j
  obtain ⟨B,hB⟩ := Y.spaced_rate b H hc hd.away x j
  apply Rate.lower _ hj.le
  refine ⟨M+B,?_⟩
  filter_upwards [hM,hB] with h hm hb s hs
  obtain ⟨hu,hv⟩ := hm s hs
  rw [Y.selected_eq b r x hu,add_mul]
  have hw := hb s hs
  rw [Real.rpow_natCast] at hw ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hv _ b) hw)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
