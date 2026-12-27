import Polygon.OrbitSpatialPrune

/-! # The unscaled trace as a sum of surviving spatial integrals
with arbitrarily rapid error, uniformly along each marked direction -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P) {r k d : ℕ} [NeZero r]

namespace Mesh

open Classical in
def retained : Finset Y.Word :=
  (paths Y.A.m P.t P.n).filter (fun w => ¬ Y.miss w)

def localized (C D : Cutoff) (x : space N) (c : Y.Classify k d)
    (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ w ∈ Y.retained with c w = i, Y.integral C D x h s w

theorem removed {ι : Type} (b : HilbertBasis ι ℂ Ambient) (hc : Away C)
    (hd : Away D) (x : space N) (q : ℝ) :
    Rate q (fun h s => (∑ w ∈ paths Y.A.m P.t P.n, Y.value b C D x h s w) -
      ∑ w ∈ Y.retained, Y.integral C D x h s w) := by
  classical
  let V := paths Y.A.m P.t P.n
  have hu := Rate.sum (V.filter Y.miss) (fun w h s => Y.value b C D x h s w)
    (fun w hw => Y.miss_rate b hc hd x q w (Finset.mem_filter.mp hw).2)
  obtain ⟨M,hM⟩ := hu
  refine ⟨M,?_⟩
  filter_upwards [hM,Y.exact_integral b hc hd x] with h hh he s hs
  have hv := Finset.sum_filter_add_sum_filter_not V Y.miss (Y.value b C D x h s)
  have hw : Y.value b C D x h s = Y.integral C D x h s := funext (he s hs)
  rw [← hw,← hv]
  change ‖_ + ∑ w ∈ Y.retained, Y.value b C D x h s w - ∑ w ∈ Y.retained, Y.value b C D x h s w‖ ≤ _
  rw [add_sub_cancel_right]
  exact hh s hs

theorem reduced_split (B : CircuitFamily N r k) {P : Subdivision hn hR B.L}
    (Y : Mesh P) (hc : Away C) (H : Surrounds D (adjusted B hc)) (x : space N)
    (c : Y.Classify k d) (q : ℝ) :
    Rate q (fun h s => B.unscaled C hn hR h (s • x) -
      ((∑ i, Y.localized (adjusted B hc) D x c (.inl i) h s) +
       ∑ j, Y.localized (adjusted B hc) D x c (.inr j) h s)) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Ambient
  obtain ⟨M,hM⟩ := (Y.rapid_split B b hc H x c q).add
    (Y.removed b (adjusted_away B hc) H.away x q)
  refine ⟨M,?_⟩
  filter_upwards [hM] with h hh s hs
  have he := Finset.sum_fiberwise Y.retained c (Y.integral (adjusted B hc) D x h s)
  rw [Fintype.sum_sum_type] at he
  have h' := hh s hs
  rw [Y.split b (adjusted B hc) D x c,sub_add_sub_cancel,← he] at h'
  exact h'

end Mesh
end Polygon.Transfer.NormalForm.Sectors
