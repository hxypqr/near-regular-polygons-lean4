import Polygon.OrbitSpatialExteriorField

/-! # Uniform plateau and zero regions for moving vertices -/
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

theorem exterior_range (r : ℝ) {x : Plane} (he : ∑ i, (Y.A.m i).f x = 1) :
    ∃ a ∈ Icc (0:ℝ) 1, Y.exteriorField r x = ↑a := by
  choose y hy hh using fun i => Y.fine.smooth.values i x
  simp_rw [hh,← Complex.ofReal_sum,← Complex.ofReal_one] at he
  have h₁ := Complex.ofReal_injective he
  refine ⟨∑ i ∈ Y.outsideSet r, y i,⟨Finset.sum_nonneg (fun i _ => (hy i).1),?_⟩,?_⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (hy i).1)).trans_eq h₁
  · simp only [exteriorField,hh,Complex.ofReal_sum]

theorem moving_plateau (hr : 0 < r) (hε : 4*Y.ε ≤ r) :
    ∀ᶠ z in 𝓝 (0:space N), ∀ x ∈ interior (body hn hR z).pts,
      (∃ a ∈ Icc (0:ℝ) 1, Y.exteriorField r x = ↑a) ∧
      ((∃ i, dist x (point i z) ≤ r/4) → Y.exteriorField r x = 0) ∧
      ((∀ i, 2*r ≤ dist x (point i z)) → Y.exteriorField r x = 1) := by
  have hu (i : Fin N) : ∀ᶠ z in 𝓝 (0:space N), dist (point i z) (tip i) < r/4 :=
    (point_smooth i).continuousAt.tendsto (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [Y.fine.valid,eventually_all.mpr hu] with z hz h x hx
  have he := hz.2.1 x hx
  refine ⟨Y.exterior_range r he,?_,?_⟩
  · rintro ⟨i,hi⟩
    apply Y.exterior_zero hε
    intro ha
    linarith [ha i,h i,dist_triangle x (point i z) (tip i)]
  · intro ha
    refine Y.exterior_one r x (fun i => ?_) he
    have hd := h i
    rw [dist_comm] at hd
    linarith [ha i,dist_triangle x (tip i) (point i z)]

end Mesh
end Polygon.Transfer.NormalForm.Sectors
