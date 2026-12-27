import Polygon.OrbitSmoothTrace
import Polygon.OrbitLowDoublet

/-! # Smoothness of the real cluster statistics of a double eigenvalue -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module Tail OrbitMark OrbitFactor Metric
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

set_option maxHeartbeats 1200000 in
theorem doublet_sum (Z : Tail.Estimates hn hR) (i : ℕ) (hi : Doublet R i)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (fun x => f (roots hn hR i x) + f (roots hn hR (i+1) x)) 0 := by
  obtain ⟨k,hk⟩ := ((gapCutoff_cofinal R).eventually (eventually_gt_atTop (i+1))).exists
  change i+1 < gapCutoff R k at hk
  let b := eigen R i
  let E := ((range (gapCutoff R k)).image (eigen R)).erase b
  have hb : b ∈ (↑E : Set ℝ)ᶜ := by simp [E]
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp
    ((E.finite_toSet.isClosed.isOpen_compl).mem_nhds hb)
  let B : ContDiffBump b := ⟨δ/4,δ/2,by linarith,by linarith⟩
  let g := fun x => B x * f x
  have hg : ContDiff ℝ ∞ g := B.contDiff.mul hf
  have hc (j : ℕ) : Tendsto (roots hn hR j) (𝓝 0) (𝓝 (eigen R j)) := by
    rw [← roots_origin hn hR j]
    exact (continuous_roots hn hR).self_of_nhds j
  have he : ∀ᶠ x in 𝓝 (0:space n), ∀ j ∈ range (gapCutoff R k),
      g (roots hn hR j x) = if eigen R j = b then f (roots hn hR j x) else 0 := by
    apply (eventually_all_finset _).mpr
    intro j hj
    by_cases h : eigen R j = b
    · have h₀ := hc j
      rw [h] at h₀
      filter_upwards [h₀.eventually (ball_mem_nhds b (by linarith : 0 < δ/4))] with x hx
      rw [if_pos h]
      unfold g
      rw [B.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]
    · have h₀ : δ ≤ dist (eigen R j) b := le_of_not_gt fun h₁ =>
        (hs (mem_ball.mpr h₁)) (show eigen R j ∈ E from mem_erase.mpr ⟨h,mem_image_of_mem _ hj⟩)
      filter_upwards [((hc j).dist (tendsto_const_nhds (x:=b))).eventually
        (lt_mem_nhds (by linarith : δ/2 < dist (eigen R j) b))] with x hx
      rw [if_neg h]
      unfold g
      rw [B.zero_of_le_dist (le_of_lt hx),zero_mul]
  apply (smooth_finite Z k (f:=g) (fun _ _ => hg.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  have heq : (range (gapCutoff R k)).filter (fun j => eigen R j = b) = {i,i+1} := by
    ext j
    simp only [b,mem_filter,mem_range,hi j,mem_insert,mem_singleton]
    omega
  rw [sum_congr rfl hx,← sum_filter,heq,sum_pair (by omega : i ≠ i+1)]

theorem smooth_centre (Z : Tail.Estimates hn hR) (i : ℕ) (hi : Doublet R i) :
    ContDiffAt ℝ ∞ (centre hn hR i) 0 :=
  ((doublet_sum Z i hi id contDiff_id).div_const 2).sub contDiffAt_const

theorem smooth_splitting (Z : Tail.Estimates hn hR) (i : ℕ) (hi : Doublet R i) :
    ContDiffAt ℝ ∞ (splitting hn hR i) 0 := by
  have h := ((doublet_sum Z i hi (fun y => (y-eigen R i)^2) (by fun_prop)).div_const 2).sub
    ((smooth_centre Z i hi).pow 2)
  apply h.congr_of_eventuallyEq
  filter_upwards with x
  simp only [splitting,centre]
  ring

end Transfer
end Polygon
