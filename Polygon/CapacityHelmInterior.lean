import Polygon.CapacityHelmHarmonic
import Polygon.CapacityHelmLiftLimit

/-! A smooth radial mean value formula for a continuous distributional
solution of the Helmholtz equation, and interior smoothness. -/

noncomputable section
namespace Polygon.Strict.Helm
open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

variable {r Λ : ℝ} {x : Plane} {f : Plane → ℝ} {U : Set Plane}
namespace Lift

theorem mean_value (hf : Continuous f) (he : Equation U f Λ) (hΛ : 0 ≤ Λ)
    (hr : 0 < r) (hb : closedBall x r ⊆ U) :
    mean (center f Λ x) r = f x * weight := by
  let F := mean (center f Λ x)
  have hd (t) (ht : t ∈ Ioc (0:ℝ) r) : HasDerivWithinAt F 0 (Ioc 0 r) t :=
    (harmonic hf he hΛ ht.1 ((closedBall_subset_closedBall ht.2).trans hb)).hasDerivWithinAt
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ), F t = F r := by
    filter_upwards [Ioc_mem_nhdsGT hr] with t ht
    have hm := (convex_Ioc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0:ℝ)) (C := 0) hd (fun _ _ => by simp) (right_mem_Ioc.mpr hr) ht
    simpa [sub_eq_zero] using hm
  have hl := mean_limit (center_cont Λ hf x)
  have he' : center f Λ x 0 = f x := by simp [center,translate,lift,height]
  rw [he'] at hl
  exact tendsto_nhds_unique tendsto_const_nhds (hl.congr' hc)

end Lift

theorem Equation.smooth (he : Equation U f Λ) (hf : Continuous f) (hΛ : 0 ≤ Λ)
    (ho : IsOpen U) (hx : x ∈ U) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hr := half_pos hR
  have hs := (Lift.mean_smooth (Lift.lift_cont Λ hf) hr).div_const Lift.weight
  refine hs.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hby : closedBall y (R/2) ⊆ U := by
    intro z hz
    apply hb
    rw [mem_closedBall]
    linarith [dist_triangle z y x,mem_closedBall.mp hz,mem_ball.mp hy]
  change f y = Lift.mean (Lift.center f Λ y) (R/2) / Lift.weight
  rw [Lift.mean_value hf he hΛ hr hby,mul_div_cancel_right₀ _ Lift.weight_pos.ne']

end Polygon.Strict.Helm
