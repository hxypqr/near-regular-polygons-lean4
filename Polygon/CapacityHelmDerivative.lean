import Polygon.CapacityHelmAverages
import Polygon.CapacityHelmScale

/-! Differentiation in the scale variable and application of the weak
equation. No differentiability of the eigenfunction is assumed. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff NNReal

lemma mean_deriv {f : Plane → ℝ} {U : Set Plane} {x : Plane} {Λ r : ℝ}
    (hf : Integrable f volume) (he : Equation U f Λ)
    (hr : 0 < r) (hb : closedBall x r ⊆ U) :
    HasDerivAt (avg f x) ((-Λ/(2*r)) * raw f ψ x r) r := by
  have hi (s : ℝ) : Integrable (fun y => f y * base x s y) := by
    simpa only [base,← mul_div_assoc] using (rescale_int hf smooth_φ x s).div_const (s^2)
  have hs : Trials.Smooth (rescale ψ x r) := by
    rw [ψ_eq x hr]
    exact radial_smooth x hr (by positivity)
  have hh : tsupport (rescale ψ x r) ⊆ U := by
    rw [ψ_eq x hr]
    exact (radial_support x hr (by positivity)).trans hb
  obtain ⟨C,hC⟩ := ζ_bound
  have hc := (norm_nonneg _).trans (hC 0)
  have hme : AEStronglyMeasurable (fun y => f y * (lap (rescale ψ x r) y / (2*r))) volume :=
    hf.aestronglyMeasurable.mul ((lap_smooth hs).cd.continuous.div_const _).aestronglyMeasurable
  rw [show (-Λ/(2*r)) * raw f ψ x r =
      ∫ y, f y * (lap (rescale ψ x r) y / (2*r)) by
    simp_rw [← mul_div_assoc]
    rw [integral_div,he _ hs hh,raw]
    ring]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => f y * base x s y)
    (F' := fun s y => f y * (lap (rescale ψ x s) y / (2*s)))
    (bound := fun y => ‖f y‖ * (2/(r/2)^3*C))
    (Ioi_mem_nhds (half_lt_self hr)) (Eventually.of_forall fun s => (hi s).aestronglyMeasurable)
    (hi r) hme ?_ (hf.norm.mul_const _) ?_).2
  · filter_upwards with y s hs'
    have hsr : r/2 < s := hs'
    have hsp := (half_pos hr).trans hsr
    rw [norm_mul,scale_lap _ _ hsp,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/s^3)]
    gcongr
    exact hC _
  filter_upwards with y s hs'
  exact (scale_deriv x y ((half_pos hr).trans hs')).const_mul _

end Polygon.Strict.Helm
