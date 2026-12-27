import Polygon.CapacityHelmAverages
import Polygon.CornerRateKernelLebesgue

/-! The normalized average at Lebesgue points of an arbitrary integrable function. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set

variable {f : Plane → ℝ} {x : Plane} {r : ℝ}

lemma kernel_mass (x : Plane) (hr : 0 < r) :
    (∫ y, rescale φ x r y) = r^2 * mass := by
  unfold rescale
  rw [integral_sub_right_eq_self (fun y : Plane => φ (r⁻¹ • y)) x,
    Measure.integral_comp_smul_of_nonneg volume φ r⁻¹ (hR := by positivity)]
  simp [mass,Plane,smul_eq_mul]

lemma kernel_int (x : Plane) (hr : 0 < r) : Integrable (rescale φ x r) := by
  apply (rescale_cont smooth_φ.cd.continuous x r).integrable_of_hasCompactSupport
  apply (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal (fun _ hp => by_contra fun h => hp (off φ_off hr h)) isClosed_closedBall

lemma avg_difference (hf : Integrable f volume) (hr : 0 < r)
    {C : ℝ} (hC : ∀ u, ‖φ u‖ ≤ C) :
    dist (avg f x r) (mass*f x) ≤ C * ((∫ y in closedBall x r, |f y - f x|) / r^2) := by
  let F y := (f y - f x) * rescale φ x r y
  have he : avg f x r - mass*f x = (∫ y, F y) / r^2 := by
    simp only [F,sub_mul]
    rw [integral_sub (rescale_int hf smooth_φ x r) ((kernel_int x hr).const_mul _),
      integral_const_mul,kernel_mass x hr,avg_eq,raw]
    field_simp
  rw [dist_eq_norm,he,norm_div,Real.norm_of_nonneg (sq_nonneg _),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x r)
    (fun _ h => by unfold F; rw [off φ_off hr h,mul_zero]),← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (((hf.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).abs).const_mul _) ?_
  filter_upwards with y
  unfold F
  rw [norm_mul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)

theorem avg_limit (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (avg f x) (𝓝[>] (0:ℝ)) (𝓝 (mass*f x)) := by
  obtain ⟨C,hC⟩ := smooth_φ.cp.exists_bound_of_continuous smooth_φ.cd.continuous
  filter_upwards [CornerRate.Kernel.lebesgue hf] with x hx
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hx.2.const_mul C) (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact avg_difference hf hr hC

end Polygon.Strict.Helm
