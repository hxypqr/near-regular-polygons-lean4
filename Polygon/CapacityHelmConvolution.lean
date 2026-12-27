import Polygon.CapacityHelmInterior

/-! The derivative of the mean is convolution with a compact kernel. -/

noncomputable section
namespace Polygon.Strict.Helm.Lift
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff NNReal

local instance derivative_haar : (volume : Measure Space).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

def gradKernel (r : ℝ) (p : Space) := fderiv ℝ (h r) (-p)
def gradMean (F : Space → ℝ) (r : ℝ) (x : Plane) : Space →L[ℝ] ℝ :=
  ∫ p, translate F x p • gradKernel r p

variable {r Λ M : ℝ} {F : Space → ℝ} {f : Plane → ℝ} {L : ℝ≥0}

lemma gradKernel_cont (r : ℝ) : Continuous (gradKernel r) :=
  ((smooth_h r).continuous_fderiv (by simp)).comp continuous_neg

lemma gradKernel_cp (hr : 0 < r) : HasCompactSupport (gradKernel r) :=
  ((cp_h hr).fderiv ℝ).comp_homeomorph (Homeomorph.neg Space)

lemma grad_integrable (hr : 0 < r) (hf : Continuous F) (x : Plane) :
    Integrable (fun p => translate F x p • gradKernel r p) :=
  ((translate_cont hf x).smul (gradKernel_cont r)).integrable_of_hasCompactSupport
    (gradKernel_cp hr).smul_left

def cost (M r : ℝ) (p : Space) := exp (√M * |p.2|) * ‖gradKernel r p‖

lemma cost_int (M : ℝ) (hr : 0 < r) : Integrable (cost M r) := by
  have hc : Continuous (fun p : Space => exp (√M * |p.2|)) := by fun_prop
  exact (hc.mul (gradKernel_cont r).norm).integrable_of_hasCompactSupport
    (gradKernel_cp hr).norm.mul_left

lemma grad_bound (hr : 0 < r) (hM : Λ ≤ M) (hf : LipschitzWith L f) (x y : Plane) :
    ‖gradMean (lift f Λ) r x - gradMean (lift f Λ) r y‖ ≤
      (L * dist x y) * ∫ p, cost M r p := by
  have hc := lift_cont Λ hf.continuous
  rw [gradMean,gradMean,← integral_sub (grad_integrable hr hc _) (grad_integrable hr hc _),
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((cost_int M hr).const_mul _)
  filter_upwards with p
  have hh (a b : ℝ) (T : Space →L[ℝ] ℝ) : ‖a • T - b • T‖ = ‖a-b‖ * ‖T‖ := by
    exact (congrArg (fun S : Space →L[ℝ] ℝ => ‖S‖) (sub_smul a b T).symm).trans (norm_smul (a-b) T)
  refine (hh (center f Λ x p) (center f Λ y p) (gradKernel r p)).trans_le ?_
  obtain ⟨z,s⟩ := p
  rw [center_apply,center_apply,← sub_mul,norm_mul,← dist_eq_norm_sub,cost,← mul_assoc (L * dist x y)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hd := hf.dist_le_mul (z+x) (z+y)
  rw [dist_add_left] at hd
  rw [height,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul hd (exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (le_abs_self s) (sqrt_nonneg Λ)).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hM) (abs_nonneg s)))) (exp_pos _).le (by positivity)

lemma grad_eq (F : Space → ℝ) (r : ℝ) (x : Plane) :
    gradMean F r x = convolution F (fderiv ℝ (h r))
      ((ContinuousLinearMap.mul ℝ ℝ).precompR Space) volume (x,0) := by
  rw [convolution,← integral_add_right_eq_self _ (x,0)]
  apply integral_congr_ae
  filter_upwards with p
  rw [show ((x,(0:ℝ)) - (p + (x,0))) = -p by abel]
  rfl

end Polygon.Strict.Helm.Lift
