import Polygon.CapacityHelmLiftDerivative

/-! At zero scale these smooth three dimensional averages tend to
their mass times the point value. -/

noncomputable section
namespace Polygon.Strict.Helm.Lift
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff

local instance : (volume : Measure Space).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {r : ℝ} {F : Space → ℝ}

def weight := ∫ p, h 1 p

lemma weight_pos : 0 < weight := by
  refine integral_pos_of_integrable_nonneg_nonzero (smooth_h 1).continuous
    ((smooth_h 1).continuous.integrable_of_hasCompactSupport (cp_h one_pos))
    (fun p => div_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
      (by positivity)) (x:=0) ?_
  simp [h,g,a,d]

lemma normalize (hr : 0 < r) (F : Space → ℝ) :
    mean F r = ∫ p, F (r • p) * h 1 p := by
  have hn : Module.finrank ℝ Space = 3 := by simp [Space,Plane,Module.finrank_prod]
  have hh (p : Space) : h r (r • p) = h 1 p / r^3 := by
    have he : d (r • p) = r^2 * d p := by
      simp only [d,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_of_nonneg hr.le,smul_eq_mul]
      ring
    rw [h,h,a,a,he]
    field_simp
  have hs := Measure.integral_comp_smul_of_nonneg volume (fun p => F p * h r p) r (hR:=hr.le)
  simp_rw [hh,← mul_div_assoc] at hs
  rw [integral_div,hn,smul_eq_mul,← div_eq_inv_mul] at hs
  exact (div_left_inj' (show r^3 ≠ 0 by positivity)).mp hs.symm

lemma mean_limit (hf : Continuous F) :
    Tendsto (mean F) (𝓝[>] 0) (𝓝 (F 0 * weight)) := by
  have hc : ContinuousAt (fun r : ℝ => ∫ p, F (r • p) * h 1 p) 0 := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space) 1).exists_bound_of_continuousOn hf.continuousOn
    refine continuousAt_of_dominated (bound := fun p => C * ‖h 1 p‖)
      (Eventually.of_forall fun t =>
        ((hf.comp (show Continuous (fun p : Space => t • p) by fun_prop)).mul (smooth_h 1).continuous).aestronglyMeasurable)
      ?_ (((smooth_h 1).continuous.integrable_of_hasCompactSupport (cp_h one_pos)).norm.const_mul _)
      (Eventually.of_forall fun p => by fun_prop)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
    filter_upwards with p
    by_cases hp : ‖p‖ ≤ 1
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply hC
      rw [mem_closedBall,dist_zero_right,norm_smul]
      rw [mem_ball,dist_zero_right] at ht
      exact mul_le_one₀ ht.le (norm_nonneg _) hp
    simp [h,(outside one_pos (not_le.mp hp).le).2.1]
  have hh := hc.continuousWithinAt (s := Ioi (0:ℝ))
  simp only [ContinuousWithinAt,zero_smul,integral_const_mul] at hh
  exact hh.congr' ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono fun _ hr =>
    (normalize hr F).symm)

end Polygon.Strict.Helm.Lift
