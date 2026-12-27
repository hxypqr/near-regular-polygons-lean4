import Polygon.OrbitHexWaveSommerfeldAngular

/-! Abel damping and removal of the damping in the diffracted integral.
The estimates include parameters on the geometric front. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

def diffraction (k u A B d : ℝ) :=
  ∫ y in Ioi (0:ℝ), exp (u*(-cosh y)) * angular (d+k*y) A B

variable {k u d : ℝ}

lemma angular_meas (k d A B : ℝ) : Measurable (fun y => angular (d+k*y) A B) := by
  unfold angular sine
  fun_prop

lemma diffraction_limit (hk : 0 < k) (hu : 0 < u) (A B : ℝ) :
    Tendsto (diffraction k u A B) (𝓝[>] (0:ℝ)) (𝓝 (diffraction k u A B 0)) := by
  obtain ⟨C,hC⟩ := angular_bound A B
  unfold diffraction
  refine tendsto_integral_filter_of_dominated_convergence _
    ?_ ?_ ((weight_integrable hu).norm.mul_const C) ?_
  · exact Eventually.of_forall fun d => Measurable.aestronglyMeasurable
      ((show Measurable (fun y : ℝ => exp (u*(-cosh y))) by fun_prop).mul (angular_meas k d A B))
  · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ (by positivity)) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have ht : Tendsto (fun d : ℝ => d+k*y) (𝓝[>] (0:ℝ)) (𝓝 (0+k*y)) :=
    (show ContinuousAt (fun d : ℝ => d+k*y) 0 by fun_prop).continuousWithinAt
  exact ((angular_continuous (show 0 < 0+k*y by positivity) A B).tendsto.comp ht).const_mul _

lemma geometric_weight (hd : 0 < d) :
    Summable (fun n : ℕ => exp (-((n+1:ℝ)*d))) := by
  have h := summable_geometric_of_lt_one (exp_pos (-d)).le (exp_lt_one_iff.mpr (by linarith))
  apply (h.mul_right (exp (-d))).congr
  intro n
  rw [← exp_nat_mul,← exp_add]
  ring_nf

lemma diffraction_sum (hk : 0 < k) (hu : 0 < u) (hd : 0 < d) (A B : ℝ) :
    HasSum (fun n : ℕ => exp (-((n+1:ℝ)*d)) * sin ((n+1:ℝ)*A) *
      cos ((n+1:ℝ)*B) * diffracted ((n+1:ℝ)*k) u) (diffraction k u A B d) := by
  let w (y : ℝ) := exp (u*(-cosh y))
  let e (n : ℕ) := exp (-((n+1:ℝ)*d))
  let F (n : ℕ) (y : ℝ) :=
    w y * (exp (-((n+1:ℝ)*(d+k*y))) * sin ((n+1:ℝ)*A) * cos ((n+1:ℝ)*B))
  have hw : IntegrableOn w (Ioi (0:ℝ)) := weight_integrable hu
  have H (n : ℕ) : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), ‖F n y‖ ≤ e n * ‖w y‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    unfold F
    rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos (-((n+1:ℝ)*(d+k*y)))).le,
      Real.norm_eq_abs (sin _),Real.norm_eq_abs (cos _),mul_comm (e n)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
    refine (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)).trans ?_
    unfold e
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity)))
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi (0:ℝ)) :=
    (hw.norm.const_mul (e n)).mono' (show Continuous (F n) by unfold F w;fun_prop).aestronglyMeasurable
      (H n)
  have hs : Summable (fun n => ∫ y in Ioi (0:ℝ), ‖F n y‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      ?_ ((geometric_weight hd).mul_right (∫ y in Ioi (0:ℝ), ‖w y‖))
    intro n
    rw [← integral_const_mul]
    exact integral_mono_ae (hi n).norm (hw.norm.const_mul (e n)) (H n)
  have hf : (∫ y in Ioi (0:ℝ), ∑' n, F n y) = diffraction k u A B d := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    exact ((angular_sum (show 0 < d+k*y from add_pos hd (mul_pos hk hy)) A B).mul_left
      (w y)).tsum_eq
  rw [← hf]
  refine (hasSum_integral_of_summable_integral_norm hi hs).congr_fun ?_
  intro n
  rw [diffracted,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold F w
  rw [show -((n+1:ℝ)*(d+k*y)) = -((n+1:ℝ)*d) + -((n+1:ℝ)*k*y) by ring,exp_add]
  ring

end Polygon.CornerRate.Angle.Sommerfeld
