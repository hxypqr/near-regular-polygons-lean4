import Polygon.OrbitWordParamConeMajorant

/-! # Uniform angular control of the absolute front density -/

noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory Hexagon.Packet
variable {a u k r s ω : ℝ}

lemma diffraction_abs (hu : 0 < u) (hk : 1 ≤ k) (A B : ℝ) :
    (∫ y in Ioi (0:ℝ), |exp (u*(-cosh y)) * angular (0+k*y) A B|) ≤ 4*π := by
  obtain ⟨f,hi,hm,he⟩ := sine_majorant hk (A+B)
  obtain ⟨g,hj,hn,hf⟩ := sine_majorant hk (A-B)
  have ht : IntegrableOn (fun y => (f y + g y)/2) (Ioi (0:ℝ)) := (hi.add hj).div_const 2
  have hs : (∫ y in Ioi (0:ℝ), (f y + g y)/2) ≤ 4*π := by
    rw [integral_div,integral_add hi hj]
    linarith
  refine le_trans ?_ hs
  simp only [← Real.norm_eq_abs]
  by_cases h : IntegrableOn (fun y => ‖exp (u*(-cosh y))*angular (0+k*y) A B‖) (Ioi (0:ℝ))
  · apply integral_mono_ae h ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    have h₀ := exp_le_one_iff.mpr (show u*(-cosh y) ≤ 0 from
      mul_nonpos_of_nonneg_of_nonpos hu.le (neg_nonpos.mpr (cosh_pos _).le))
    apply (mul_le_of_le_one_left (norm_nonneg _) h₀).trans
    rw [angular,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (he _ hy) (hf _ hy))) (by norm_num)
  · rw [integral_undef h]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact div_nonneg (add_nonneg ((abs_nonneg _).trans (he _ hy))
      ((abs_nonneg _).trans (hf _ hy))) (by norm_num)

lemma density_abs (hu : 0 < u) (hk : 1 ≤ k) (A B : ℝ) :
    (∫ q in Ioi (0:ℝ), |frontDensity k u A B q|) ≤
      4 * exp u * (4*π) := by
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    height_deriv height_inj (fun q => |frontDensity k u A B q|)
  rw [height_image] at he
  refine he.le.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (diffraction_abs hu hk A B)
    (show 0 ≤ 4 * exp u by positivity))
  rw [← integral_const_mul]
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have ht := congrArg abs (transport k u A B hy)
  simp only [smul_eq_mul,abs_mul,abs_abs,abs_of_pos (exp_pos _),
    abs_of_pos (show (0:ℝ)<4 by norm_num)] at ht ⊢
  exact ht

lemma average_abs_le (f : ℝ → ℝ) (q : ℝ) :
    |average f q| ≤ average (fun w => |f w|) q := by
  unfold average
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ Front.weight v by
    unfold Front.weight;positivity)]

lemma angular_abs (hu : 0 < u) (hk : 1 ≤ k) (A B : ℝ) :
    let f := Front.angularFactor A B k⁻¹
    IntegrableOn (fun q => exp (-(u*q)) * average (fun w => |f w|) q) (Ioi (0:ℝ)) ∧
    (∫ q in Ioi (0:ℝ), exp (-(u*q)) * average (fun w => |f w|) q) ≤
      4 * exp u * (4*π) * (√π / √u) := by
  intro f
  have he (q) : pulse u (fun w => |f w|) q = |frontDensity k u A B q| := by
    rw [pulse,frontDensity,abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg (sqrt_nonneg _)]
  have hi : IntegrableOn (pulse u (fun w => |f w|)) (Ioi (0:ℝ)) := by
    rw [funext he]
    exact (front_integrable hu (by linarith : 0 < k) A B).abs
  refine ⟨(average_laplace hu hi).1,?_⟩
  rw [(average_laplace hu hi).2,funext he]
  exact mul_le_mul_of_nonneg_right (density_abs hu hk A B) (by positivity)

end Polygon.CornerRate.Angle.Sommerfeld
