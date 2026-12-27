import Polygon.BridgeFourMid

/-! # Scalar midpoint law and independence of its regression residual -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

lemma scalar_mean (A : RPath →L[ℝ] ℝ) : (∫ γ, A γ ∂standardReal) = 0 := by
  have h := A.integral_comp_comm (IsGaussian.hasGaussianLaw_id (μ := standardReal)).integrable
  rw [standardReal_spec.mean_path,map_zero] at h
  exact h

theorem scalar_independent : IndepFun M rest standardReal := by
  have hg := IsGaussian.hasGaussianLaw_id (μ := standardReal)
  have hi : Integrable (fun γ => M γ • rest γ) standardReal :=
    memLp_one_iff_integrable.mp ((hg.map rest).memLp_two.smul (scalar_L2 M))
  have hz : (∫ γ, M γ • rest γ ∂standardReal) = 0 := by
    ext t
    let L : RPath →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
    change L (∫ γ, M γ • rest γ ∂standardReal) = 0
    rw [← L.integral_comp_comm hi]
    exact M_rest t
  apply HasGaussianLaw.indepFun_of_covariance_strongDual (hg.map (M.prod rest))
  intro A B
  change cov[⇑(A.comp M), ⇑(B.comp rest); standardReal] = 0
  rw [covariance_eq_sub (scalar_L2 _) (scalar_L2 _),scalar_mean,zero_mul,sub_zero]
  have he (r : ℝ) : A r = A 1 * r := by
    simpa [mul_comm] using A.map_smul r (1 : ℝ)
  simp only [Pi.mul_apply, ContinuousLinearMap.comp_apply,he (M _),mul_assoc]
  rw [integral_const_mul]
  have h := B.integral_comp_comm hi
  rw [hz,map_zero] at h
  simp only [map_smul,smul_eq_mul] at h
  rw [h,mul_zero]

lemma M_law : standardReal.map M = gaussianReal 0 (1/4) := by
  have hg : HasGaussianLaw M standardReal :=
    (IsGaussian.hasGaussianLaw_id (μ := standardReal)).map M
  have hv : Var[M; standardReal] = 1/4 := by
    rw [← covariance_self hg.aemeasurable,covariance_eq_sub (scalar_L2 M) (scalar_L2 M),
      M_mean,zero_mul,sub_zero]
    exact M_sq
  rw [hg.map_eq_gaussianReal,M_mean,hv]
  congr 1
  apply NNReal.eq
  norm_num [Real.coe_toNNReal]

lemma M_density (x : ℝ) :
    gaussianPDFReal 0 (1/4) x = √(2/π) * exp (-2*x^2) := by
  simp only [gaussianPDFReal_def,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,sub_zero]
  rw [← Real.sqrt_inv,show (2*π*(1/4))⁻¹ = 2/π by ring,
    show -(x^2)/(2*(1/4)) = -2*x^2 by ring]

theorem M_interval {l u : ℝ} (h : l ≤ u) :
    standardReal.real (M ⁻¹' Ioc l u) = sqrt (2/π)*(∫ s in l..u, exp (-2*s^2)) := by
  rw [Measure.real,← Measure.map_apply M.measurable measurableSet_Ioc,M_law,
    gaussianReal_apply_eq_integral _ (by norm_num),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      (fun x _ => gaussianPDFReal_nonneg _ _ x)), intervalIntegral.integral_of_le h]
  simp_rw [M_density]
  rw [integral_const_mul]

end Polygon.Hinge.Tent.FourBridge
