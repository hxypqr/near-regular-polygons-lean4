import Mathlib

/-! One-sided interval probabilities for the standard normal law.
The density factors are computed by the fundamental theorem of
calculus. The endpoint itself is never conditioned upon. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory

def normalMass (a b : ℝ) := (gaussianReal 0 1).real (Ioo a b)

lemma normalMass_eq {a b : ℝ} (h : a ≤ b) :
    normalMass a b = ∫ x in a..b, gaussianPDFReal 0 1 x := by
  rw [normalMass,Measure.real,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
      (fun x _ => gaussianPDFReal_nonneg _ _ x)),
    intervalIntegral.integral_of_le h,Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma normal_primitive (a : ℝ) :
    HasDerivAt (fun u => ∫ x in a..u, gaussianPDFReal 0 1 x) (gaussianPDFReal 0 1 a) a := by
  have hc : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma normalMass_right (a : ℝ) : Tendsto (fun ε => normalMass a (a+ε)/ε)
    (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 a)) := by
  apply (normal_primitive a).tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
  rw [normalMass_eq (le_add_of_nonneg_right h.le),intervalIntegral.integral_same,
    sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma normalMass_left (a : ℝ) : Tendsto (fun ε => normalMass (a-ε) a/ε)
    (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 a)) := by
  have hn : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).neg
    filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
    exact neg_ne_zero.mpr h.ne'
  apply ((normal_primitive a).tendsto_slope_zero.comp hn).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
  simp only [Function.comp_def]
  rw [normalMass_eq (sub_le_self _ h.le),intervalIntegral.integral_same,
    sub_zero,smul_eq_mul,← sub_eq_add_neg,intervalIntegral.integral_symm a (a-ε),inv_neg,
    div_eq_mul_inv]
  ring

lemma normalMass_squeeze {t p : ℝ}
    (hl : ∀ᶠ ε in 𝓝[>] 0, normalMass (2*t) (2*t+ε) ≤ p * normalMass (-ε) 0)
    (hu : ∀ᶠ ε in 𝓝[>] 0, p * normalMass 0 ε ≤ normalMass (2*t-ε) (2*t)) :
    p = exp (-2*t^2) := by
  have h₁ := normalMass_left 0
  have h₂ := normalMass_right 0
  simp only [zero_sub] at h₁
  simp only [zero_add] at h₂
  have he : p * gaussianPDFReal 0 1 0 = gaussianPDFReal 0 1 (2*t) := by
    apply le_antisymm
    · apply le_of_tendsto_of_tendsto (h₂.const_mul p) (normalMass_left _)
      filter_upwards [hu,self_mem_nhdsWithin] with ε h (hε : 0 < ε)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h hε.le
    · apply le_of_tendsto_of_tendsto (normalMass_right _) (h₁.const_mul p)
      filter_upwards [hl,self_mem_nhdsWithin] with ε h (hε : 0 < ε)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h hε.le
  apply mul_right_cancel₀ (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
  rw [he]
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,
    zero_div,exp_zero,mul_one]
  rw [show -(2*t)^2/2 = -2*t^2 by ring,mul_comm]

end Polygon.CornerRate
