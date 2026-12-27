import Polygon.OrbitWordParamConePeriod

/-! # The geometrical image sum at a non-grazing pair of rays -/

noncomputable section
namespace Polygon.CornerRate.Angle.Geometric
open Real MeasureTheory Set Filter Topology Sommerfeld
variable {d k a : ℝ}

def geometric (k u B d : ℝ) :=
  (1/2) * ∫ x in Ioc (-π) π, exp (u*cos x) * Sommerfeld.poissonKernel d (k*x - B)

def sheets (k B : ℝ) := labels (k*(-π) + -B) (k*π + -B)

def images (k u B : ℝ) :=
  ∑ j ∈ sheets k B, if |(B+j*(2*π))/k| < π then exp (u*cos ((B+j*(2*π))/k)) else 0

lemma unfolding_eq (hk : 0 < k) (hd : 0 < d) (u B : ℝ) :
    geometric k u B d = (1/2) * k⁻¹ *
      ∑ j ∈ sheets k B, ∫ x in Ioc (-π) π, Sommerfeld.poissonKernel d x * sample k u B j x := by
  classical
  let g (y : ℝ) := weight k u B y * Sommerfeld.poissonKernel d y
  have hc : Continuous g := (show Continuous (weight k u B) by unfold weight;fun_prop).mul
    (kernel_cont hd)
  have hi : IntegrableOn g (Ioc (k*(-π) + -B) (k*π + -B)) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have he (x : ℝ) : exp (u*cos x) * Sommerfeld.poissonKernel d (k*x - B) = g (k*x + -B) := by
    unfold g
    rw [weight,show k*x + -B + B = k*x by ring,mul_div_cancel_left₀ _ hk.ne',sub_eq_add_neg]
  unfold geometric
  simp_rw [he]
  rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    intervalIntegral.integral_comp_mul_add g hk.ne',
    intervalIntegral.integral_of_le (add_le_add_left (mul_le_mul_of_nonneg_left
      (neg_le_self pi_pos.le) hk.le) _),smul_eq_mul,partition hi,← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  change (shift k B).indicator g (x+j*(2*π)) = Sommerfeld.poissonKernel d x * sample k u B j x
  rw [sample,indicator_apply,indicator_apply]
  split_ifs
  · unfold g
    rw [Sommerfeld.poissonKernel,Sommerfeld.poissonKernel,cos_add_int_mul_two_pi,mul_comm]
  · rw [mul_zero]

lemma sample_zero {B : ℝ} (hk : 0 < k) (u : ℝ) (j : ℤ)
    (hB : |(B+j*(2*π))/k| ≠ π) :
    sample k u B j 0 =
      if |(B+j*(2*π))/k| < π then exp (u*cos ((B+j*(2*π))/k)) else 0 := by
  classical
  have h : j*(2*π) ∈ shift k B ↔ |(B+j*(2*π))/k| < π := by
    rw [shift,mem_Ioc]
    constructor
    · intro hx
      refine lt_of_le_of_ne (abs_le.mpr ⟨(le_div_iff₀ hk).mpr ?_,(div_le_iff₀ hk).mpr ?_⟩) hB
      · linarith [hx.1]
      · linarith [hx.2]
    · rw [abs_lt,lt_div_iff₀ hk,div_lt_iff₀ hk]
      rintro ⟨h₁,h₂⟩
      constructor <;> linarith
  rw [sample,zero_add,indicator_apply]
  simp only [h,weight,add_comm (j*(2*π)) B]

theorem geometric_limit {B : ℝ} (hk : 0 < k) (u : ℝ)
    (hB : ∀ j : ℤ, |(B+j*(2*π))/k| ≠ π) :
    Tendsto (geometric k u B) (𝓝[>] (0:ℝ)) (𝓝 (π/(2*k)*images k u B)) := by
  have h := (tendsto_finsetSum (sheets k B) fun j _ =>
    approximate (sample_meas k u B j) (sample_bound k u B j) (sample_cont hk u j (hB j))).const_mul
      ((1/2) * k⁻¹)
  have he : (1/2) * k⁻¹ * (∑ j ∈ sheets k B, π * sample k u B j 0) =
      π/(2*k)*images k u B := by
    rw [← Finset.mul_sum,mul_comm π,← mul_assoc,mul_right_comm,images,
      show (1/2)*k⁻¹*π = π/(2*k) by field_simp]
    exact congrArg (fun x => π/(2*k)*x)
      (Finset.sum_congr rfl fun j _ => sample_zero hk u j (hB j))
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd using (unfolding_eq hk hd u B).symm

end Polygon.CornerRate.Angle.Geometric
