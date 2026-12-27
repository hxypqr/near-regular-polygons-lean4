import Polygon.OrbitSectorParabolic

/-! # Weighted transform for a Bessel profile at any positive radius -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

variable {ν a v : ℝ}

private lemma scale_point (ν a c : ℝ) (hv : 0 < v) (s : ℝ) :
    sqrt v * parabolic ν a c (v,sqrt v*s) = (Ioo (-1:ℝ) 1).indicator
      (fun s => (v^ν * exp (-(a*v))) * (Angle.psi ν s * exp (s*(c*sqrt v)))) s := by
  have he : (sqrt v*s)^2 < v ↔ s ∈ Ioo (-1:ℝ) 1 := by
    rw [mul_pow,sq_sqrt hv.le]
    constructor
    · intro h
      have h' : s^2 < 1 := (mul_lt_mul_iff_right₀ hv).mp (by simpa using h)
      exact ⟨by nlinarith [sq_nonneg (s+1)],by nlinarith [sq_nonneg (s-1)]⟩
    intro h
    exact (mul_lt_of_lt_one_right hv (by nlinarith [h.1,h.2]))
  simp only [parabolic,he,indicator]
  split_ifs with hs
  · have ht : 0 ≤ 1-s^2 := by nlinarith [hs.1,hs.2]
    rw [mul_pow,sq_sqrt hv.le,show v-v*s^2 = v*(1-s^2) by ring,mul_rpow hv.le ht,
      exp_add,show c*(sqrt v*s) = s*(c*sqrt v) by ring, Angle.psi]
    have hv' : sqrt v * v^(ν-1/2) = v^ν := by
      rw [sqrt_eq_rpow,← rpow_add hv,show (1:ℝ)/2+(ν-1/2) = ν by ring]
    rw [← hv']
    ring
  rw [mul_zero]

lemma parabolic_slice (ν a c : ℝ) (hv : 0 < v) :
    (∫ y, parabolic ν a c (v,y)) = (v^ν * exp (-(a*v))) *
      ∫ s in Ioc (-1:ℝ) 1, Angle.psi ν s * exp (s*(c*sqrt v)) := by
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun y => parabolic ν a c (v,y)) (sqrt v) (hR:=sqrt_nonneg _)
  simp only [smul_eq_mul,Module.finrank_self,pow_one] at he
  rw [← mul_inv_cancel_left₀ (sqrt_pos_of_pos hv).ne' (∫ y, parabolic ν a c (v,y)),
    ← he,← integral_const_mul]
  simp_rw [scale_point ν a c hv]
  rw [integral_indicator measurableSet_Ioo,integral_const_mul,← integral_Icc_eq_integral_Ioo,
    integral_Icc_eq_integral_Ioc]

lemma parabolic_zero (hν : 1 ≤ ν) (ha : 0 < a) :
    (∫ v, ∫ y, parabolic ν a 0 (v,y)) =
      (1/a)^(ν+1) * Gamma (ν+1) * Angle.beta ν := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < ν+1) ha
  rw [add_sub_cancel_right] at he
  rw [← he,← integral_mul_const,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : 0 < v
  · rw [indicator_of_mem (show v ∈ Ioi 0 from hv),parabolic_slice _ _ _ hv]
    simp [Angle.beta,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  rw [indicator_of_notMem (show v ∉ Ioi 0 from hv)]
  have hn (y : ℝ) : ¬ y^2 < v := not_lt.mpr ((le_of_not_gt hv).trans (sq_nonneg y))
  simp [parabolic,hn]

lemma bessel_slice (ν a : ℝ) {c : ℝ} (hc : 0 ≤ c) (hv : 0 < v) :
    v^(ν/2) * exp (-(a*v)) * Angle.bessel ν (c*sqrt v) =
      c^ν/(2^ν * Gamma (ν+1) * Angle.beta ν) * (∫ y, parabolic ν a c (v,y)) := by
  rw [parabolic_slice ν a c hv,Angle.bessel]
  have hp : (c*sqrt v)^ν = c^ν * v^(ν/2) := by
    rw [mul_rpow hc (sqrt_nonneg _),sqrt_eq_rpow,← rpow_mul hv.le,
      show (1:ℝ)/2*ν = ν/2 by ring]
  simp_rw [hp,mul_left_comm (Angle.psi ν _) (c^ν * v^(ν/2))]
  rw [integral_const_mul]
  have hq : v^(ν/2)*v^(ν/2) = v^ν := by rw [← rpow_add hv,add_halves]
  rw [← hq]
  ring

theorem weighted_bessel (hν : 1 ≤ ν) (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun v => v^(ν/2) * exp (-(a*v)) * Angle.bessel ν (c*sqrt v)) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ), v^(ν/2) * exp (-(a*v)) * Angle.bessel ν (c*sqrt v)) =
      c^ν / 2^ν * (1/a)^(ν+1) * exp (c^2/(4*a)) := by
  let D := c^ν/(2^ν * Gamma (ν+1) * Angle.beta ν)
  constructor
  · refine ((parabolic_int hν ha c).integral_prod_left.const_mul D).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (bessel_slice ν a hc hv).symm
  have hb := Angle.beta_pos hν
  have hg := Gamma_pos_of_pos (by linarith : 0 < ν+1)
  have he : (∫ v in Ioi (0:ℝ), v^(ν/2) * exp (-(a*v)) * Angle.bessel ν (c*sqrt v)) =
      D * (∫ v, ∫ y, parabolic ν a c (v,y)) := by
    rw [← integral_const_mul,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : 0 < v
    · rw [indicator_of_mem (show v ∈ Ioi 0 from hv)]
      exact bessel_slice ν a hc hv
    rw [indicator_of_notMem (show v ∉ Ioi 0 from hv)]
    have hn (y : ℝ) : ¬ y^2 < v := not_lt.mpr ((le_of_not_gt hv).trans (sq_nonneg y))
    simp [parabolic,hn]
  rw [he,parabolic_translation hν ha,parabolic_zero hν ha]
  unfold D
  field_simp

end CornerRate.Sector
end Polygon
