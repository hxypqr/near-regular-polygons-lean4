import Polygon.OrbitHexWaveConeIntegral

/-! Convolution of the two one-sided inverse square root factors.
This is the source of the angular arcsine density in the physical
diffraction profile. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory Hexagon.Packet.Front

def pulse (u : ℝ) (f : ℝ → ℝ) (q : ℝ) := exp (-(u*q)) * f q / √q

def average (f : ℝ → ℝ) (q : ℝ) := ∫ v in Ioc (0:ℝ) 1, weight v * f (q*v)

variable (u : ℝ) (f : ℝ → ℝ)

lemma pulse_product {q v : ℝ} (hq : 0 < q) (hv : v ∈ Ioo (0:ℝ) 1) :
    q * (pulse u f (q*v) * pulse u (fun _ => 1) (q-q*v)) =
      exp (-(u*q)) * (weight v * f (q*v)) := by
  rw [pulse,pulse,weight,mul_one,div_mul_div_comm,← sqrt_mul (mul_nonneg hq.le hv.1.le),
    show q*v*(q-q*v) = q^2*(v*(1-v)) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hq.le,
    mul_right_comm (exp _) (f _),← exp_add,show -(u*(q*v)) + -(u*(q-q*v)) = -(u*q) by ring]
  rw [← mul_div_assoc,mul_div_mul_left _ _ hq.ne']
  ring

lemma collapse {q : ℝ} (hq : 0 < q) :
    (∫ y in Ioo (0:ℝ) q, pulse u f y * pulse u (fun _ => 1) (q-y)) =
      exp (-(u*q)) * average f q := by
  let g := fun y => pulse u f y * pulse u (fun _ => 1) (q-y)
  have h := intervalIntegral.smul_integral_comp_mul_left g (a:=0) (b:=1) q
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hq.le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo,smul_eq_mul] at h
  change (∫ y in Ioo (0:ℝ) q, g y) = _
  rw [← h,average,integral_Ioc_eq_integral_Ioo,← integral_const_mul,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hv => pulse_product u f hq hv)

def extend (g : ℝ → ℝ) : ℝ → ℝ := (Ioi (0:ℝ)).indicator g

lemma convolve (q : ℝ) :
    (∫ y, extend (pulse u f) y * extend (pulse u (fun _ => 1)) (q-y)) =
      extend (fun q => exp (-(u*q)) * average f q) q := by
  have he : (fun y => extend (pulse u f) y * extend (pulse u (fun _ => 1)) (q-y)) =
      (Ioo (0:ℝ) q).indicator (fun y => pulse u f y * pulse u (fun _ => 1) (q-y)) := by
    funext y
    by_cases hy : 0 < y
    · by_cases h : y < q
      · simp [extend,hy,h,sub_pos.mpr h]
      · simp [extend,hy,h,sub_pos]
    simp [extend,hy]
  rw [he,integral_indicator measurableSet_Ioo]
  by_cases h : 0 < q
  · rw [extend,indicator_of_mem (mem_Ioi.mpr h),collapse u f h]
  rw [extend,indicator_of_notMem (notMem_Ioi.mpr (le_of_not_gt h)),
    Ioo_eq_empty_of_le (le_of_not_gt h),setIntegral_empty]

end Polygon.CornerRate.Angle.Sommerfeld
