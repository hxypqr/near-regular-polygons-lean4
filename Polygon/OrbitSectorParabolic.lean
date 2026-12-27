import Polygon.OrbitAngleBessel

/-! # A Gaussian translation for the modified Bessel transform

On the region v > y² integrate in either order. For fixed y a translation
reduces the integral to a gamma weight. The y integral is then an ordinary
translated Gaussian. Comparing with c = 0 removes both normalization factors.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

def parabolic (ν a c : ℝ) (p : ℝ × ℝ) :=
  if p.2 ^ 2 < p.1 then (p.1-p.2^2)^(ν-1/2) * exp (-(a*p.1)+c*p.2) else 0

private def weight (ν a : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator fun t => t^(ν-1/2) * exp (-(a*t))

variable {ν a : ℝ}

lemma parabolic_pos (ν a c v y : ℝ) : 0 ≤ parabolic ν a c (v,y) := by
  unfold parabolic
  split_ifs with hy
  · exact mul_nonneg (rpow_nonneg (sub_nonneg.mpr hy.le) _) (exp_pos _).le
  exact le_rfl

private lemma shift (ν a c y : ℝ) :
    (fun v => parabolic ν a c (v,y)) =
      fun v => exp (-a*y^2+c*y) * weight ν a (v-y^2) := by
  funext v
  simp only [parabolic,weight,indicator,mem_Ioi,sub_pos]
  split_ifs
  · rw [show -(a*v)+c*y = (-a*y^2+c*y)+ (-(a*(v-y^2))) by ring,exp_add]
    ring
  rw [mul_zero]

private lemma gaussian_shift (ha : 0 < a) (c : ℝ) :
    (fun y => exp (-a*y^2+c*y)) =
      fun y => exp (c^2/(4*a)) * exp (-a*(y-c/(2*a))^2) := by
  funext y
  rw [← exp_add]
  congr 1
  field_simp
  ring

private lemma slice_integral (ν a c y : ℝ) :
    (∫ v, parabolic ν a c (v,y)) = exp (-a*y^2+c*y) * (∫ v, weight ν a v) := by
  rw [shift,integral_const_mul,integral_sub_right_eq_self]

lemma parabolic_int (hν : 1 ≤ ν) (ha : 0 < a) (c : ℝ) :
    Integrable (parabolic ν a c) (volume.prod volume) := by
  have hc : Measurable (parabolic ν a c) := by
    unfold parabolic
    apply Measurable.ite (measurableSet_lt (measurable_snd.pow_const 2) measurable_fst)
    · exact Continuous.measurable (Continuous.mul ((continuous_rpow_const
        (by linarith : 0 ≤ ν-1/2)).comp (by fun_prop)) (by fun_prop))
    exact measurable_const
  apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
  constructor
  · have hi : Integrable (weight ν a) volume := by
      apply (integrable_indicator_iff measurableSet_Ioi).mpr
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow
        (by linarith : -1 < ν-1/2) (le_refl (1:ℝ)) ha
      simpa only [rpow_one,neg_mul] using h
    filter_upwards with y
    rw [shift]
    exact (hi.comp_sub_right _).const_mul _
  have hi : Integrable (fun y => exp (-a*y^2+c*y)) volume := by
    rw [gaussian_shift ha]
    exact ((integrable_exp_neg_mul_sq ha).comp_sub_right _).const_mul _
  simp_rw [Real.norm_of_nonneg (parabolic_pos _ _ _ _ _),slice_integral]
  exact hi.mul_const _

theorem parabolic_translation (hν : 1 ≤ ν) (ha : 0 < a) (c : ℝ) :
    (∫ v, ∫ y, parabolic ν a c (v,y)) =
      exp (c^2/(4*a)) * (∫ v, ∫ y, parabolic ν a 0 (v,y)) := by
  rw [← integral_prod _ (parabolic_int hν ha c),← integral_prod _ (parabolic_int hν ha 0),
    integral_prod_symm _ (parabolic_int hν ha c),integral_prod_symm _ (parabolic_int hν ha 0)]
  simp_rw [slice_integral,zero_mul,add_zero]
  rw [integral_mul_const,integral_mul_const,gaussian_shift ha,integral_const_mul]
  rw [integral_sub_right_eq_self (fun y : ℝ => exp (-a*y^2)),mul_assoc]

end CornerRate.Sector
end Polygon
