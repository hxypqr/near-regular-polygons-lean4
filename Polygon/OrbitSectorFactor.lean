import Polygon.OrbitSectorSplitDef

/-! # Scalar Gaussian transition densities and their first cut -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction

def g (h x : ℝ) := (sqrt (2*π*h))⁻¹ * exp (-(x^2)/(2*h))

lemma g_nonneg (h x : ℝ) : 0 ≤ g h x := by unfold g; positivity

lemma g_bound {h : ℝ} (hh : 0 < h) (x : ℝ) : g h x ≤ (sqrt (2*π*h))⁻¹ := by
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))

lemma reflect (h a v : ℝ) :
    g h (a-v) * (1-exp (-2*a*v/h)) = g h (a-v) - g h (a+v) := by
  rw [mul_sub,mul_one]
  unfold g
  rw [mul_assoc (sqrt (2*π*h))⁻¹,← exp_add,show -(a-v)^2/(2*h) + -2*a*v/h = -(a+v)^2/(2*h) by
    simp only [div_eq_mul_inv,mul_inv]; ring]

variable (c : Cut) {h : ℝ}

lemma factor_exp (hh : 0 < h) (a b z : ℝ) :
    -(a-mid c h a b z)^2/(2*(h*c.a)) + -(mid c h a b z-b)^2/(2*(h*c.b)) =
      -(a-b)^2/(2*h) + -(z^2)/(2*1) := by
  have ha := c.ha
  have hb := c.hb
  have he (v : ℝ) : -(a-v)^2/(2*(h*c.a)) + -(v-b)^2/(2*(h*c.b)) =
      -(a-b)^2/(2*h) + -(v-(c.b*a+c.a*b))^2/(2*(h*c.a*c.b)) := by
    field_simp
    rw [show c.b = 1-c.a by linarith [c.total]]
    ring
  rw [he,mid,show c.b*a+c.a*b - sqrt (h*c.a*c.b)*z - (c.b*a+c.a*b) =
    -(sqrt (h*c.a*c.b)*z) by ring,neg_sq,mul_pow,sq_sqrt (by positivity)]
  field_simp

lemma factor (hh : 0 < h) (a b z : ℝ) :
    g (h*c.a) (a-mid c h a b z) * g (h*c.b) (mid c h a b z-b) * sqrt (h*c.a*c.b) =
    g h (a-b) * g 1 z := by
  have ha := c.ha
  have hb := c.hb
  unfold g
  rw [mul_mul_mul_comm,← exp_add,factor_exp c hh,mul_mul_mul_comm (sqrt (2*π*h))⁻¹,
    ← exp_add, mul_right_comm]
  congr 1
  rw [← mul_inv,← mul_inv,← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
  have H : sqrt (2*π*(h*c.a)*(2*π*(h*c.b))) =
      sqrt (2*π*h*(2*π*1)) * sqrt (h*c.a*c.b) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    ring
  rw [H,mul_inv]
  field_simp

end Hinge.Tent.FourBridge.Scalar
end Polygon
