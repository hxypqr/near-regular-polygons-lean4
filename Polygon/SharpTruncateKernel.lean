import Polygon.Basic

/-! # Heat-weight variation as a function of the inverse eigenvalue
The larger eigenvalue may be arbitrarily far from the smaller one. -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Real

private lemma controlled {x y t : ℝ} (hx : 0 < x) (hy : x ≤ y) (ht : 0 < t) :
    1 - exp (t*x - t*y) ≤ 2*(1+t)*(1+x)^2 * (x⁻¹ - y⁻¹) := by
  have hp := hx.trans_le hy
  have hd : 0 ≤ x⁻¹ - y⁻¹ := sub_nonneg.mpr (by simpa only [one_div] using one_div_le_one_div_of_le hx hy)
  have he : y-x = (x*y)*(x⁻¹-y⁻¹) := by field_simp
  by_cases h : y ≤ 2*x
  · have hb : t * (x*y) ≤ 2*(1+t)*(1+x)^2 := by
      have hh : t * (x*y) ≤ t * (x*(2*x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hx.le) ht.le
      exact hh.trans (by nlinarith [mul_nonneg ht.le hx.le])
    calc
      _ ≤ t*(y-x) := by linarith [add_one_le_exp (t*x-t*y)]
      _ = t*(x*y)*(x⁻¹-y⁻¹) := by rw [he,← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hd
  have hh : 1 ≤ 2*x*(x⁻¹ - y⁻¹) := by
    field_simp
    linarith
  have hu : 2*x ≤ 2*(1+t)*(1+x)^2 := by
    nlinarith [mul_nonneg ht.le hx.le, mul_nonneg ht.le (sq_nonneg x)]
  exact (sub_le_self _ (exp_pos _).le).trans (hh.trans
    (mul_le_mul_of_nonneg_right hu hd))

theorem weight_shift {x y t : ℝ} (hx : 0 < x) (hy : x ≤ y) (ht : 0 < t) :
    exp (-t*x) - exp (-t*y) ≤ exp (-t*x) * (2*(1+t)*(1+x)^2 * (x⁻¹ - y⁻¹)) := by
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (controlled hx hy ht) (exp_pos _).le)
  rw [mul_sub,mul_one,← exp_add,show -t*x + (t*x-t*y) = -t*y by ring]

end Polygon.Sharp.Truncate
