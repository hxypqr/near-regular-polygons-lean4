import Polygon.TailPole

/-! A symmetric difference removes the nonintegrable tail at time zero. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory

def diff (v : ℂ) (a s : ℝ) := v / shift v a s - v / shift v (-a) s

variable {v : ℂ} {a : ℝ}

lemma diff_cont (hv : OnRay v) (ha : 0 < a) : Continuous (diff v a) := by
  exact (continuous_const.div (by unfold shift;fun_prop) (shift_ne hv ha.ne')).sub
    (continuous_const.div (by unfold shift;fun_prop) (shift_ne hv (neg_ne_zero.mpr ha.ne')))

lemma diff_int (hv : OnRay v) (ha : 0 < a) : Integrable (diff v a) := by
  let C := (1 + 4 / a^2) * (‖v‖ * (2*a))
  refine (integrable_inv_one_add_sq.const_mul C).mono' (diff_cont hv ha).aestronglyMeasurable ?_
  filter_upwards with s
  let A := ‖shift v a s‖ * ‖shift v (-a) s‖
  have h₁ : (a/2)*(a/2) ≤ A := by
    have h := shift_lower hv (-a) s
    rw [abs_neg,abs_of_pos ha] at h
    exact mul_le_mul (by simpa only [abs_of_pos ha] using shift_lower hv a s) h
      (half_pos ha).le (norm_nonneg _)
  have h₂ : s^2 ≤ A := by
    rw [← sq_abs,sq]
    exact mul_le_mul (abs_le_shift hv a s) (abs_le_shift hv (-a) s)
      (abs_nonneg _) (norm_nonneg _)
  have h₃ : 1+s^2 ≤ (1+4/a^2)*A := by
    have hk : 1 ≤ 4/a^2*A := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith only [h₁]
    linarith only [h₂,hk]
  have he : diff v a s = v * (-(2*a:ℂ)) / (shift v a s * shift v (-a) s) := by
    rw [diff,div_sub_div _ _ (shift_ne hv ha.ne' s)
      (shift_ne hv (neg_ne_zero.mpr ha.ne') s)]
    congr 1
    unfold shift
    push_cast
    ring
  rw [he,norm_div,norm_mul,norm_neg,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg ha.le,norm_mul]
  change ‖v‖ * (2*a) / A ≤ C * (1+s^2)⁻¹
  have hp : 0 < A := (mul_pos (half_pos ha) (half_pos ha)).trans_le h₁
  rw [← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity)]
  unfold C
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ ‖v‖ * (2*a))).trans
    (le_of_eq (by ring))

end Polygon.Tail
