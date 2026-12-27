import Mathlib

/-! # Comparing heat weights at two times

Convexity of the exponential controls the change in the factor
1 − exp(−t d). The independent factor exp(−t x) supplies the
exponential decay for all terms above the cutoff H.
-/

noncomputable section
namespace Polygon.Clusters
open Real

variable {x y H d t₀ t : ℝ}

theorem exp_diff_nonneg (ht : 0 ≤ t) (hxy : x ≤ y) :
    0 ≤ exp (-t*x) - exp (-t*y) :=
  sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr ht)))

lemma exp_compare (ht : t₀ ≤ t) (hh : H ≤ x) :
    exp (-t*x) ≤ exp (-(t-t₀)*H) * exp (-t₀*x) := by
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht)]

lemma gap_compare (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (d : ℝ) :
    1 - exp (-t*d) ≤ t/t₀ * (1 - exp (-t₀*d)) := by
  have ht' := ht₀.trans_le ht
  have h := convexOn_exp.2 (Set.mem_univ (-t*d)) (Set.mem_univ (0:ℝ))
    (div_nonneg ht₀.le ht'.le)
    (sub_nonneg.mpr ((div_le_one ht').mpr ht)) (add_sub_cancel ..)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at h
  rw [show t₀/t*(-t*d) = -t₀*d by field_simp] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ ht₀]
  have hh := mul_le_mul_of_nonneg_right h ht'.le
  rw [add_mul,sub_mul,mul_comm (t₀/t) (exp _),mul_assoc,
    div_mul_cancel₀ _ ht'.ne'] at hh
  linarith

lemma exp_diff_factor (t x y : ℝ) :
    exp (-t*x) - exp (-t*y) = exp (-t*x) * (1-exp (-t*(y-x))) := by
  rw [mul_sub,mul_one,← exp_add,show -t*x + -t*(y-x) = -t*y by ring]

/-- The pointwise heat-trace comparison. Equality of the two times
or of the two eigenvalues is allowed. -/
theorem exp_diff_le (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hh : H ≤ x) (hxy : x ≤ y) :
    exp (-t*x) - exp (-t*y) ≤
      t/t₀ * exp (-(t-t₀)*H) * (exp (-t₀*x) - exp (-t₀*y)) := by
  have ht' := ht₀.trans_le ht
  have hd : 0 ≤ 1 - exp (-t*(y-x)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hxy)))
  rw [exp_diff_factor, exp_diff_factor t₀]
  exact (mul_le_mul (exp_compare ht hh) (gap_compare ht₀ ht _) hd
    (by positivity)).trans_eq (by ring)

end Polygon.Clusters
