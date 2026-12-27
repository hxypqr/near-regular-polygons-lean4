import Polygon.ClusterExponential

/-! # Linear bounds for differences of heat weights -/

noncomputable section
namespace Polygon.Clusters
open Real Filter
open scoped Topology

variable {x y t : ℝ}

theorem exp_diff_upper (x y t : ℝ) :
    exp (-t*x) - exp (-t*y) ≤ t * exp (-t*x) * (y-x) := by
  rw [exp_diff_factor]
  have h : 1 - exp (-t*(y-x)) ≤ t*(y-x) := by
    linarith only [add_one_le_exp (-t*(y-x))]
  exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq (by ring)

theorem exp_diff_lower (x y t : ℝ) :
    t * exp (-t*y) * (y-x) ≤ exp (-t*x) - exp (-t*y) := by
  linarith only [exp_diff_upper y x t]

theorem abs_exp_diff_le (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    |exp (-t*x) - exp (-t*y)| ≤ t*|x-y| := by
  have he (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      |exp (-t*a) - exp (-t*b)| ≤ t*|b-a| := by
    rw [abs_of_nonneg (exp_diff_nonneg ht hab),abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (exp_diff_upper a b t).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right ht (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) ha))) (sub_nonneg.mpr hab))
  rcases le_total x y with h|h
  · rw [abs_sub_comm x]
    exact he _ _ hx h
  · rw [abs_sub_comm (exp _)]
    exact he _ _ hy h

theorem exp_diff_small {u v B : ℕ → ℝ} (hB : ∀ i, 0 < B i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : Tendsto (fun i => (u i-v i)/B i) atTop (𝓝 0)) (ht : 0 < t) :
    Tendsto (fun i => (exp (-t*u i) - exp (-t*v i))/B i) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun i => abs_nonneg _) (fun i => ?_)
    (show Tendsto (fun i => t * |(u i-v i)/B i|) atTop (𝓝 0) from
      by simpa using (h.abs.const_mul t))
  simp only [Function.comp_apply]
  rw [abs_div,abs_div,abs_of_pos (hB i),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (abs_exp_diff_le (hu i) (hv i) ht.le) (hB i).le

end Polygon.Clusters
