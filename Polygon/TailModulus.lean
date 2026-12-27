import Polygon.TailMultiplier

/-! Uniform modulus for reference multipliers. -/
noncomputable section
namespace Polygon.Tail

lemma root_lipschitz {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ |x-y| := by
  have ax : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have ay : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have px : 0 < Real.sqrt x := zero_lt_one.trans_le ax
  have py : 0 < Real.sqrt y := zero_lt_one.trans_le ay
  have ha : |Real.sqrt y - Real.sqrt x| ≤ |x-y| := by
    calc
      _ ≤ |Real.sqrt y - Real.sqrt x| * (Real.sqrt y + Real.sqrt x) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = _ := by
        rw [← abs_of_pos (add_pos py px),← abs_mul,mul_comm,← sq_sub_sq,
          Real.sq_sqrt (by linarith : 0 ≤ y),Real.sq_sqrt (by linarith : 0 ≤ x),abs_sub_comm]
  rw [inv_sub_inv px.ne' py.ne',abs_div,abs_of_pos (mul_pos px py)]
  exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ax ay)).trans ha

lemma multiplier_eq (R : Body) (z : ℂ) (i : ℕ) :
    multiplier R z i = (Real.sqrt (1 + ‖z‖/eigen R i))⁻¹ := by
  have hp := eigen_gt R i
  rw [multiplier,← Real.sqrt_inv]
  congr 1
  field_simp

lemma multiplier_lip (R : Body) (z w : ℂ) (i : ℕ) :
    |multiplier R z i - multiplier R w i| ≤ ‖z-w‖ / eigen R 0 := by
  have hp := eigen_gt R i
  rw [multiplier_eq,multiplier_eq]
  refine (root_lipschitz (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))).trans ?_
  rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le z w) hp.le).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (eigen_gt R 0) (eigen_ordered R (Nat.zero_le i)))

end Polygon.Tail
