import Polygon.OrbitArmAngles

/-! # The actual margins for both spans, including the pentagon -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real
variable {n k : ℕ}

lemma width_pos (hk : 0 < k) (hkn : k < n) : 0 < w n k := by
  rw [w,Twist.angle,← mul_div_assoc]
  have hn : 0 < n := by omega
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity),mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hkn) pi_pos

lemma g_bounds (hn : 5 ≤ n) :
    0 < thetaG n ∧ thetaG n < 2*co n 1 ∧ thetaG n ≤ 2*cap n := by
  obtain ⟨ha,hb,_⟩ := base hn
  have hw : 0 ≤ w n 5 := by
    rcases hn.eq_or_lt with h|h
    · rw [w,Twist.angle,← h,show (↑(5:ℕ):ℝ)*(π/↑(5:ℕ)) = π by norm_num;ring,sin_pi]
    · exact (width_pos (by decide) h).le
  refine ⟨div_pos (width_pos (by decide) (by omega)) hb,?_,?_⟩
  · rw [← sub_pos,← (span_relations hn).1]
    exact div_pos ha hb
  · rw [← sub_nonneg,← (span_relations hn).2]
    exact div_nonneg hw hb.le

lemma margin_plus (hn : 5 ≤ n) (k : ℕ) :
    margin n k (-1) 1 = w n (k+1)/(2*w n 1) := by
  rw [margin,sine_step]
  have hp := (base hn).1
  rw [eq_div_iff (by positivity)]
  linear_combination w n k * cot_first hn

lemma margin_minus (hn : 5 ≤ n) (k : ℕ) :
    margin n (k+1) (-1) (-1) = w n k/(2*w n 1) := by
  rw [margin]
  have hp := (base hn).1
  rw [eq_div_iff (by positivity),sine_back n k]
  linear_combination w n (k+1) * cot_first hn

theorem margins (hn : 5 ≤ n) :
    margin n 1 (-1) 1 = co n 1 ∧ margin n 3 (-1) (-1) = co n 1 ∧
    margin n 3 (-1) 1 = cap n ∧ margin n 5 (-1) (-1) = cap n ∧
    margin n 2 1 1 = 1/2 ∧ margin n 0 1 (-1) = 1/2 := by
  have hp := (base hn).1
  have he : w n 2 / (2*w n 1) = co n 1 := by rw [w_double];field_simp
  refine ⟨(margin_plus hn 1).trans he,(margin_minus hn 2).trans he,
    margin_plus hn 3,margin_minus hn 4,?_,?_⟩
  · have h := margin_minus hn 1
    rw [show margin n 2 1 1 = margin n 2 (-1) (-1) by simp [margin],h]
    field_simp
  · simp [margin,w,co]

end Polygon.Transfer.Shear.Core.Arms
