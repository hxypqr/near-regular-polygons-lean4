import Polygon.GapCut

/-! Uniform bound for the normalized diagonal pencil on both lines.
The imaginary part controls the ray parameter. -/
noncomputable section
namespace Polygon.Tail
open Real

def factor (R : Body) := 5 + 4 / gapRadius R

lemma factor_pos (R : Body) : 0 < factor R := by
  have hp := gapRadius_pos R
  unfold factor
  positivity

def diagonal (R : Body) (j : ℕ) (z : ℂ) :=
  (eigen R j + ‖z‖) / ‖(eigen R j:ℂ)-z‖

theorem diagonal_bound {R : Body} {H : ℝ} (hH : 0 ≤ H) (j : ℕ)
    (hg : gapRadius R ≤ |H - eigen R j|) {z : ℂ}
    (hz : |z.re-H| = |z.im|) : diagonal R j z ≤ factor R * (1+H) := by
  let w := (eigen R j:ℂ)-z
  have hv : |z.re-H| ≤ ‖w‖ := by
    have h := Complex.abs_im_le_norm w
    rw [hz,← abs_neg]
    simpa only [w,Complex.sub_im,Complex.ofReal_im,zero_sub] using h
  have hs : |eigen R j-z.re| ≤ ‖w‖ := by
    simpa only [w,Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm w
  have hsum : |eigen R j-H| ≤ 2*‖w‖ := by
    have h := abs_add_le (eigen R j-z.re) (z.re-H)
    rw [sub_add_sub_cancel] at h
    linarith
  rw [abs_sub_comm] at hg
  have hrad := hg.trans hsum
  have hp := gapRadius_pos R
  have hw : 0 < ‖w‖ := by linarith
  have hl : eigen R j ≤ H+2*‖w‖ := by linarith [le_abs_self (eigen R j-H)]
  have hn : ‖z‖ ≤ ‖w‖ + eigen R j := by
    have h := norm_sub_le (eigen R j:ℂ) w
    rw [show (eigen R j:ℂ)-w = z from sub_sub_cancel _ _,Complex.norm_real,
      norm_of_nonneg (eigen_nonneg _ _)] at h
    linarith
  unfold diagonal factor
  rw [div_le_iff₀ hw]
  have hk : 2*H ≤ 4 / gapRadius R * H * ‖w‖ := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hrad hH]
  have hu : 0 ≤ 4 / gapRadius R * ‖w‖ := by positivity
  change _ ≤ _ * ‖w‖
  nlinarith [mul_nonneg hH hw.le]

end Polygon.Tail
