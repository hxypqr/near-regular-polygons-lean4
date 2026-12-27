import Polygon.Basic

/-! # The common chord coordinate for direct and diffracted propagation -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real

def chord (r s q : ℝ) := √(r^2+s^2+2*r*s*q)

lemma chord_nonneg (r s q : ℝ) : 0 ≤ chord r s q := sqrt_nonneg _

lemma chord_sq {r s q : ℝ} (hr : 0 < r) (hs : 0 < s) (hq : -1 ≤ q) :
    chord r s q ^ 2 = r^2+s^2+2*r*s*q := by
  apply sq_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*r*s),sq_nonneg (r-s)]

lemma chord_one {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : chord r s 1 = r+s := by
  rw [chord,show r^2+s^2+2*r*s*1=(r+s)^2 by ring,sqrt_sq (add_pos hr hs).le]

lemma chord_flip (r s q : ℝ) : chord s r q = chord r s q := by
  unfold chord
  congr 1
  ring

end Polygon.CornerRate.Sector.Radial
