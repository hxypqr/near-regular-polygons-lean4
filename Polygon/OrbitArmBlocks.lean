import Polygon.OrbitArmHeights
import Polygon.OrbitArmGains

/-! # The ray equation and increments along a complete row -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real
variable {n m : ℕ} {T Z l : ℝ}

def steep (n m : ℕ) (l : ℝ) := m*C n - cot2 n + defect n l
def gentle (n m : ℕ) (l : ℝ) := ((m:ℝ)+1)*C n + 1/(l*w n 2)
def offset (n m : ℕ) (T Z : ℝ) := T - (m*C n - cot2 n)*Z

def ClearRow (n : ℕ) (v S : ℝ) (h r : ℕ) (o p T Z : ℝ) :=
  Pass (T-v*Z) (T+r*(C n*w n h)-v*(Z+w n h)) (margin n h S o) (margin n h S p)

lemma increase (n m h r : ℕ) (T Z : ℝ) :
    offset n m (T+r*(C n*w n h)) (Z+w n h) = offset n m T Z + gain n m h r := by
  unfold offset gain
  ring

lemma clear_of_pass {h r : ℕ} {o p : ℝ}
    (H : Pass (offset n m T Z - defect n l*Z)
      (offset n m (T+r*(C n*w n h)) (Z+w n h) - defect n l*(Z+w n h))
      (margin n h (-1) o) (margin n h (-1) p)) :
    ClearRow n (steep n m l) (-1) h r o p T Z := by
  unfold ClearRow steep
  unfold offset at H
  unfold Pass at H ⊢
  constructor <;> linarith only [H.1,H.2]

lemma w_five (hn : 5 ≤ n) : 0 ≤ w n 5 := by
  rcases hn.eq_or_lt with h|h
  · rw [w,Twist.angle,← h,show (↑(5:ℕ):ℝ)*(π/↑(5:ℕ)) = π by norm_num;ring,sin_pi]
  · exact (width_pos (by decide) h).le

end Polygon.Transfer.Shear.Core.Arms
