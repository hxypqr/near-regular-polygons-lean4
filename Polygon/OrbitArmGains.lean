import Polygon.OrbitArmAngles

/-! # Accumulated offsets of the developed ray at changes of row -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real
variable {n m : ℕ}

def gain (n m h r : ℕ) := (((r:ℝ)-m)*C n + cot2 n) * w n h

lemma gain_short (hn : 5 ≤ n) (hm : 0 < m) (h : ℕ) :
    gain n m h (m-1) = -(w n h / w n 2) := by
  rw [gain,Nat.cast_sub hm,Nat.cast_one,← neg_div,eq_div_iff (base hn).2.1.ne']
  linear_combination -w n h * cot_diff hn

lemma gain_one (hn : 5 ≤ n) (hm : 0 < m) :
    gain n m 1 (m-1) = thetaG n - 2*co n 1 := by
  rw [gain_short hn hm,(span_relations hn).1,neg_sub]

lemma gain_three (hn : 5 ≤ n) (m : ℕ) :
    gain n m 3 m = cap n + co n 1 - thetaG n := by
  rw [gain,sub_self,zero_mul,zero_add,← cot_width_three hn,thetaG,
    eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,div_eq_iff (base hn).2.1.ne']
  linear_combination -w n 3 * cot_diff hn

lemma gain_five (hn : 5 ≤ n) (hm : 0 < m) :
    gain n m 5 (if n = 5 then 1 else m-1) = thetaG n - 2*cap n := by
  have hh : gain n m 5 (m-1) = thetaG n - 2*cap n := by
    rw [gain_short hn hm,(span_relations hn).2,neg_sub]
  split
  next h =>
    have hz : w n 5 = 0 := by
      have hx : (↑(5:ℕ):ℝ)*Twist.angle n = π := by rw [h,Twist.angle];norm_num;ring
      rw [w,hx,sin_pi]
    rw [← hh,gain,gain,hz,mul_zero,mul_zero]
  next => exact hh

lemma gain_long (hn : 5 ≤ n) (m : ℕ) :
    gain n m 1 (m+1) = thetaG n := by
  have hg := gain_one hn (show 0 < 1 by decide)
  rw [gain] at hg
  norm_num at hg
  rw [gain,Nat.cast_succ]
  linear_combination hg + 2 * cot_first hn

lemma gain_two (hn : 5 ≤ n) (hm : 0 < m) :
    gain n m 3 (m-1) = -thetaG n := gain_short hn hm 3

end Polygon.Transfer.Shear.Core.Arms
