import Polygon.OrbitArmInterceptParameters
import Polygon.OrbitArmMargin
import Polygon.OrbitShearCoreWidths

/-! # Exact increments and endpoint margins of the two chord blocks -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real
variable {n : ℕ}

def thetaG (n : ℕ) := w n 3 / w n 2
def cap (n : ℕ) := w n 4 / (2*w n 1)
def cot2 (n : ℕ) := cot (2*Twist.angle n)

lemma w_one (n : ℕ) : w n 1 = sin (Twist.angle n) := by simp [w]
lemma w_two (n : ℕ) : w n 2 = sin (2*Twist.angle n) := by norm_num [w]
lemma co_one (n : ℕ) : co n 1 = cos (Twist.angle n) := by simp [co]

lemma sine_step (n k : ℕ) :
    w n (k+1) = w n k * co n 1 + co n k * w n 1 := by
  simp only [w,co,Nat.cast_add,Nat.cast_one,one_mul,add_mul,sin_add]

lemma sine_back (n k : ℕ) :
    w n k = w n (k+1) * co n 1 - co n (k+1) * w n 1 := by
  simp only [w,co,Nat.cast_add,Nat.cast_one,one_mul,add_mul,← sin_sub,add_sub_cancel_right]

lemma w_shift (n k : ℕ) : w n (k+2) + w n k = 2*co n 1*w n (k+1) := by
  have h := sine_step n (k+1)
  have g := sine_back n k
  linarith only [h,g]

lemma base (hn : 5 ≤ n) : 0 < w n 1 ∧ 0 < w n 2 ∧ 0 < co n 1 := by
  rw [w_one,w_two,co_one]
  obtain ⟨hs,hc,hu,_⟩ := Twist.trig_pos hn
  exact ⟨hs,hu,hc⟩

lemma w_double (n : ℕ) : w n 2 = 2 * co n 1 * w n 1 := by
  rw [w_one,w_two,co_one,sin_two_mul]
  ring

lemma cot_first (hn : 5 ≤ n) : C n * w n 1 = co n 1 := by
  rw [C,co_one,w_one,cot_eq_cos_div_sin,div_mul_cancel₀ _ (Twist.trig_pos hn).1.ne']

lemma cot_diff (hn : 5 ≤ n) : (C n - cot2 n) * w n 2 = 1 := by
  rw [sub_mul,cot2,w_two,cot_eq_cos_div_sin,div_mul_cancel₀ _ (Twist.trig_pos hn).2.2.1.ne',
    sin_two_mul,cos_two_mul,C,cot_eq_cos_div_sin]
  have hs := (Twist.trig_pos hn).1.ne'
  field_simp
  ring

lemma pair_sum (hn : 5 ≤ n) (h : ℕ) :
    C n * w n (h+1) = (w n (h+2) + w n h)/(2*w n 1) := by
  rw [w_shift,eq_div_iff (by have := (base hn).1; positivity)]
  linear_combination 2*w n (h+1) * cot_first hn

lemma cot_width_three (hn : 5 ≤ n) : C n*w n 3 = cap n + co n 1 := by
  rw [show C n*w n 3 = _ from pair_sum hn 2,cap,add_div,w_double]
  have := (base hn).1
  congr 1
  field_simp

lemma span_relations (hn : 5 ≤ n) :
    w n 1 / w n 2 = 2 * co n 1 - thetaG n ∧
    w n 5 / w n 2 = 2 * cap n - thetaG n := by
  obtain ⟨ha,hb,_⟩ := base hn
  unfold thetaG cap
  constructor
  · rw [eq_sub_iff_add_eq,← add_div,div_eq_iff hb.ne',add_comm]
    exact w_shift n 1
  · rw [eq_sub_iff_add_eq,← add_div,div_eq_iff hb.ne']
    have hh : w n 5 + w n 3 = 2 * co n 1 * w n 4 := w_shift n 3
    rw [hh,w_double]
    field_simp

end Polygon.Transfer.Shear.Core.Arms
