import Mathlib

/-! Uniform geometric majorants for the higher angular modes. -/
noncomputable section
namespace Polygon.Capacity
open Real

def envelope (n : ℕ) := ((n:ℝ)+2)^2 * (1/2:ℝ)^n

lemma envelope_nonneg (n : ℕ) : 0 ≤ envelope n := by unfold envelope; positivity

lemma envelope_summable : Summable envelope := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have ht := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine Summable.of_nonneg_of_le envelope_nonneg ?_ ((hs.add ht).mul_left 8)
  intro n
  change ((n:ℝ)+2)^2 * (1/2:ℝ)^n ≤ 8 * ((n:ℝ)^2*(1/2:ℝ)^n + (1/2:ℝ)^n)
  rw [← add_one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ)-1)]) (by positivity)

lemma radial_power {x ν : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2)
    (hν : 1 ≤ ν) (n : ℕ) :
    x^(((n:ℝ)+1)*ν-1) ≤ (1/2:ℝ)^n := by
  have h : (n:ℝ) ≤ ((n:ℝ)+1)*ν-1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  refine (rpow_le_rpow_of_exponent_ge hx (by linarith) h).trans ?_
  rw [rpow_natCast]
  exact pow_le_pow_left₀ hx.le hx' n

lemma radial_power' {x ν : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2)
    (hν : 1 ≤ ν) (n : ℕ) :
    x^(((n:ℝ)+1)*ν) ≤ x * (1/2:ℝ)^n := by
  have h := mul_le_mul_of_nonneg_left (radial_power hx hx' hν n) hx.le
  nth_rw 1 [← Real.rpow_one x] at h
  rwa [← Real.rpow_add hx,show 1+(((n:ℝ)+1)*ν-1) = ((n:ℝ)+1)*ν by ring] at h

end Polygon.Capacity
