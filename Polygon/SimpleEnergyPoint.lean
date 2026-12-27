import Polygon.SimpleEnergyTrial

/-! Pointwise mass loss and gain of Dirichlet energy on the cutoff plateau. -/
noncomputable section
namespace Polygon.Strict.SimpleEnergy
open Real

variable {u η : Plane → ℝ} {a : ℝ}

lemma mass_point (u η : Plane → ℝ) (ha : 0 < a) (ha' : a ≤ 1) (x : Plane) :
    (u x)^2 ≤ (trial u η a x)^2 + a^2 * ((u x)^2+1) := by
  let z := (u x)^2 + a^2*(η x)^2 + a^4
  have hz : 0 ≤ z := by unfold z; positivity
  have h : 2*√z ≤ 1+z := by nlinarith [sq_sqrt hz,sq_nonneg (√z-1)]
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  have h₂ := mul_nonneg (show 0 ≤ 1-a^2 by nlinarith) (mul_nonneg (sq_nonneg a) (sq_nonneg (η x)))
  have h₃ := mul_nonneg (show 0 ≤ 2-a^2 by nlinarith) (pow_nonneg ha.le 4)
  have h₄ := sq_sqrt hz
  unfold trial
  unfold z at h₁ h₄
  linarith only [h₁,h₂,h₃,h₄]

private lemma cs (a s t b d : ℝ) :
    (|s| * b + a^2*|t| * d)^2 ≤ (s^2+a^2*t^2+a^4) * (b^2+a^2*d^2) := by
  have h₁ := mul_nonneg (sq_nonneg a) (sq_nonneg (|s| * d - |t| * b))
  have h₂ : 0 ≤ a^4*(b^2+a^2*d^2) := by positivity
  have h₃ := congrArg (fun v : ℝ => v*(b^2+a^2*d^2)) (sq_abs s)
  have h₄ := congrArg (fun v : ℝ => a^2*v*(b^2+a^2*d^2)) (sq_abs t)
  linarith only [h₁,h₂,h₃,h₄]

lemma grad_upper (hu : Trials.Smooth u) (hη : Trials.Smooth η) (ha : 0 < a) (x : Plane) :
    ‖fderiv ℝ (trial u η a) x‖^2 ≤ ‖fderiv ℝ u x‖^2 + a^2*‖fderiv ℝ η x‖^2 := by
  rw [derivative hu hη ha,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    sq_sqrt (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg a)]
  exact cs _ _ _ _ _

lemma grad_plateau (hu : Trials.Smooth u) (hη : Trials.Smooth η) (ha : 0 < a)
    (x : Plane) (h₁ : η x = 1) (h₂ : fderiv ℝ η x = 0) :
    ‖fderiv ℝ (trial u η a) x‖^2 + a^2 * (‖fderiv ℝ u x‖^2 / ((u x)^2 + a^2)) ≤
      ‖fderiv ℝ u x‖^2 + a^2*‖fderiv ℝ η x‖^2 := by
  rw [derivative hu hη ha,h₁,h₂,smul_zero,add_zero,one_pow,mul_one,
    norm_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,sq_sqrt (by positivity),
    mul_pow,Real.norm_eq_abs,sq_abs,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    ← div_eq_inv_mul]
  refine (add_le_add_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_right (show 0 ≤ a^4 by positivity))) _).trans_eq ?_
  field_simp

end Polygon.Strict.SimpleEnergy
