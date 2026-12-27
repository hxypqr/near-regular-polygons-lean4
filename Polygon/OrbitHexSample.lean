import Mathlib

/-! # The angular parameters of the fourteen Eisenstein lengths -/
noncomputable section
namespace Polygon
namespace Hexagon
open Real

def radicand (b : ℕ) := 1296*b^2 + 36*b + 1
def C (b : ℕ) := (1+18*(b:ℝ))/√(radicand b)
def S (b : ℕ) := -18 * √3 * (b:ℝ)/√(radicand b)
def X (b : ℕ) := (1-4*C b^3+3*C b)/2
def Y (b : ℕ) := (1+3*S b-4*S b^3)/2

theorem radicand_pos (b : ℕ) : 0 < radicand b := by unfold radicand; omega

theorem normalized (b : ℕ) : C b ^ 2 + S b ^ 2 = 1 := by
  have hp : 0 < (radicand b:ℝ) := by exact_mod_cast radicand_pos b
  rw [C,S,div_pow,div_pow,Real.sq_sqrt hp.le,← add_div,div_eq_iff hp.ne',one_mul]
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold radicand
  push_cast
  ring

lemma C_bounds {b : ℕ} (hb : 0 < b) : 1/2 < C b ∧ C b < 3/5 := by
  have hp : 0 < (radicand b:ℝ) := by exact_mod_cast radicand_pos b
  have hc : 0 < C b := by unfold C; positivity
  have h₀ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have h₁ : (1/2:ℝ)^2 < C b ^ 2 := by
    rw [C,div_pow _ (√(radicand b)) 2,Real.sq_sqrt hp.le,lt_div_iff₀ hp]
    unfold radicand
    push_cast
    nlinarith
  have h₂ : C b ^ 2 < (3/5:ℝ)^2 := by
    rw [C,div_pow,Real.sq_sqrt hp.le,div_lt_iff₀ hp]
    unfold radicand
    push_cast
    nlinarith [sq_nonneg ((b:ℝ)-1)]
  constructor <;> nlinarith

lemma X_lower {b : ℕ} (hb : 0 < b) : 3/4 < X b := by
  obtain ⟨hl,hu⟩ := C_bounds hb
  have hc := pow_lt_pow_left₀ hu (show 0 ≤ C b by linarith) (by norm_num : (3:ℕ) ≠ 0)
  rw [X]
  linarith

lemma two_large : 1 < X 17 + X 24 := by
  linarith [X_lower (by decide : 0 < 17), X_lower (by decide : 0 < 24)]

lemma X_angle {b : ℕ} {t : ℝ} (h : cos t = C b) : X b = sin (3*t/2)^2 := by
  rw [X,← h]
  have he := Real.cos_two_mul' (3*t/2)
  rw [show 2*(3*t/2) = 3*t by ring] at he
  linarith [sin_sq_add_cos_sq (3*t/2),cos_three_mul t]

lemma Y_angle {b : ℕ} {t : ℝ} (h : sin t = S b) :
    Y b = (1+sin (3*t))/2 := by
  rw [Y,← h,sin_three_mul]
  ring

end Hexagon
end Polygon
