import Mathlib

/-! The angular factor in the normalized Fourier–Bessel expansion. Its
recursion also defines both endpoint values without division by sine. -/
noncomputable section
namespace Polygon.Capacity
open Real

def angularRatio : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun t => cos (n*t) + cos t * angularRatio n t

theorem angular_sine (n : ℕ) (t : ℝ) : sin (n*t) = sin t * angularRatio n t := by
  induction n with
  | zero => simp [angularRatio]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,ih,angularRatio]
    ring

theorem angular_quotient (n : ℕ) {t : ℝ} (ht : 0 < t) (hp : t < π) :
    sin (n*t)/sin t = angularRatio n t := by
  rw [angular_sine]
  exact mul_div_cancel_left₀ _ (sin_pos_of_pos_of_lt_pi ht hp).ne'

theorem angular_bound (n : ℕ) (t : ℝ) : |angularRatio n t| ≤ n := by
  induction n with
  | zero => simp [angularRatio]
  | succ n ih =>
    rw [angularRatio,Nat.cast_succ,add_comm (n:ℝ)]
    refine (abs_add_le _ _).trans (add_le_add (abs_cos_le_one _) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one t)).trans ih

theorem angular_derivative (n : ℕ) (t : ℝ) :
    ∃ d, HasDerivAt (angularRatio n) d t ∧ |d| ≤ (n:ℝ)^2 := by
  induction n with
  | zero => exact ⟨0,hasDerivAt_const _ _,by simp⟩
  | succ n ih =>
    obtain ⟨d,hd,hb⟩ := ih
    have hc := (((hasDerivAt_id' t).const_mul (n:ℝ)).cos).add
      ((hasDerivAt_cos t).mul hd)
    refine ⟨_,hc,?_⟩
    rw [Nat.cast_succ,mul_one]
    have h₁ : |-sin (n*t) * (n:ℝ)| ≤ n := by
      rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_sin_le_one _)
    have h₂ : |-sin t * angularRatio n t| ≤ n := by
      rw [abs_mul,abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (angular_bound _ _)
    have h₃ : |cos t*d| ≤ (n:ℝ)^2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hb
    refine (abs_add_le _ _).trans ((add_le_add h₁
      ((abs_add_le _ _).trans (add_le_add h₂ h₃))).trans ?_)
    nlinarith

@[simp] theorem angular_one (t : ℝ) : angularRatio 1 t = 1 := by
  simp [angularRatio]

end Polygon.Capacity
