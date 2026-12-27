import Mathlib

/-! Interpolation on five angles for the mirror-pair covectors in §6. -/
noncomputable section
namespace Polygon.Mirror

open Polynomial Real
open Complex (I)

/-- Record an angle modulo a full turn. -/
def phase (τ : ℝ) : ℂ := Complex.exp (τ * I)

private lemma phase_neg (τ : ℝ) : phase τ * phase (-τ) = 1 := by
  simp [phase, ← Complex.exp_add]

private lemma phase_cos (τ : ℝ) :
    2 * phase τ * (cos τ : ℂ) = phase τ ^ 2 + 1 := by
  have h : 2 * (cos τ : ℂ) = phase τ + phase (-τ) := by
    simp only [phase, Complex.ofReal_neg, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  linear_combination phase τ * h + phase_neg τ

private lemma phase_sin (τ : ℝ) :
    2 * phase τ * (sin τ : ℂ) = I * (1 - phase τ ^ 2) := by
  have h : 2 * (sin τ : ℂ) = I * (phase (-τ) - phase τ) := by
    simp only [phase, Complex.ofReal_neg, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    linear_combination 2 * Complex.sin τ * Complex.I_mul_I
  linear_combination phase τ * h + I * phase_neg τ

private lemma phase_double (τ : ℝ) : phase (2 * τ) = phase τ ^ 2 := by
  rw [phase, phase, sq, ← Complex.exp_add]
  push_cast
  ring_nf

/-- A real trigonometric polynomial with harmonics up to order two. -/
def trig (a b c d e τ : ℝ) : ℝ :=
  a * cos τ + b * sin τ + c * cos (2*τ) + d * sin (2*τ) + e

/-- The Laurent polynomial multiplied by twice the square of its argument. -/
private def quartic (a b c d e : ℝ) : ℂ[X] :=
  C ((c:ℂ) - I*d) * X^4 + C ((a:ℂ) - I*b) * X^3 +
    C (2 * (e:ℂ)) * X^2 + C ((a:ℂ) + I*b) * X + C ((c:ℂ) + I*d)

private lemma quartic_eval (a b c d e τ : ℝ) :
    (quartic a b c d e).eval (phase τ) = 2 * phase τ ^ 2 * (trig a b c d e τ : ℂ) := by
  have hc := phase_cos (2*τ)
  have hs := phase_sin (2*τ)
  rw [phase_double] at hc hs
  simp only [quartic, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    trig, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination - (a:ℂ) * phase τ * phase_cos τ - (b:ℂ) * phase τ * phase_sin τ -
    (c:ℂ) * hc - (d:ℂ) * hs

private lemma parts {a b : ℝ} (h : (a:ℂ) - I*b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

/-- Five different angles modulo `2π` determine every coefficient. -/
theorem five_angles {τ : Fin 5 → ℝ} (hinj : Function.Injective fun i => phase (τ i))
    {a b c d e : ℝ} (h : ∀ i, trig a b c d e (τ i) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have hz : quartic a b c d e = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj ?_ ?_
    · intro i
      simp [quartic_eval, h]
    · rw [Fintype.card_fin]
      apply Nat.lt_succ_of_le
      unfold quartic
      compute_degree
  have h₄ := congrArg (fun p : ℂ[X] => p.coeff 4) hz
  have h₃ := congrArg (fun p : ℂ[X] => p.coeff 3) hz
  have h₂ := congrArg (fun p : ℂ[X] => p.coeff 2) hz
  simp only [quartic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h₄ h₃ h₂
  norm_num at h₄ h₃ h₂
  exact ⟨(parts h₃).1, (parts h₃).2, (parts h₄).1, (parts h₄).2, h₂⟩

end Polygon.Mirror

