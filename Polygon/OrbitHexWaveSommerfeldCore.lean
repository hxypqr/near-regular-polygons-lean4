import Polygon.OrbitAngleLaplace

/-! Analytic cancellation of the pole on the imaginary axis in the
Laplace transform of the Sommerfeld formula for real Bessel orders. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory
open Complex (I)

def phase (ν : ℝ) (z : ℂ) := Complex.exp (ν * z * I)

def quotient (ν r : ℝ) (z : ℂ) :=
  dslope (phase ν) (r*I) z / -dslope Complex.cos (r*I) z

lemma phase_axis (ν r : ℝ) : phase ν (r*I) = (exp (-(ν*r)):ℂ) := by
  rw [phase,← mul_assoc,mul_assoc _ I I,Complex.I_mul_I,mul_neg_one,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_mul]

lemma quotient_eq (ν r : ℝ) {z : ℂ} (hz : z ≠ r*I) :
    quotient ν r z = (phase ν z - (exp (-(ν*r)):ℂ)) / ((cosh r:ℂ) - Complex.cos z) := by
  rw [quotient,dslope_of_ne _ hz,dslope_of_ne _ hz,slope_def_field,slope_def_field,
    phase_axis,Complex.cos_mul_I,← Complex.ofReal_cosh,← neg_div,neg_sub,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hz)]

lemma pole_unique {r : ℝ} (hr : 0 < r) {z : ℂ} (hx : z.re ∈ Icc (0:ℝ) π)
    (hy : 0 ≤ z.im) (h : Complex.cos ((r:ℂ)*I) = Complex.cos z) : z = r*I := by
  obtain ⟨k,hk|hk⟩ := Complex.cos_eq_cos_iff.mp h
  · have hz : z.re = 2*(k:ℝ)*π := by rw [hk];simp
    have h₁ : 0 ≤ (k:ℝ) := by nlinarith [hx.1,pi_pos]
    have h₂ : (k:ℝ) < 1 := by nlinarith [hx.2,pi_pos]
    have h₀ : k = 0 := by
      have ht : 0 ≤ k := by exact_mod_cast h₁
      have hs : k < 1 := by exact_mod_cast h₂
      omega
    simp [hk,h₀]
  rw [hk] at hy
  simp at hy
  linarith

lemma regular {r : ℝ} (hr : 0 < r) (ν : ℝ) {z : ℂ}
    (hx : z.re ∈ Icc (0:ℝ) π) (hy : 0 ≤ z.im) : DifferentiableAt ℂ (quotient ν r) z := by
  have hc : Differentiable ℂ (dslope Complex.cos (r*I)) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
      Complex.differentiable_cos.differentiableOn)
  have hn : Differentiable ℂ (dslope (phase ν) (r*I)) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
      (by unfold phase;fun_prop))
  refine (hn z).div (hc z).neg (neg_ne_zero.mpr ?_)
  by_cases hz : z = r*I
  · rw [hz,dslope_same,Complex.deriv_cos,Complex.sin_mul_I,← Complex.ofReal_sinh]
    exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (sinh_pos_iff.mpr hr).ne') Complex.I_ne_zero)
  rw [dslope_of_ne _ hz,slope_def_field]
  exact div_ne_zero (sub_ne_zero.mpr (fun h => hz (pole_unique hr hx hy h.symm)))
    (sub_ne_zero.mpr hz)

end Polygon.CornerRate.Angle.Sommerfeld
