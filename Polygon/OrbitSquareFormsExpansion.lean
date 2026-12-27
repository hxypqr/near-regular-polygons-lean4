import Polygon.OrbitSquareFormsLinear

/-! Coefficient-level formulas for the perturbed energy-minus-mass pencil. -/
noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Tail.Physical
open scoped RealInnerProductSpace

variable {R : Body}
set_option maxHeartbeats 1100000

theorem firstForm_eq_integral (u v Λ : ℝ) (F G : H R) :
    firstForm u v Λ F G = ∫ p in R.pts,
      2 * (v * Sine.center (X p) - u * Sine.center (Y p)) * dx F p * dx G p +
      -2 * (u * Sine.center (X p) + v * Sine.center (Y p)) *
        (dx F p * dy G p + dy F p * dx G p) +
      2 * (u * Sine.center (Y p) - v * Sine.center (X p)) * dy F p * dy G p +
      -Λ * density u v p * embed R F p * embed R G p := by
  rw [← firstOperator_apply,firstOperator,squareForm_apply]

lemma affineForm_eq_squareForm (a b z Λ : ℝ) (F G : H R) :
    affineForm a b z Λ F G =
      squareForm R (w₁ := fun _ => -2*b) (w₂ := fun _ => -z)
        (w₃ := fun _ => 2*b) (w₄ := fun _ => -2*a*Λ)
        continuousOn_const continuousOn_const continuousOn_const continuousOn_const F G := by
  have h₁ : Integrable (fun p => 2*b * (dy F p * dy G p - dx F p * dx G p))
      (volume.restrict R.pts) := by
    apply Integrable.const_mul
    exact (((dy_L2 F).integrable_mul (dy_L2 G)).sub
      ((dx_L2 F).integrable_mul (dx_L2 G))).integrableOn
  have h₂ : Integrable (fun p => -z * (dx F p * dy G p + dy F p * dx G p))
      (volume.restrict R.pts) := Integrable.const_mul (integrable_cross F G) _
  have h₃ : Integrable (fun p => 2*a*Λ * (embed R F p * embed R G p))
      (volume.restrict R.pts) :=
    Integrable.const_mul (((Lp.memLp (embed R F)).integrable_mul
      (Lp.memLp (embed R G))).integrableOn) _
  rw [affineForm,shearTerm,square_mass,squareForm_apply,mul_neg,← neg_mul,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add h₁ h₂,← integral_sub (h₁.fun_add h₂) h₃]
  apply integral_congr_ae
  filter_upwards with p
  ring

attribute [local fun_prop] weight_continuous

def secondCoefficients (R : Body) (a b z u v Λ : ℝ) : H R →L[ℝ] H R →L[ℝ] ℝ :=
  squareForm R
    (w₁ := fun p => -2*b + u^2 * weight p)
    (w₂ := fun p => -z + u*v * weight p)
    (w₃ := fun p => 2*b + v^2 * weight p)
    (w₄ := fun _ => -2*a*Λ)
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
    continuousOn_const

theorem secondForm_eq_squareForm (a b z u v Λ : ℝ) (F G : H R) :
    affineForm a b z Λ F G + direct u v F G = secondCoefficients R a b z u v Λ F G := by
  rw [affineForm_eq_squareForm,← directOperator_apply,directOperator,← squareForm_add,
    secondCoefficients,squareForm_apply,squareForm_apply]
  apply integral_congr_ae
  filter_upwards with p
  simp

theorem secondForm_eq_integral (a b z u v Λ : ℝ) (F G : H R) :
    affineForm a b z Λ F G + direct u v F G =
      ∫ p in R.pts, (-2*b + u^2 * weight p) * dx F p * dx G p +
        (-z + u*v * weight p) * (dx F p * dy G p + dy F p * dx G p) +
        (2*b + v^2 * weight p) * dy F p * dy G p +
        -2*a*Λ * embed R F p * embed R G p := by
  rw [secondForm_eq_squareForm,secondCoefficients,squareForm_apply]

end Polygon.Square.Domain
