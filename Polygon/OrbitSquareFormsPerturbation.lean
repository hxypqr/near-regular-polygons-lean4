import Polygon.OrbitSquareForms
import Polygon.OrbitSquareDomainFirst

/-! Continuous linear operators for the first and second variations of
the square energy pencil, in the two physical side coordinates. -/

noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Tail.Physical
variable {R : Body}

private lemma centered_X : Continuous (fun p => Sine.center (X p)) :=
  Sine.center_cont.comp X_smooth.continuous

private lemma centered_Y : Continuous (fun p => Sine.center (Y p)) :=
  Sine.center_cont.comp Y_smooth.continuous

attribute [local fun_prop] centered_X centered_Y weight_continuous

def firstOperator (R : Body) (u v Λ : ℝ) : H R →L[ℝ] H R →L[ℝ] ℝ :=
  squareForm R
    (w₁ := fun p => 2 * (v * Sine.center (X p) - u * Sine.center (Y p)))
    (w₂ := fun p => -2 * (u * Sine.center (X p) + v * Sine.center (Y p)))
    (w₃ := fun p => 2 * (u * Sine.center (Y p) - v * Sine.center (X p)))
    (w₄ := fun p => -Λ * density u v p)
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by unfold density; fun_prop))

def directOperator (R : Body) (u v : ℝ) : H R →L[ℝ] H R →L[ℝ] ℝ :=
  squareForm R
    (w₁ := fun p => u^2 * weight p)
    (w₂ := fun p => u*v * weight p)
    (w₃ := fun p => v^2 * weight p)
    (w₄ := fun _ => 0)
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
    continuousOn_const

theorem firstOperator_apply (u v Λ : ℝ) (F G : H R) :
    firstOperator R u v Λ F G = firstForm u v Λ F G := by
  rw [firstOperator,squareForm_apply,firstForm]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only
  ring

theorem directOperator_apply (u v : ℝ) (F G : H R) :
    directOperator R u v F G = direct u v F G := by
  rw [directOperator,squareForm_apply,direct]
  apply integral_congr_ae
  filter_upwards with p
  ring

private def plus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L Q : E →L[ℝ] E →L[ℝ] ℝ) := L + Q

def secondOperator (R : Body) (a b z u v Λ : ℝ) : H R →L[ℝ] H R →L[ℝ] ℝ :=
  @plus (H R) _ (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R)).toNormedSpace
    (affineFormL R a b z Λ) (directOperator R u v)

theorem secondOperator_apply (a b z u v Λ : ℝ) (F G : H R) :
    secondOperator R a b z u v Λ F G = affineForm a b z Λ F G + direct u v F G := by
  change affineFormL R a b z Λ F G + directOperator R u v F G = _
  rw [affineFormL_apply,directOperator_apply]

theorem perturbation_forms (R : Body) (a b z u v Λ : ℝ) :
    ∃ L Q : H R →L[ℝ] H R →L[ℝ] ℝ,
      (∀ F G, L F G = firstForm u v Λ F G) ∧
      (∀ F G, Q F G = affineForm a b z Λ F G + direct u v F G) :=
  ⟨firstOperator R u v Λ,secondOperator R a b z u v Λ,
    firstOperator_apply u v Λ,secondOperator_apply a b z u v Λ⟩

end Polygon.Square.Domain
