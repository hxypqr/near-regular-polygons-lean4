import Polygon.OrbitSquareCoeffPoint

/-! # The cubic remainder in the weak eigenvalue equation -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open MeasureTheory Filter Topology Square Square.Domain Tail.Physical
open scoped RealInnerProductSpace
variable {R : Body}

def pencil (x : Params) (Λ t : ℝ) (F G : H R) :=
  Physical.pulledEnergy (curve x t) F G - Λ * Physical.pulledMass (curve x t) F G

def oneForm (R : Body) (x : Params) (Λ : ℝ) :=
  firstOperator R (bendX x) (bendY x) Λ
def twoForm (R : Body) (x : Params) (Λ : ℝ) :=
  secondOperator R (dilation x) (stretchAxis x) (shearAxis x) (bendX x) (bendY x) Λ

set_option maxHeartbeats 1200000 in
theorem expansion_pencil (R : Body) (x : Params) (Λ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ F G : H R,
      pencil x Λ t F G -
        (⟪F,G⟫ - Λ * ⟪embed R F,embed R G⟫ + t * oneForm R x Λ F G + t^2 * twoForm R x Λ F G) =
        t^3 * ∫ p in R.pts, rest x Λ t F G p := by
  filter_upwards [pointwise R x Λ,mass_int (R:=R) x] with t h hm F G
  have h₀ := base_int Λ F G
  have h₁ := (lin_int x Λ F G).const_mul t
  have h₂ := (quad_int x Λ F G).const_mul (t^2)
  have h₃ := (rest_int x Λ t F G).const_mul (t^3)
  have h₄ := (hm F G).const_mul Λ
  have he : (∫ p in R.pts, pulled x t F G p) =
      ∫ p in R.pts, base Λ F G p + t * lin x Λ F G p + t^2 * quad x Λ F G p +
        t^3 * rest x Λ t F G p + Λ * mass x t F G p := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem R.compact.measurableSet] with p hp
    exact h F G p hp
  erw [integral_add (((h₀.add h₁).add h₂).add h₃) h₄, integral_add ((h₀.add h₁).add h₂) h₃,
    integral_add (h₀.add h₁) h₂,integral_add h₀ h₁] at he
  rw [integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    base_val, lin_val,quad_val] at he
  change (∫ p in R.pts, pulled x t F G p) - Λ * (∫ p in R.pts, mass x t F G p) - _ = _
  rw [he,oneForm,twoForm,firstOperator_apply,secondOperator_apply]
  ring

end Polygon.OrbitFactor.Quad.Weighted
