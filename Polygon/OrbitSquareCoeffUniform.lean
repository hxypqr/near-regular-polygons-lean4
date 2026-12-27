import Polygon.OrbitSquareCoeffPencil
import Polygon.OrbitSquareCoeffControl

/-! # Uniform form bounds for the spectral limit -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open MeasureTheory Filter Topology Square Square.Domain Tail.Physical
open scoped RealInnerProductSpace

set_option maxHeartbeats 1200000 in
theorem uniform_forms (R : Body) (x : Params) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    (∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ F G : H R,
      |pencil x Λ t F G -
        (⟪F,G⟫ - Λ * ⟪embed R F,embed R G⟫ + t * oneForm R x Λ F G + t^2 * twoForm R x Λ F G)| ≤
      C * |t|^3 * ‖F‖ * ‖G‖) ∧
    (∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ F G : H R,
      |Physical.pulledMass (curve x t) F G - ⟪embed R F,embed R G⟫| ≤ C * |t| * ‖F‖ * ‖G‖) := by
  obtain ⟨C,hC,h⟩ := form_control (uniform_x R x) (uniform_z R x) (uniform_y R x) (uniform_m R x Λ)
  obtain ⟨D,_,h'⟩ := mass_control R x
  refine ⟨max C D,hC.trans (le_max_left ..),?_,?_⟩
  · apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [h,expansion_pencil R x Λ] with t ht he F G
    rw [he F G,abs_mul,abs_pow]
    have hh : |∫ p in R.pts, rest x Λ t F G p| ≤ C * ‖F‖ * ‖G‖ := ht F G
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ |t|^3)).trans
      (calc
        _ = C * |t|^3 * ‖F‖ * ‖G‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C D) (by positivity)) (norm_nonneg F)) (norm_nonneg G))
  · apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [h'] with t ht F G
    exact (ht F G).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C D) (abs_nonneg t)) (norm_nonneg F)) (norm_nonneg G))

end Polygon.OrbitFactor.Quad.Weighted
