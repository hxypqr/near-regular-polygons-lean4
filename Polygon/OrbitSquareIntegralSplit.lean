import Polygon.OrbitSquareSineMode
import Polygon.OrbitSquareDomainGradient
import Polygon.OrbitSquareIntegralMoments

/-! Separation of products on the actual rotated square. -/
noncomputable section
namespace Polygon.Square.Domain
open Tail.Physical MeasureTheory Set Filter Real
open Sine hiding wave
open scoped RealInnerProductSpace
attribute [local fun_prop] Sine.wave_cont
variable {R : Body} {m n i j : ℕ}

lemma split_sum (hR : Regular 4 R) {f : Plane → ℝ} (A B C D : ℝ → ℝ)
    (he : ∀ᵐ p ∂volume.restrict R.pts,
      f p = A (X p) * B (Y p) + C (X p) * D (Y p))
    (hA : Continuous A := by fun_prop) (hB : Continuous B := by fun_prop)
    (hC : Continuous C := by fun_prop) (hD : Continuous D := by fun_prop) :
    (∫ p in R.pts, f p) =
      (∫ x in Icc (0:ℝ) 1, A x) * (∫ y in Icc (0:ℝ) 1, B y) +
      (∫ x in Icc (0:ℝ) 1, C x) * (∫ y in Icc (0:ℝ) 1, D y) := by
  have h₁ : IntegrableOn (fun z : ℝ × ℝ => A z.1 * B z.2) box :=
    ((hA.comp continuous_fst).mul (hB.comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have h₂ : IntegrableOn (fun z : ℝ × ℝ => C z.1 * D z.2) box :=
    ((hC.comp continuous_fst).mul (hD.comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  refine (integral_congr_ae he).trans ?_
  refine ((coords_restricted hR).integral_comp'
    (fun z => A z.1 * B z.2 + C z.1 * D z.2)).trans ?_
  rw [integral_add h₁ h₂]
  exact congrArg₂ (· + ·) (setIntegral_prod_mul A B _ _) (setIntegral_prod_mul C D _ _)

end Polygon.Square.Domain
