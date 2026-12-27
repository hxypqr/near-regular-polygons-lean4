import Polygon.TailDiagonalNorm
import Polygon.TailRecover

/-! Uniform estimate from the eigenvalues of the reference pencil. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

lemma point_ray (H s : ℝ) {v : ℂ} (hv : OnRay v) :
    |(point H v s).re-H| = |(point H v s).im| := by
  rw [point,Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,hv.1,mul_one,
    add_sub_cancel_left,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul,
    abs_mul,hv.2,mul_one]

def mode (R : Body) (j : ℕ) (z : ℂ) :=
  ((eigen R j : ℂ)-z) / ((eigen R j + ‖z‖:ℝ):ℂ)

lemma mode_norm (R : Body) (j : ℕ) (z : ℂ) : ‖(mode R j z)⁻¹‖ = diagonal R j z := by
  rw [mode,inv_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (eigen_nonneg _ _) (norm_nonneg _))]
  rfl

lemma base_bound (R : Body) (u : Aˣ) (φ : A →ₐ[ℂ] (E →L[ℂ] E)) (b : HilbertBasis ℕ ℂ E)
    {z : ℂ} (h : ∀ i, φ u (b i) = mode R i z • b i)
    {M : ℝ} (hm : ∀ i, diagonal R i z ≤ M) : ‖φ (↑u⁻¹:A)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg ((mode R 0 z)⁻¹)).trans (by rw [mode_norm];exact hm 0)
  apply diagonal_norm b _ hM
  intro i
  have he : φ (↑u⁻¹:A) (φ u (b i)) = b i := by
    change (φ (↑u⁻¹:A) * φ (u:A)) (b i) = _
    rw [← map_mul,Units.inv_mul,map_one]
    rfl
  rw [h,map_smul] at he
  have hn : mode R i z ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact b.orthonormal.ne_zero i he.symm
  refine ⟨(mode R i z)⁻¹,?_,(mode_norm R i z).le.trans (hm i)⟩
  exact ((inv_smul_eq_iff₀ hn).mpr he.symm).symm

end Polygon.Tail
