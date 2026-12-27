import Polygon.OrbitWordHessian

/-! # Signature of the stationary phase

The longitudinal block has equally many positive and negative squares.
The remaining r diagonal entries are positive on every active cut.
-/
noncomputable section
namespace Polygon
namespace Transfer
open Real Finset Matrix
open scoped Matrix

def pairChange (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 1 (differenceMatrix m)⁻¹ (-(differenceMatrix m)⁻¹)

lemma difference_inverse (m : ℕ) : differenceMatrix m * (differenceMatrix m)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [difference_det];exact isUnit_one)

theorem paired (m : ℕ) :
    (pairChange m)ᵀ * longitudinal m * pairChange m =
      Matrix.fromBlocks (1 + 1 : Matrix (Fin m) (Fin m) ℝ) 0 0
        (-(1 + 1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have ht : ((differenceMatrix m)⁻¹)ᵀ * (differenceMatrix m)ᵀ = 1 := by
    rw [← transpose_mul,difference_inverse,transpose_one]
  rw [pairChange,longitudinal,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_neg,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_zero,neg_mul,mul_neg,zero_add,add_zero,ht,difference_inverse]
  congr 1 <;> abel_nf
  all_goals try erw [difference_inverse m]
  all_goals abel

theorem pairChange_det (m : ℕ) : (pairChange m).det ≠ 0 := by
  have he := congrArg Matrix.det (paired m)
  rw [det_mul,det_mul,det_transpose,det_fromBlocks_zero₂₁,det_neg] at he
  have h : (1 + 1 : Matrix (Fin m) (Fin m) ℝ).det ≠ 0 := by
    rw [← two_smul ℝ (1 : Matrix (Fin m) (Fin m) ℝ),det_smul,det_one,mul_one]
    positivity
  intro hz
  rw [hz,zero_mul,zero_mul] at he
  exact (mul_ne_zero h (mul_ne_zero (pow_ne_zero _ (by norm_num)) h)) he.symm

end Transfer
end Polygon
