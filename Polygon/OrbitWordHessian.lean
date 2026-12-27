import Polygon.OrbitWordStationary

/-! # Normal Hessian for the word phase

The longitudinal block is the off-diagonal symmetrization of the
anchored difference matrix N. Squaring it computes its absolute
determinant without choosing an ordering for the coordinates.
-/
noncomputable section
namespace Polygon
namespace Transfer
open Real Finset Matrix
open scoped Matrix

def differenceMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) - (if i.val+1 = j.val then 1 else 0)

theorem difference_det (m : ℕ) : (differenceMatrix m).det = 1 := by
  have ht : (differenceMatrix m).BlockTriangular id := by
    intro i j h
    change j < i at h
    simp [differenceMatrix,ne_of_gt h,show i.val+1 ≠ j.val by omega]
  rw [det_of_upperTriangular ht]
  exact prod_eq_one fun i _ => by simp [differenceMatrix]

def longitudinal (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 (differenceMatrix m) (differenceMatrix m)ᵀ 0

theorem longitudinal_det (m : ℕ) : |(longitudinal m).det| = 1 := by
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,sq,← det_mul,longitudinal,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  rw [det_fromBlocks_zero₂₁,det_mul,det_mul,det_transpose,difference_det]
  norm_num

abbrev NormalCoordinates (r : ℕ) := Fin r ⊕ Fin (r-1) ⊕ Fin (r-1)

namespace Circuit
variable {n r : ℕ} [NeZero n] [NeZero r] (C : Circuit n r)

def normalHessian (s : Fin r → ℝ) (ρ : ℝ) :
    Matrix (NormalCoordinates r) (NormalCoordinates r) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun i => transverse ((C.legs i).length 0) (s i) ρ)
    0 0 (longitudinal (r-1))

lemma transverse_pos {s : Fin r → ℝ} (hs : C.Cuts s)
    {ρ : ℝ} (hρ : 0 < ρ) (i : Fin r) :
    0 < transverse ((C.legs i).length 0) (s i) ρ :=
  div_pos (mul_pos hρ (C.length_pos i)) (mul_pos (hs i).1 (sub_pos.mpr (hs i).2))

theorem normal_det {s : Fin r → ℝ} (hs : C.Cuts s) {ρ : ℝ} (hρ : 0 < ρ) :
    |(C.normalHessian s ρ).det| = ∏ i, transverse ((C.legs i).length 0) (s i) ρ := by
  rw [normalHessian,det_fromBlocks_zero₂₁,det_diagonal,abs_mul,longitudinal_det,mul_one,
    abs_of_pos (prod_pos fun i _ => C.transverse_pos hs hρ i)]

theorem normal_density {s : Fin r → ℝ} (hs : C.Cuts s) {ρ : ℝ} (hρ : 0 < ρ)
    (η : Fin r → Bool) :
    (-1:ℝ)^(C.hits + ∑ i, (η i).toNat) *
      ((∏ i, cone n (C.angle i (η i)) / √(s i * ((C.legs i).length 0 - s i))) /
        √|(C.normalHessian s ρ).det|) = C.density s η ρ := by
  rw [C.normal_det hs hρ,Real.sqrt_prod _ (fun i _ => (C.transverse_pos hs hρ i).le)]
  unfold density
  congr 1
  exact (prod_div_distrib _ _).symm

end Circuit
end Transfer
end Polygon
