import Polygon.OrbitGramCoefficient
import Polygon.OrbitRouteBetween

/-! # Transverse square completion around a cyclic list of samples

A corner removes a cyclic off-diagonal entry. Starting the list there
turns the elimination map into a triangular map of determinant one. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

namespace Axis

def residual (q x : Samples k) (i : Fin (k+1)) := x (previous i) - q i * x i

def pivot (q : Samples k) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j => residual q (Pi.single j 1) (i+1)

theorem pivot_det (q : Samples k) {c : Fin (k+1)} (hc : q c = 0) : (pivot q).det = 1 := by
  let σ := Equiv.addLeft c
  let A := (pivot q).submatrix σ σ
  have he (i j : Fin (k+1)) (hj : j ≤ i) :
      A i j = (Pi.single (σ j) 1 : Samples k) (σ i) := by
    simp only [A,Matrix.submatrix_apply,pivot,Matrix.of_apply,residual,previous_sub,
      add_sub_cancel_right]
    by_cases hi : i.val+1 < k+1
    · have he : σ i + 1 ≠ σ j := by
        intro h
        have h' : i+1 = j := by
          apply σ.injective
          simpa only [σ,Equiv.coe_addLeft,←add_assoc] using h
        change j.val ≤ i.val at hj
        rw [← h',next_val,if_pos hi] at hj
        omega
      rw [Pi.single_eq_of_ne he,mul_zero,sub_zero]
    have hu : i+1 = 0 := Fin.ext (by rw [next_val,if_neg hi];rfl)
    have hv : σ i + 1 = c := by
      change c+i+1 = c
      rw [add_assoc,hu,add_zero]
    rw [hv,hc,zero_mul,sub_zero]
  have ht : A.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [he i j hij.le,Pi.single_eq_of_ne (σ.injective.ne hij.ne')]
  rw [← Matrix.det_submatrix_equiv_self σ,Matrix.det_of_upperTriangular ht]
  apply Finset.prod_eq_one
  intro i _
  exact (he i i le_rfl).trans (Pi.single_eq_same _ _)

theorem determinant (q d : Samples k) {c : Fin (k+1)} (hc : q c = 0)
    {M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ}
    (hM : ∀ i j, M i j = ∑ l, d l * residual q (Pi.single i 1) l *
      residual q (Pi.single j 1) l) :
    M.det = ∏ l, d l := by
  have he : M = (pivot q).transpose * (Matrix.diagonal (fun i => d (i+1)) * pivot q) := by
    ext i j
    rw [hM,Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun l => ?_)
    rw [Matrix.transpose_apply,Matrix.diagonal_mul]
    change residual q (Pi.single i 1) (l+1) * (d (l+1) * residual q (Pi.single j 1) (l+1)) = _
    simp only [Equiv.coe_addRight]
    ring
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,pivot_det q hc,
    one_mul,mul_one,Matrix.det_diagonal]
  exact Equiv.prod_comp (Equiv.addRight 1) d

end Axis

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
