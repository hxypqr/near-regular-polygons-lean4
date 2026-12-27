import Polygon.OrbitSquareEffective
import Polygon.OrbitSquareMatrix

/-! The symmetric two-dimensional second-order form in the ordered sine basis. -/
noncomputable section
namespace Polygon.Square.Domain
open MatrixSplit
open scoped Matrix
variable {R : Body} {m n : ℕ}

def effectiveMatrix (hR : Regular 4 R) (m n : ℕ) (u v : ℝ) : Mat :=
  !![effective hR m n m n u v, effective hR m n n m u v;
     effective hR n m m n u v, effective hR n m n m u v]

theorem effectiveMatrix_symm (hR : Regular 4 R) (m n : ℕ) (u v : ℝ) :
    (effectiveMatrix hR m n u v).IsSymm := by
  have he := effective_symmetry hR (freq_swap m n) u v
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact he | exact he.symm

theorem effectiveMatrix_half (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (u v : ℝ) :
    h (effectiveMatrix hR m n u v) = (u^2-v^2) * splittingL m n :=
  effective_half hR hm hn u v

theorem effectiveMatrix_odd (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (ho : Odd (m+n)) (u v : ℝ) :
    a (effectiveMatrix hR m n u v) = u*v * Kmixed m n :=
  effective_odd hR hm hn ho u v

theorem effectiveMatrix_even (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (he : Even (m+n)) (u v : ℝ) :
    a (effectiveMatrix hR m n u v) = (u^2+v^2) * evenCoupling hR m n :=
  effective_even hR hm hn he u v

theorem effectiveMatrix_odd_value (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (ho : Odd (m+n)) (u v : ℝ) :
    value (effectiveMatrix hR m n u v) =
      ((u^2-v^2) * splittingL m n)^2 + (u*v * Kmixed m n)^2 := by
  rw [value,effectiveMatrix_half hR hm hn,effectiveMatrix_odd hR hm hn ho]

theorem effectiveMatrix_even_value (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (he : Even (m+n)) (u v : ℝ) :
    value (effectiveMatrix hR m n u v) =
      ((u^2-v^2) * splittingL m n)^2 + ((u^2+v^2) * evenCoupling hR m n)^2 := by
  rw [value,effectiveMatrix_half hR hm hn,effectiveMatrix_even hR hm hn he]

end Polygon.Square.Domain
