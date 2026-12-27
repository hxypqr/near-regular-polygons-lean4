import Polygon.OrbitSquareEvaluation
import Polygon.OrbitSquareDomainFirst
import Polygon.OrbitSquareIntegralForm

/-! # Physical weak equations and second-order energy tests

The right hand sides are the first variations of energy minus the
unperturbed eigenvalue times mass. -/
noncomputable section
namespace Polygon.Square.Domain
open Tail.Physical
open scoped RealInnerProductSpace
variable {R : Body} {m n : ℕ}

theorem response_first (hR : Regular 4 R) (hs : Selected m n ∨ Selected n m)
    (v : H R) :
    ⟪response hR m n, v⟫ - Frequency m n * ⟪embed R (response hR m n), embed R v⟫ =
      -firstForm 1 0 (Frequency m n) (mode hR m n) v := by
  rw [response_weak hR hs, Frequency, energy, firstForm_mode, one_mul, zero_mul, add_zero]

theorem responseY_first (hR : Regular 4 R) (hs : Selected m n ∨ Selected n m)
    (v : H R) :
    ⟪responseY hR m n, v⟫ - Frequency m n * ⟪embed R (responseY hR m n), embed R v⟫ =
      -firstForm 0 1 (Frequency m n) (mode hR m n) v := by
  rw [responseY_weak hR hs, Frequency, energy, firstForm_mode, one_mul, zero_mul, zero_add]

theorem diagonal_formula (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    direct 1 0 (mode hR m n) (mode hR m n) +
      firstForm 1 0 (Frequency m n) (mode hR m n) (response hR m n) = Kdiag m n := by
  rw [Frequency, energy, firstForm_mode, one_mul, zero_mul, add_zero]
  exact diagonal_eq hR hm hn

theorem coupling_formula (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (ho : Odd (m+n)) :
    mixed (mode hR m n) (mode hR n m) +
      (firstForm 0 1 (Frequency m n) (mode hR n m) (response hR m n) +
       firstForm 1 0 (Frequency m n) (mode hR n m) (responseY hR m n)) = Kmixed m n := by
  rw [← freq_swap m n, Frequency, energy, firstForm_mode, firstForm_mode,
    one_mul, zero_mul, zero_add, one_mul, zero_mul, add_zero]
  exact coupling_eq hR hm hn ho

end Polygon.Square.Domain
