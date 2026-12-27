import Polygon.OrbitSquarePhysical
import Polygon.OrbitSquareCorrector
import Polygon.OrbitSquareDomainSource
import Polygon.OrbitSquareIntegralVerified
import Polygon.OrbitSquareDomainStretch

/-! # Exact evaluation of the square's reduced quadratic forms

The load functions, weak solutions and the direct terms in the effective
matrix all live on the same physical body. -/
noncomputable section
namespace Polygon.Square.Domain
open Real Tail.Physical
open scoped RealInnerProductSpace
variable {R : Body} {m n : ℕ}

def response (hR : Regular 4 R) (m n : ℕ) : H R :=
  -(physical hR).reduced m n (sourceLoad R m n)

def responseY (hR : Regular 4 R) (m n : ℕ) : H R :=
  -(physical hR).reduced m n (swapLoad R n m)

def diagonal (hR : Regular 4 R) (m n : ℕ) :=
  direct 1 0 (mode hR m n) (mode hR m n) +
    sourceLoad R m n (response hR m n)

def coupling (hR : Regular 4 R) (m n : ℕ) :=
  mixed (mode hR m n) (mode hR n m) +
    (swapLoad R m n (response hR m n) + sourceLoad R n m (responseY hR m n))

theorem response_weak (hR : Regular 4 R) (hs : Selected m n ∨ Selected n m)
    (v : H R) :
    ⟪response hR m n, v⟫ - Frequency m n * ⟪embed R (response hR m n),embed R v⟫ =
    -sourceLoad R m n v := by
  have hp : 0 < m ∧ 0 < n := by unfold Selected at hs; omega
  exact (physical hR).correction_weak hs _ (sourceLoad_mode hR hp.1 hp.2) v

theorem responseY_weak (hR : Regular 4 R) (hs : Selected m n ∨ Selected n m)
    (v : H R) :
    ⟪responseY hR m n, v⟫ - Frequency m n * ⟪embed R (responseY hR m n),embed R v⟫ =
    -swapLoad R n m v := by
  have hp : 0 < m ∧ 0 < n := by unfold Selected at hs; omega
  exact (physical hR).y_correction hs _ (swapLoad_mode hR hp.2 hp.1) v

theorem diagonal_eq (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    diagonal hR m n = Kdiag m n := by
  rw [diagonal, direct_diag hR hm hn, response]
  exact (physical hR).diag_add _ (sourceLoad_mode hR hm hn)

theorem coupling_eq (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (ho : Odd (m+n)) :
    coupling hR m n = Kmixed m n := by
  rw [coupling, direct_mixed hR ho, response, responseY]
  exact (physical hR).mix_add _ _ _ _ (sourceLoad_mode hR hm hn)
    (swapLoad_mode hR hm hn) (swapLoad_mode hR hn hm) (sourceLoad_mode hR hn hm)

theorem half_difference (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    (diagonal hR m n - diagonal hR n m)/2 = splittingL m n := by
  rw [diagonal_eq hR hm hn, diagonal_eq hR hn hm]; rfl

end Polygon.Square.Domain
