import Polygon.SquareRank
import Polygon.SquareTail

/-! # Square perturbation formulas

The direct entries are the scalar expressions after integration of B₂.
The resolvent terms use the infinite Fourier series. For the mixed
entry both products in the coefficient of uv occur. -/

noncomputable section
namespace Polygon.Square
open Real

def stretch (m n : ℕ) : ℝ := 2*π^2*((n:ℝ)^2-m^2)

/-- Direct coefficient of u² in B₂(f_mn,f_mn). -/
def directDiag (m n : ℕ) : ℝ := 2/3*π^2*m^2+2-2*(m:ℝ)^2/n^2

/-- One-dimensional overlap integrals for opposite parity modes,
with weights 1 and (x−1/2)², respectively. -/
def overlap (m n : ℕ) : ℝ := 2*n/(π*((n:ℝ)^2-m^2))

def weightedOverlap (m n : ℕ) : ℝ :=
  overlap m n / 4 - 4*n*((n:ℝ)^2+3*m^2)/(π^3*((n:ℝ)^2-m^2)^3)

/-- Direct coefficient of uv in B₂(f_mn,f_nm) for opposite parity. -/
def directMixed (m n : ℕ) : ℝ :=
  32*π^2*((m:ℝ)^2*weightedOverlap m n*overlap m n +
    (n:ℝ)^2*weightedOverlap n m*overlap n m)

def Kdiag (m n : ℕ) : ℝ :=
  directDiag m n - ∑' k, modeCoeff m n k^2 / (π^2 * modeGap m n k)

def Kmixed (m n : ℕ) : ℝ :=
  directMixed m n - ∑' k,
    (modeCoeff m n k*modeCoeff m n k.swap + modeCoeff n m k.swap*modeCoeff n m k) /
      (π^2 * modeGap m n k)

def splittingL (m n : ℕ) : ℝ := (Kdiag m n - Kdiag n m)/2

variable {m n : ℕ}

lemma stretch_ne (hmn : m < n) : stretch m n ≠ 0 := by
  have h := stretch_pos hmn
  unfold stretch
  positivity

lemma diagonal_second (m n : ℕ) :
    Kdiag m n = directDiag m n - (π^2)⁻¹ * Y m n := by
  unfold Kdiag Y
  rw [← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [summand,show partner false k = k by rfl,← sq]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma mixed_second (hS : energy m n < 442) (hb : ParsevalBound m n)
    (hb' : ParsevalBound n m) :
    Kmixed m n = directMixed m n - (π^2)⁻¹ * (X m n + X n m) := by
  have hS' : energy n m < 442 := by rwa [energy_comm]
  unfold Kmixed X
  rw [← ((series_tail hS hb true).1.tsum_add (series_tail hS' hb' true).1),← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  simp only [summand,show partner true k = k.swap by rfl,modeGap,energy_comm n m,
    div_eq_mul_inv,mul_inv]
  ring

lemma direct_shear (m n : ℕ) :
    -(4*π^2*((m:ℝ)^2*overlap m n^2+(n:ℝ)^2*overlap n m^2)) = off m n := by
  unfold overlap off
  rw [show (m:ℝ)^2-n^2 = -((n:ℝ)^2-m^2) by ring]
  simp only [div_eq_mul_inv,mul_inv,inv_neg]
  field_simp
  ring

lemma direct_mixed_eq (hmn : m < n) :
    directMixed m n = off m n *
      (-2 + 1/π^2 * (32*energy m n/((n:ℝ)^2-m^2)^2)) := by
  have hp := stretch_pos hmn
  unfold directMixed weightedOverlap overlap off energy
  rw [show (m:ℝ)^2-n^2 = -((n:ℝ)^2-m^2) by ring]
  field_simp
  ring

theorem even_ratio_eq (hm : 0 < m) (hmn : m < n) :
    splittingL m n / stretch m n = evenRatio m n := by
  have hn := hm.trans hmn
  have hp := stretch_pos hmn
  rw [splittingL,diagonal_second,diagonal_second]
  unfold stretch directDiag evenRatio energy
  field_simp
  ring

theorem odd_ratio_eq (hm : 0 < m) (hmn : m < n) (hS : energy m n < 442)
    (hb : ParsevalBound m n) (hb' : ParsevalBound n m) :
    Kmixed m n / off m n = oddRatio m n := by
  rw [mixed_second hS hb hb',direct_mixed_eq hmn,div_eq_iff (off_ne hm hmn)]
  unfold oddRatio
  have hp := off_ne hm hmn
  have he := stretch_pos hmn
  field_simp
  ring

theorem even_split (hm : 0 < m) (hmn : m < n) (hn : n ≤ 5) :
    EvenEstimate m n (splittingL m n / stretch m n) := by
  rw [even_ratio_eq hm hmn]
  exact small_even hm hmn hn

theorem odd_split (hm : 0 < m) (hmn : m < n) (hn : n ≤ 5) :
    OddEstimate m n (Kmixed m n / off m n) := by
  have hm' := hmn.le.trans hn
  rw [odd_ratio_eq hm hmn (small_energy hm' hn) (parseval_small hm hm' (hm.trans hmn) hn)
    (parseval_small (hm.trans hmn) hn hm hm')]
  exact small_odd hm hmn hn

/-- The normalized splitting rows span for arbitrary nuisance entries,
using the full second-variation series for all five required pairs. -/
theorem square_jet_span (l : ℝ) (p : Fin 5 → ℝ) (w w' : Fin 3 → ℝ) :
    Submodule.span ℝ ({areaRow, perimeterRow l p,
      evenRow (splittingL 1 3 / stretch 1 3),
      evenRow (splittingL 2 4 / stretch 2 4),
      evenRow (splittingL 1 5 / stretch 1 5),
      oddRow (Kmixed 1 2 / off (1:ℕ) (2:ℕ)) w,
      oddRow (Kmixed 1 4 / off (1:ℕ) (4:ℕ)) w'} : Set Row) = ⊤ :=
  span_of_splittings (even_split (by decide) (by decide) (by decide))
    (even_split (by decide) (by decide) (by decide))
    (even_split (by decide) (by decide) (by decide))
    (odd_split (by decide) (by decide) (by decide))
    (odd_split (by decide) (by decide) (by decide)) l p w w'

end Polygon.Square
