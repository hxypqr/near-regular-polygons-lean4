import Polygon.CapacityTrace

/-! # Initial inverse-eigenvalue shifts controlled by individual capacities

The spectral interval may end inside a multiple eigenvalue. At the last
retained reciprocal eigenvalue we subtract a common threshold, so the
remaining row and column estimates only use Bessel's inequality. -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Finset
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : ℕ → ℝ} (D : Capacity.Pair H V x y)

lemma threshold (hy : ∀ i, 0 < y i) (hmono : Monotone y) (j n : ℕ) :
    ⟪D.u j,D.B (D.u j)⟫ ≤ (y n)⁻¹ +
      ∑ k ∈ range n, ((y k)⁻¹ - (y n)⁻¹) * D.overlap j k := by
  apply le_of_tendsto (D.expansion (D.u j))
  filter_upwards [eventually_ge_atTop n] with m hm
  have he : ∑ k ∈ range m, (y k)⁻¹ * D.overlap j k ≤
      ∑ k ∈ range m, ((y n)⁻¹ * D.overlap j k +
        if k ∈ range n then ((y k)⁻¹ - (y n)⁻¹) * D.overlap j k else 0) := by
    apply sum_le_sum
    intro k _
    split_ifs with hk
    · exact le_of_eq (by ring)
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (hy _) (hy _)).mpr (hmono (le_of_not_gt (mt mem_range.mpr hk))))
      (D.overlap_nonneg _ _)
  rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr (range_mono hm),← mul_sum] at he
  exact he.trans (add_le_add (mul_le_of_le_one_right
    (inv_nonneg.mpr (hy _).le) (D.row j _)) le_rfl)

theorem kyFan (hy : ∀ i, 0 < y i) (hmono : Monotone y) (n : ℕ) :
    ∑ j ∈ range n, ((x j)⁻¹ - (y j)⁻¹) ≤ ∑ j ∈ range n, D.diag j := by
  have h₁ := sum_le_sum (s:=range n) fun j _ => threshold D hy hmono j n
  rw [sum_add_distrib,sum_comm (s:=range n) (t:=range n)] at h₁
  have h₂ : ∑ k ∈ range n, ∑ j ∈ range n, ((y k)⁻¹ - (y n)⁻¹) * D.overlap j k ≤
      ∑ k ∈ range n, ((y k)⁻¹ - (y n)⁻¹) := by
    apply sum_le_sum
    intro k hk
    rw [←mul_sum]
    exact mul_le_of_le_one_right (sub_nonneg.mpr
      ((inv_le_inv₀ (hy _) (hy _)).mpr (hmono (mem_range.mp hk).le))) (D.col k _)
  rw [sum_sub_distrib] at h₂
  simp only [D.diag_eq,sum_sub_distrib]
  linarith only [h₁,h₂]

theorem inv_shift (hy : ∀ i, 0 < y i) (hmono : Monotone y) (hx : ∀ i, 0 < x i)
    (hxy : ∀ i, x i ≤ y i) (n : ℕ) :
    (x n)⁻¹ - (y n)⁻¹ ≤ ∑ j ∈ range (n+1), D.energy j / (x j)^2 := by
  have he (j : ℕ) : D.energy j / (x j)^2 = D.diag j := by
    rw [D.energy_eq,mul_div_cancel_left₀ _ (pow_ne_zero 2 (hx _).ne')]
  simp_rw [he]
  refine le_trans ?_ (kyFan D hy hmono _)
  exact single_le_sum (f:=fun j => (x j)⁻¹ - (y j)⁻¹)
    (fun j _ => sub_nonneg.mpr ((inv_le_inv₀ (hy _) (hx _)).mpr (hxy j)))
    (mem_range.mpr (Nat.lt_succ_self n))

end Polygon.Sharp.Truncate

