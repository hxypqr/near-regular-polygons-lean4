import Polygon.CapacityPair
import Polygon.CapacityMatrix

/-! The relative trace estimate on a complete eigenvalue cluster. -/
noncomputable section
namespace Polygon.Capacity.Pair
open Finset Filter
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : ℕ → ℝ} (P : Pair H V x y)

def overlap (j k : ℕ) := ⟪P.v k,P.u j⟫^2

def rest (j : ℕ) (J : Finset ℕ) := 1 - ∑ k ∈ J, P.overlap j k

lemma overlap_nonneg (j k : ℕ) : 0 ≤ P.overlap j k := sq_nonneg _

lemma row (j : ℕ) (J : Finset ℕ) : ∑ k ∈ J, P.overlap j k ≤ 1 := by
  simpa only [overlap,Real.norm_eq_abs,sq_abs,P.ou.norm_eq_one,one_pow] using
    P.ov.sum_inner_products_le (s := J) (P.u j)

lemma col (k : ℕ) (J : Finset ℕ) : ∑ j ∈ J, P.overlap j k ≤ 1 := by
  simpa only [overlap,Real.norm_eq_abs,sq_abs,P.ov.norm_eq_one,one_pow,real_inner_comm (P.v k)]
    using P.ou.sum_inner_products_le (s := J) (P.v k)

lemma row_sq (j : ℕ) (J : Finset ℕ) :
    ∑ k ∈ J, ((y k)⁻¹)^2 * P.overlap j k ≤ ‖P.B (P.u j)‖^2 := by
  simpa only [P.B_row,Real.norm_eq_abs,sq_abs,mul_pow,overlap] using
    P.ov.sum_inner_products_le (s := J) (P.B (P.u j))

lemma rest_bound (j : ℕ) (J : Finset ℕ) {δ : ℝ} (ha : δ ≤ ((x j)⁻¹)^2)
    (hg : ∀ k, k ∉ J → δ ≤ ((x j)⁻¹ - (y k)⁻¹)^2) :
    δ * P.rest j J ≤ ‖P.D‖ * P.diag j := by
  have hb := gap_bound (b := fun k => (y k)⁻¹) (P.overlap_nonneg j) ha hg
    (fun n => P.row j (range n)) (fun n => P.row_sq j (range n)) (P.expansion _)
  refine le_trans ?_ (P.residual_sq (P.u j))
  change _ ≤ ‖P.embed (P.q (P.u j))-P.B (P.u j)‖^2
  rw [P.outer, norm_sub_sq_real, norm_smul, P.ou.norm_eq_one, mul_one, Real.norm_eq_abs,
    sq_abs, real_inner_smul_left, ← mul_assoc]
  exact hb

theorem trace_bound (J : Finset ℕ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hb : ∀ k, 0 ≤ (y k)⁻¹ ∧ (y k)⁻¹ ≤ M)
    (hg : ∀ j ∈ J, δ ≤ ((x j)⁻¹)^2 ∧ ∀ k, k ∉ J → δ ≤ ((x j)⁻¹ - (y k)⁻¹)^2) :
    |(∑ j ∈ J, ((x j)⁻¹ - (y j)⁻¹)) - (∑ j ∈ J, P.diag j)| ≤
      M * (‖P.D‖ * (∑ j ∈ J, P.diag j) / δ) := by
  have ht (j : ℕ) := complement (b := fun k => (y k)⁻¹)
    (P.overlap_nonneg j) hM hb (fun n => P.row j (range n)) (P.expansion _) J
  have hu : |∑ j ∈ J, (⟪P.u j,P.B (P.u j)⟫ - (y j)⁻¹)| ≤ M * ∑ j ∈ J, P.rest j J :=
    matrix_trace (c := P.overlap) (b := fun k => (y k)⁻¹) hb
      (fun k _ => P.col k J) (fun j _ => (ht j).1) (fun j _ => (ht j).2)
  have hv : δ * ∑ j ∈ J, P.rest j J ≤ ‖P.D‖ * ∑ j ∈ J, P.diag j := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun j hj => P.rest_bound j J (hg j hj).1 (hg j hj).2
  rw [← sum_sub_distrib]
  simp_rw [P.diag_eq,sub_sub_sub_cancel_left]
  refine hu.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hδ).mpr ?_) hM)
  rw [mul_comm]
  simpa only [P.diag_eq] using hv

end Polygon.Capacity.Pair

