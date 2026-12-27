import Polygon.BridgePointKernel
import Polygon.Simplicity

/-! # The first heat-normalized mode has a fixed sign

The nonnegative killed kernel at time k+1, multiplied by the inverse
first spectral weight, converges to the first spectral projector.
The gap at the ground state is already available for all convex bodies. -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open MeasureTheory Real Filter Topology Set Tail.Physical

variable (K : Body)

theorem ground_product (x y : Plane) : 0 ≤ pointMode K 0 x * pointMode K 0 y := by
  let A (j : ℕ) := pointMode K j x * pointMode K j y
  let B (j : ℕ) := exp (-1 * eigen K j) * A j
  let r (j : ℕ) := exp (eigen K 0 - eigen K j)
  let F (k j : ℕ) := B j * r j ^ k
  let G (j : ℕ) := if j = 0 then B 0 else 0
  have hs (t : ℝ) (ht : 0 < t) :
      HasSum (fun j => exp (-t * eigen K j) * A j) (killed K t x y) :=
    (Classical.choice (evolution K)).rows.pointwise_kernel ht x y
  have hb : Summable (fun j => ‖B j‖) := (hs 1 one_pos).summable.norm
  have hu (j : ℕ) : r j ∈ Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr (eigen_ordered K (Nat.zero_le _)))⟩
  have hlim : Tendsto (fun k => ∑' j, F k j) atTop (𝓝 (∑' j, G j)) := by
    refine tendsto_tsum_of_dominated_convergence hb ?_ (Eventually.of_forall fun k j => ?_)
    · intro j
      by_cases hj : j = 0
      · subst j
        simp [G,F,r]
      have hr : r j < 1 := exp_lt_one_iff.mpr (sub_neg.mpr
        ((first_gap K).trans_le (eigen_ordered K (Nat.one_le_iff_ne_zero.mpr hj))))
      simpa [F,G,hj] using (tendsto_pow_atTop_nhds_zero_of_lt_one (hu j).1 hr).const_mul (B j)
    · unfold F
      rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (hu j).1 _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hu j).1 (hu j).2)
  have hpos (k : ℕ) : 0 ≤ ∑' j, F k j := by
    have he : HasSum (F k) (exp (k*eigen K 0) * killed K (k+1) x y) := by
      refine ((hs (k+1) (by positivity)).mul_left (exp (k*eigen K 0))).congr_fun fun j => ?_
      unfold F B r
      rw [← exp_nat_mul,mul_right_comm (exp (-1 * eigen K j)),← exp_add,← mul_assoc (exp (k*eigen K 0)),← exp_add]
      congr 2
      ring
    rw [he.tsum_eq]
    exact mul_nonneg (exp_pos _).le (pos_kernel K (by positivity) x y)
  have hz : 0 ≤ B 0 := by
    simpa [G] using ge_of_tendsto hlim (Eventually.of_forall hpos)
  exact nonneg_of_mul_nonneg_right hz (exp_pos _)

end CornerRate.Kernel
end Polygon
