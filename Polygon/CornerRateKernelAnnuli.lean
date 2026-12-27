import Polygon.Basic

/-! # Gaussian convolution estimated by integrals over concentric balls

For a finite radius, each point of the open ball belongs to the closed
ball of the next integer radius. This gives an inequality of finite sums
before taking the exhaustion limit. -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open Set MeasureTheory Filter Topology Metric Real

theorem annuli {x : Plane} {t : ℝ} (ht : 0 < t) {f : Plane → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hi : LocallyIntegrable f volume)
    {g : Plane → ℝ} (hg : Integrable g volume)
    (hb : ∀ y, g y ≤ Real.exp (-(dist x y)^2/(4*t)) / (4*Real.pi*t) * f y)
    (hs : Summable (fun j : ℕ => Real.exp (-(j:ℝ)^2) / (4*Real.pi*t) *
      (∫ y in Metric.closedBall x (((j:ℝ)+1)*Real.sqrt (4*t)), f y))) :
    (∫ y, g y) ≤ ∑' j : ℕ, Real.exp (-(j:ℝ)^2) / (4*Real.pi*t) *
      (∫ y in Metric.closedBall x (((j:ℝ)+1)*Real.sqrt (4*t)), f y) := by
  let r := √(4*t)
  have hr : 0 < r := by unfold r; positivity
  let B (n : ℕ) := ball x (n*r)
  let C (j : ℕ) := closedBall x (((j:ℝ)+1)*r)
  let w (j : ℕ) := exp (-(j:ℝ)^2) / (4*π*t)
  let F (j : ℕ) (y : Plane) := w j * (C j).indicator f y
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_ball
  have hC (j : ℕ) : MeasurableSet (C j) := measurableSet_closedBall
  have hm : Monotone B := by
    intro i j hij
    exact ball_subset_ball (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hr.le)
  have hU : (⋃ n, B n) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n,hn⟩ := exists_nat_gt (dist y x / r)
    exact mem_iUnion.mpr ⟨n,mem_ball.mpr ((div_lt_iff₀ hr).mp hn)⟩
  have hlim := tendsto_setIntegral_of_monotone hB hm hg.integrableOn
  rw [hU,setIntegral_univ] at hlim
  have hF (j : ℕ) : Integrable (F j) volume := by
    have hj : IntegrableOn f (C j) volume := hi.integrableOn_isCompact (isCompact_closedBall _ _)
    exact (hj.integrable_indicator (hC j)).const_mul (w j)
  have hn (j : ℕ) (y : Plane) : 0 ≤ F j y :=
    mul_nonneg (by unfold w; positivity) (indicator_nonneg (fun y _ => hf y) _)
  have hEq (j : ℕ) : (∫ y, F j y) = w j * (∫ y in C j, f y) := by
    unfold F
    rw [integral_const_mul,integral_indicator (hC j)]
  refine le_of_tendsto_of_tendsto' hlim hs.hasSum.tendsto_sum_nat ?_
  intro n
  change (∫ y in B n, g y) ≤ ∑ j ∈ Finset.range n, w j * (∫ y in C j, f y)
  rw [← integral_indicator (hB n)]
  simp_rw [← hEq]
  rw [← integral_finsetSum _ (fun j _ => hF j)]
  apply integral_mono (hg.indicator (hB n)) (integrable_finsetSum _ (fun j _ => hF j))
  intro y
  by_cases hy : y ∈ B n
  · rw [indicator_of_mem hy]
    let j := ⌊dist x y / r⌋₊
    have hd : 0 ≤ dist x y / r := div_nonneg dist_nonneg hr.le
    have hlow : (j:ℝ) ≤ dist x y / r := Nat.floor_le hd
    have hhigh : dist x y / r < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have hj : j ∈ Finset.range n := by
      apply Finset.mem_range.mpr
      apply Nat.cast_lt (α := ℝ) |>.mp
      exact hlow.trans_lt ((div_lt_iff₀ hr).mpr (by rw [dist_comm]; exact mem_ball.mp hy))
    have hmem : y ∈ C j := by
      apply mem_closedBall.mpr
      rw [dist_comm]
      exact ((div_lt_iff₀ hr).mp hhigh).le
    have hsq : (j:ℝ)^2 ≤ (dist x y)^2/(4*t) := by
      have h := pow_le_pow_left₀ (by positivity) hlow 2
      rw [div_pow,show r^2 = 4*t from Real.sq_sqrt (by positivity)] at h
      exact h
    refine (hb y).trans (le_trans ?_ (Finset.single_le_sum
      (f := fun k => F k y) (fun k _ => hn k y) hj))
    unfold F w
    rw [indicator_of_mem hmem,neg_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hsq)) (by positivity)) (hf y)
  · rw [indicator_of_notMem hy]
    exact Finset.sum_nonneg (fun k _ => hn k y)

end CornerRate.Kernel
end Polygon
