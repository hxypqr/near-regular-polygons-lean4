import Polygon.CornerRateKernelMass

/-! A deterministic fourth-moment bound for loss of a pinned trajectory. -/

noncomputable section
namespace Polygon.CornerRate.Kernel.Loss
open Set MeasureTheory Filter Real Metric
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction

lemma pinned_norm (w : BridgePath) (u : Motion.Time) : ‖pin w u‖ ≤ 2 * ‖w‖ := by
  change ‖w u - u.val • w endpoint‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg u.property.1, two_mul]
  exact add_le_add (w.norm_coe_le_norm u)
    ((mul_le_of_le_one_left (norm_nonneg _) u.property.2).trans (w.norm_coe_le_norm endpoint))

lemma survives_of_small {r t : ℝ} {K : Body} {x : Plane}
    (h : ball x r ⊆ interior K.pts) (p q : Construction.Pair)
    (hs : √(2*t) * (‖planar p‖ + 2 * ‖planar q‖) < r) :
    q ∈ survives K t x (x + √(2*t) • planar p endpoint) := by
  intro u
  apply h
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, add_assoc, add_sub_cancel_left]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hs
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg u.property.1,
    Real.norm_of_nonneg (sqrt_nonneg _), mul_add]
  have hs' := sqrt_nonneg (2*t)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pinned_norm _ _) hs')
  exact (mul_le_of_le_one_left (by positivity) u.property.2).trans
    (mul_le_mul_of_nonneg_left ((planar p).norm_coe_le_norm endpoint) hs')

private lemma markov {r t a b : ℝ} (hr : 0 < r) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : r ≤ √(2*t) * (a + 2*b)) :
    1 ≤ (32 * t^2 / r^4) * (a^4 + 16*b^4) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < r^4), one_mul]
  calc
    r ^ 4 ≤ (√(2*t) * (a + 2*b)) ^ 4 := pow_le_pow_left₀ hr.le h 4
    _ ≤ (√(2*t)) ^ 4 * (2 ^ (4 - 1 : ℕ) * (a^4 + (2*b)^4)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (add_pow_le ha (by positivity) 4) (by positivity)
    _ = _ := by
      rw [show (√(2*t)) ^ 4 = (2*t)^2 by
        rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, sq_sqrt (by positivity)]]
      ring

lemma indicator_loss {r t : ℝ} {K : Body} {x : Plane}
    (hr : 0 < r) (ht : 0 < t) (h : ball x r ⊆ interior K.pts) (p q : Construction.Pair) :
    1 - (survives K t x (x + √(2*t) • planar p endpoint)).indicator
      (1 : Construction.Pair → ℝ) q ≤
        (32 * t^2 / r^4) * (‖planar p‖^4 + 16 * ‖planar q‖^4) := by
  by_cases hq : q ∈ survives K t x (x + √(2*t) • planar p endpoint)
  · rw [indicator_of_mem hq, Pi.one_apply, sub_self]
    positivity
  rw [indicator_of_notMem hq, sub_zero]
  exact markov hr ht (norm_nonneg _) (norm_nonneg _)
    (le_of_not_gt fun hs => hq (survives_of_small h p q hs))

end Polygon.CornerRate.Kernel.Loss
