import Polygon.OrbitAngleLaplace

/-! # Summing sector modes under the radial Laplace integral -/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set

def order (q : ℝ) (n : ℕ) := q*((n:ℝ)+1)

variable {q t : ℝ}

lemma order_one (hq : 1 ≤ q) (n : ℕ) : 1 ≤ order q n := by
  unfold order
  exact one_le_mul_of_one_le_of_one_le hq (by simp)

lemma mode_sum (hq : 1 ≤ q) (ht : 0 < t) :
    HasSum (fun n : ℕ => exp (-(2*t) * order q n)/sinh (2*t))
      (1/(sinh (2*t) * (exp (2*(q*t)) - 1))) := by
  let r := exp (-(2*(q*t)))
  have hq' : 0 < q := by linarith
  have hr : r ∈ Ioo (0:ℝ) 1 := exp_parameter (mul_pos hq' ht)
  have he : (fun n : ℕ => exp (-(2*t) * order q n)/sinh (2*t)) =
      (fun n : ℕ => (r / sinh (2*t)) * r^n) := by
    funext n
    rw [order,show -(2*t) * (q*((n:ℝ)+1)) = -(2*(q*t))+(n:ℝ)*(-(2*(q*t))) by ring,
      exp_add,exp_nat_mul]
    unfold r
    ring
  rw [he]
  convert! (hasSum_geometric_of_lt_one hr.1.le hr.2).mul_left (r/sinh (2*t)) using 1
  have ht' := sinh_pos_iff.mpr (show 0 < 2*t by positivity)
  have ha := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 2*(q*t) by positivity))
  unfold r
  rw [exp_neg]
  field_simp

theorem angular_integral (hq : 1 ≤ q) (ht : 0 < t) :
    (∫ u in Ioi (0:ℝ), ∑' n : ℕ, damped (order q n) t u) =
      1/(sinh (2*t) * (exp (2*(q*t)) - 1)) := by
  have hi (n : ℕ) := (damped_transform (order_one hq n) ht).1
  have he (n : ℕ) := (damped_transform (order_one hq n) ht).2
  have hs : Summable (fun n : ℕ => ∫ u in Ioi (0:ℝ), ‖damped (order q n) t u‖) := by
    apply (mode_sum hq ht).summable.congr
    intro n
    rw [← he]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact (Real.norm_of_nonneg (mul_nonneg (exp_pos _).le
      (bessel_nonneg _ hu (order_one hq n)))).symm
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [he]
  exact (mode_sum hq ht).tsum_eq

end CornerRate.Angle
end Polygon
