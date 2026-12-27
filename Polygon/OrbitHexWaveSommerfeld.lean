import Polygon.OrbitHexWaveSommerfeldLaplace

/-! Sommerfeld's representation of the modified Bessel function
at an arbitrary real order at least one. -/
noncomputable section
namespace Polygon.CornerRate.Angle
open Real Filter Topology Set MeasureTheory

lemma Sommerfeld.error_zero {ν u : ℝ} (hν : 1 ≤ ν) (hu : 0 < u) :
    Sommerfeld.error ν u = 0 := by
  let f := fun x => exp (-(2*x)) * Sommerfeld.error ν x
  have hi : IntegrableOn f (Ioi (0:ℝ)) :=
    (Sommerfeld.error_laplace hν (by norm_num : (1:ℝ) < 2)).1
  have hc : ContinuousAt f u :=
    ContinuousAt.mul (by fun_prop) (Sommerfeld.error_continuous hν hu)
  have hm (k : ℕ) : (∫ x in Ioi (0:ℝ), exp (-x)^k * f x) = 0 := by
    refine Eq.trans ?_ (Sommerfeld.error_laplace hν
      (by linarith [Nat.cast_nonneg (α:=ℝ) k] : 1 < k + (2:ℝ))).2
    apply integral_congr_ae
    filter_upwards with x
    unfold f
    rw [← mul_assoc,← exp_nat_mul,← exp_add,show (k:ℝ)*(-x)+ -(2*x) = -((k+2:ℝ)*x) by ring]
  have hz := Sector.moment_unique hi hc hu hm
  unfold f at hz
  exact (mul_eq_zero.mp hz).resolve_left (exp_pos _).ne'

theorem sommerfeld {ν u : ℝ} (hν : 1 ≤ ν) (hu : 0 < u) :
    π * bessel ν u = (∫ x in (0:ℝ)..π, exp (u*cos x) * cos (ν*x)) -
      sin (ν*π) * (∫ y in Ioi (0:ℝ), exp (-(u*cosh y)) * exp (-(ν*y))) := by
  have he := (sub_eq_zero.mp (Sommerfeld.error_zero hν hu)).symm
  simpa only [Sommerfeld.geometric,Sommerfeld.diffracted,mul_neg,
    intervalIntegral.integral_of_le pi_pos.le] using he

end Polygon.CornerRate.Angle
