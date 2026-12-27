import Polygon.BridgeBessel

/-! Uniform angular estimate before taking the boundary limit of the
wedge kernel. The m = 0 mode vanishes identically. -/
noncomputable section
namespace Polygon.Wedge
open Real Filter Set Topology

def angular (ν θ : ℝ) (m : ℕ) :=
  (sin ((m:ℝ)*ν*θ) / (m:ℝ))^2

def diagonal (ν r θ : ℝ) := 4*ν*exp (-(r^2/2)) *
  ∑' m, angular ν θ m * ∑' k, coefficient ν r m k

variable {ν x y r : ℝ}

lemma angular_bound (hν : 1 < ν) (hx : 0 < x) (hy : 0 < y) (m : ℕ) :
    angular ν (arctan (y/x)) m ≤ (ν * (y/x))^2 := by
  have hp : 0 < ν := by linarith
  have ht : 0 ≤ arctan (y/x) := arctan_nonneg.mpr (by positivity)
  by_cases hm : m = 0
  · subst m; simp [angular]; positivity
  have hm' : 0 < (m:ℝ) := by positivity
  unfold angular
  rw [← sq_abs,abs_div,abs_of_pos hm']
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hm']
  refine abs_sin_le_abs.trans ?_
  rw [abs_of_nonneg (by positivity),mul_comm (ν*(y/x)),← mul_assoc]
  have h := le_tan ht (arctan_lt_pi_div_two _)
  rw [tan_arctan] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma mass_sum (hν : 1 < ν) (hr : 0 < r) (hr' : r ≤ 1) :
    Summable (fun m => ∑' k, coefficient ν r m k) := by
  have h := (weight_sum.mul_left (4*(r^2)^ν)).mul_right (∑' k, ratio k)
  refine Summable.of_nonneg_of_le
    (fun m => tsum_nonneg (fun k => (bounds hν hr hr' m k).1)) (fun m => ?_) h
  have hs := ratio_sum.mul_left (4*(r^2)^ν * weight m)
  have hu := Summable.of_nonneg_of_le (fun k => (bounds hν hr hr' m k).1)
    (fun k => (bounds hν hr hr' m k).2) hs
  rw [← tsum_mul_left]
  exact hu.tsum_le_tsum (fun k => (bounds hν hr hr' m k).2) hs

theorem diagonal_bound (hν : 1 < ν) (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hr' : r ≤ 1) :
    diagonal ν r (arctan (y/x)) / y^2 ≤ constant ν * (r^2)^ν / x^2 := by
  let B := (ν*(y/x))^2
  let f (m : ℕ) := ∑' k, coefficient ν r m k
  have hp (m : ℕ) : 0 ≤ f m := tsum_nonneg fun k => (bounds hν hr hr' m k).1
  have hu (m : ℕ) : angular ν (arctan (y/x)) m * f m ≤ B*f m :=
    mul_le_mul_of_nonneg_right (angular_bound hν hx hy m) (hp m)
  have ha (m : ℕ) := mul_nonneg (show 0 ≤ angular ν (arctan (y/x)) m from sq_nonneg _) (hp m)
  have ht := (mass_sum hν hr hr').mul_left B
  have hs := Summable.of_nonneg_of_le ha hu ht
  have he := hs.tsum_le_tsum hu ht
  rw [tsum_mul_left] at he
  have h := he.trans (mul_le_mul_of_nonneg_left (total hν hr hr') (sq_nonneg _))
  have hv : 0 < ν := by linarith
  unfold diagonal
  apply (div_le_iff₀ (by positivity : 0 < y^2)).mpr
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (show -(r^2/2) ≤ 0 by nlinarith))) h
    (tsum_nonneg ha) (by positivity)).trans_eq ?_
  unfold B constant
  ring

end Polygon.Wedge
