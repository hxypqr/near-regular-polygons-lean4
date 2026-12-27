import Polygon.CapacityMajorants

/-! Uniform bounds on the regular part and its polar gradient. -/
noncomputable section
namespace Polygon.Capacity.Expansion
open Real Bessel

variable (S : Expansion) {C x : ℝ}

def total := ∑' n, envelope n
lemma total_nonneg : 0 ≤ total := tsum_nonneg envelope_nonneg

def remConst (C : ℝ) := C * (1 + 2*total)
def radialConst (C : ℝ) := C*bound + (C*(8+2*bound))*total
def angularConst (C : ℝ) := C*8*total

theorem remainder_bound (hc : ∀ j, |S.coeff j| ≤ C)
    (hx : 0 < x) (hx' : x ≤ 1/2) (t : ℝ) :
    |S.G x t - S.coeff 1| ≤ remConst C * x := by
  have hC := (abs_nonneg _).trans (hc 1)
  have ht : ‖∑' n, S.mode n x t‖ ≤ x*(2*C) * total := by
    have h := tsum_of_norm_bounded (envelope_summable.mul_left (x*(2*C))).hasSum
      (fun n => S.mode_bound hc n hx hx' t)
    rwa [tsum_mul_left] at h
  have h₁ : |S.coeff 1 * (F S.ν (S.z x)-1)| ≤ C*x := by
    rw [abs_mul]
    refine mul_le_mul (hc 1) ?_ (abs_nonneg _) hC
    exact (remainder S.low (S.z_nonneg x) (S.z_small hx hx')).trans (by linarith [S.z_le hx hx'])
  rw [Real.norm_eq_abs] at ht
  rw [G,add_sub_right_comm,← mul_sub_one]
  exact (abs_add_le _ _).trans ((add_le_add h₁ ht).trans_eq (by unfold remConst; ring))

lemma radial_abs (hc : ∀ j, |S.coeff j| ≤ C)
    (hx : 0 < x) (hx' : x ≤ 1/2) (t : ℝ) :
    |S.radialPart x t| ≤ radialConst C := by
  have hC := (abs_nonneg _).trans (hc 1)
  have ht := tsum_of_norm_bounded (envelope_summable.mul_left (C*(8+2*bound))).hasSum
    (fun n => S.radial_bound hc n hx hx' t)
  rw [tsum_mul_left,Real.norm_eq_abs] at ht
  refine (abs_add_le _ _).trans (add_le_add ?_ ht)
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg S.nonneg (by positivity : 0 ≤ 2*x))]
  have hn := S.nonneg
  refine mul_le_mul (hc _) ?_ (by positivity) hC
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (mul_le_one₀ S.small (by positivity) (by linarith))).trans
      (derivative S.low (S.z_nonneg x) (S.z_small hx hx')).2

lemma transverse_abs (hc : ∀ j, |S.coeff j| ≤ C)
    (hx : 0 < x) (hx' : x ≤ 1/2) (t : ℝ) :
    |S.transverse x t| ≤ angularConst C := by
  have ht := tsum_of_norm_bounded (envelope_summable.mul_left (C*8)).hasSum
    (fun n => S.transverse_bound hc n hx hx' t)
  rwa [tsum_mul_left,Real.norm_eq_abs] at ht

end Polygon.Capacity.Expansion
