import Polygon.CapacityExpansion
import Polygon.CapacityTails

/-! Summable estimates for each of the two polar derivative components
and for the normalized corner remainder. -/
noncomputable section
namespace Polygon.Capacity.Expansion
open Real Bessel

variable (S : Expansion) {C x : ℝ}

lemma F_bound (n : ℕ) (hx : 0 < x) (hx' : x ≤ 1/2) :
    |F (S.order n) (S.z x)| ≤ 2 :=
  (range_bound (S.order_ge n) (S.z_nonneg x) (S.z_small hx hx')).2.trans (by norm_num)

lemma mode_bound (hc : ∀ j, |S.coeff j| ≤ C)
    (n : ℕ) (hx : 0 < x) (hx' : x ≤ 1/2) (t : ℝ) :
    ‖S.mode n x t‖ ≤ (x*(2*C)) * envelope n := by
  have hC := (abs_nonneg _).trans (hc 1)
  have hr : x^(S.power n) ≤ x * (1/2:ℝ)^n := radial_power' hx hx' S.low n
  have ht : |angularRatio (n+2) t| ≤ ((n:ℝ)+2)^2 := by
    refine (angular_bound _ _).trans ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [mode,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ x^(S.power n) by positivity)]
  calc
    _ ≤ C * (x*(1/2:ℝ)^n) * 2 * ((n:ℝ)+2)^2 := by
      gcongr
      · exact hc _
      · exact S.F_bound n hx hx'
    _ = _ := by unfold envelope; ring

lemma radial_factor (n : ℕ) (hx : 0 < x) (hx' : x ≤ 1/2) :
    |S.power n * F (S.order n) (S.z x) + 2*S.z x*dF (S.order n) (S.z x)| ≤
      ((n:ℝ)+2)*(8+2*bound) := by
  have hb := bound_nonneg
  have hp : |S.power n| ≤ ((n:ℝ)+2)*4 := by
    have hν := S.low
    unfold power
    rw [abs_of_nonneg (by positivity)]
    gcongr
    · norm_num
    · exact S.high
  have hz : |S.z x| ≤ 1 := (abs_of_nonneg (S.z_nonneg x)).trans_le (S.z_small hx hx')
  have hd := (derivative (S.order_ge n) (S.z_nonneg x) (S.z_small hx hx')).2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ((n:ℝ)+2)*4*2 + 2*1*bound := by
      gcongr
      exact S.F_bound n hx hx'
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hb]

lemma radial_bound (hc : ∀ j, |S.coeff j| ≤ C)
    (n : ℕ) (hx : 0 < x) (hx' : x ≤ 1/2) (t : ℝ) :
    ‖S.radial n x t‖ ≤ (C*(8+2*bound)) * envelope n := by
  have hC := (abs_nonneg _).trans (hc 1)
  have hb := bound_nonneg
  have hr : x^(S.power n - 1) ≤ (1/2:ℝ)^n := radial_power hx hx' S.low n
  have ht : |angularRatio (n+2) t| ≤ (n:ℝ)+2 := by
    simpa using angular_bound (n+2) t
  have hf := S.radial_factor n hx hx'
  rw [radial,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ x^(S.power n - 1) by positivity)]
  calc
    _ ≤ C * (1/2:ℝ)^n * (((n:ℝ)+2)*(8+2*bound)) * ((n:ℝ)+2) := by
      gcongr
      exact hc _
    _ = _ := by unfold envelope; ring

lemma transverse_bound (hc : ∀ j, |S.coeff j| ≤ C)
    (n : ℕ) (hx : 0 < x) (hx' : x ≤ 1/2) (t : ℝ) :
    ‖S.angularPart n x t‖ ≤ (C*8) * envelope n := by
  have hC := (abs_nonneg _).trans (hc 1)
  have hr : x^(S.power n - 1) ≤ (1/2:ℝ)^n := radial_power hx hx' S.low n
  obtain ⟨d,hd,ht⟩ := angular_derivative (n+2) t
  push_cast at ht
  have hν := S.low
  have hν' := S.high
  have hf := S.F_bound n hx hx'
  rw [angularPart,hd.deriv,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ x^(S.power n - 1) by positivity),
    abs_of_nonneg (show 0 ≤ S.ν by linarith)]
  calc
    _ ≤ C * (1/2:ℝ)^n * 4 * 2 * ((n:ℝ)+2)^2 := by
      gcongr
      exact hc _
    _ = _ := by unfold envelope; ring

end Polygon.Capacity.Expansion
