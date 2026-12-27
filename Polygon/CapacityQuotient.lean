import Polygon.CapacityProfile
import Polygon.CapacityRatio

/-! A common limiting quotient at both sides of a corner, with a
uniform estimate for the gradient in polar orthonormal coordinates. -/
noncomputable section
namespace Polygon.Capacity.Expansion
open Filter Real
open scoped Topology

variable (S T : Expansion) {C R c r : ℝ}

theorem value_limit {I : Type*} {l : Filter I} {x : I → ℝ}
    (hc : ∀ j, |S.coeff j| ≤ C) (hR : 0 < R) (hx : Tendsto x l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 < x i) (θ : I → ℝ) :
    Tendsto (fun i => S.value R (x i) (θ i)) l (𝓝 (S.coeff 1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb := hx.const_mul (modulus R C)
  rw [mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hb
  filter_upwards [hp,hx.eventually (gt_mem_nhds (half_pos hR))] with i hi hj
  rw [Real.norm_eq_abs]
  exact S.value_estimate hc hR hi hj _

theorem quotient_limit {I : Type*} {l : Filter I} {x : I → ℝ}
    (hS : ∀ j, |S.coeff j| ≤ C) (hT : ∀ j, |T.coeff j| ≤ C) (hR : 0 < R)
    (ht : 0 < T.coeff 1) (hx : Tendsto x l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 < x i) (θ : I → ℝ) :
    Tendsto (fun i => S.value R (x i) (θ i) / T.value R (x i) (θ i)) l
      (𝓝 (S.coeff 1/T.coeff 1)) :=
  (S.value_limit hS hR hx hp θ).div (T.value_limit hT hR hx hp θ) ht.ne'

theorem wave_quotient {θ : ℝ} (hν : S.ν = T.ν) (hr : 0 < r)
    (hθ : 0 < θ) (hθ' : θ < π/T.ν) (R : ℝ) :
    S.wave R r θ / T.wave R r θ = S.value R r θ / T.value R r θ := by
  have hν' := zero_lt_one.trans_le T.low
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos hν' hθ) ((lt_div_iff₀' hν').mp hθ')
  rw [wave,wave,hν]
  exact mul_div_mul_left _ _ (mul_pos (rpow_pos_of_pos hr _) hs).ne'

def ratioGrad (R r θ : ℝ) : Plane :=
  ((T.value R r θ)^2)⁻¹ •
    (T.value R r θ • S.gradient R r θ - S.value R r θ • T.gradient R r θ)

theorem ratio_bound (hS : ∀ j, |S.coeff j| ≤ C) (hT : ∀ j, |T.coeff j| ≤ C)
    (hR : 0 < R) (hc : 0 < c) (ht : c ≤ T.coeff 1)
    (hr : 0 < r) (hs : r < R/2) (hm : modulus R C * r ≤ c/2) (θ : ℝ) :
    |S.value R r θ / T.value R r θ - S.coeff 1/T.coeff 1| ≤
      (4*C*modulus R C/c^2)*r ∧
    ‖S.ratioGrad T R r θ‖ ≤ 8*(C+c/2)*modulus R C/c^2 := by
  have h₁ := S.value_estimate hS hR hr hs θ
  have h₂ := T.value_estimate hT hR hr hs θ
  have hC := (abs_nonneg _).trans (hS 1)
  refine ⟨quotient_error hc hC (hS 1) (hT 1) ht h₁ h₂ hm,?_⟩
  refine quotient_derivative hc (by linarith [(abs_le.mp h₂).1]) ?_ ?_
    (S.gradient_estimate hS hR hr hs θ) (T.gradient_estimate hT hR hr hs θ)
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp h₁,abs_le.mp (hS 1)]
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp h₂,abs_le.mp (hT 1)]

end Polygon.Capacity.Expansion
