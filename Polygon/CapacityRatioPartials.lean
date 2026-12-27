import Polygon.CapacityQuotient

/-! Actual partial derivatives of the quotient after cancellation of
the common singular corner factor. -/
noncomputable section
namespace Polygon.Capacity.Expansion
open Real Filter
open scoped Topology

variable {S T : Expansion} {C R c r θ : ℝ}

theorem ratio_partials (hS : ∀ j, |S.coeff j| ≤ C) (hT : ∀ j, |T.coeff j| ≤ C)
    (hR : 0 < R) (hc : 0 < c) (ht : c ≤ T.coeff 1)
    (hr : 0 < r) (hs : r < R/2) (hm : modulus R C * r ≤ c/2)
    (hν : S.ν = T.ν) (hθ : 0 < θ) (hθ' : θ < π/T.ν) :
    HasDerivAt (fun s => S.wave R s θ / T.wave R s θ) (S.ratioGrad T R r θ 0) r ∧
    HasDerivAt (fun s => S.wave R r s / T.wave R r s) (r*S.ratioGrad T R r θ 1) θ := by
  have hh := T.value_estimate hT hR hr hs θ
  have hn : T.value R r θ ≠ 0 := by linarith [(abs_le.mp hh).1]
  constructor
  · have h := (S.value_radial hS hR hr hs θ).div (T.value_radial hT hR hr hs θ) hn
    refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun s => S.value R s θ / T.value R s θ) ?_
    · convert! h using 1
      simp only [ratioGrad,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    filter_upwards [lt_mem_nhds hr] with s hs'
    exact S.wave_quotient T hν hs' hθ hθ' R
  have h := (S.value_angle hS hR hr hs θ).div (T.value_angle hT hR hr hs θ) hn
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun s => S.value R r s / T.value R r s) ?_
  · convert! h using 1
    simp only [ratioGrad,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  filter_upwards [lt_mem_nhds hθ,gt_mem_nhds hθ'] with s h₁ h₂
  exact S.wave_quotient T hν hr h₁ h₂ R

end Polygon.Capacity.Expansion
