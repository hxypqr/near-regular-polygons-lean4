import Polygon.CapacityMajorants

/-! Term-by-term differentiation for the normalized sector expansion
on the punctured half-sector. -/
noncomputable section
namespace Polygon.Capacity.Expansion
open Real Bessel Set

variable (S : Expansion) {C x : ℝ}

theorem mode_sum (hc : ∀ j, |S.coeff j| ≤ C)
    (hx : 0 < x) (hx' : x ≤ 1/2) (t : ℝ) :
    Summable (fun n => S.mode n x t) :=
  Summable.of_norm_bounded (envelope_summable.mul_left (x*(2*C)))
    (fun n => S.mode_bound hc n hx hx' t)

theorem dx (hc : ∀ j, |S.coeff j| ≤ C)
    (hx : 0 < x) (hx' : x < 1/2) (t : ℝ) :
    HasDerivAt (fun r => S.G r t) (S.radialPart x t) x := by
  have h₁ := ((derivative S.low (S.z_nonneg x) (S.z_small hx hx'.le)).1.comp x
    (S.dz x)).const_mul (S.coeff 1)
  have h₂ := hasDerivAt_tsum_of_isPreconnected (g := fun n r => S.mode n r t)
    (g' := fun n r => S.radial n r t) (t := Ioo 0 (1/2:ℝ))
    (envelope_summable.mul_left (C*(8+2*bound))) isOpen_Ioo isPreconnected_Ioo
    (fun n r hr => S.d_radial n hr.1 hr.2.le t)
    (fun n r hr => S.radial_bound hc n hr.1 hr.2.le t) (show x ∈ Ioo 0 (1/2:ℝ) from ⟨hx,hx'⟩)
    (S.mode_sum hc hx hx'.le t) (show x ∈ Ioo 0 (1/2:ℝ) from ⟨hx,hx'⟩)
  exact h₁.add h₂

theorem dt (hc : ∀ j, |S.coeff j| ≤ C)
    (hx : 0 < x) (hx' : x ≤ 1/2) (t : ℝ) :
    HasDerivAt (S.G x) (x/S.ν * S.transverse x t) t := by
  have hν := S.low
  have h₂ := hasDerivAt_tsum (g := fun n => S.mode n x)
    (g' := fun n u => x/S.ν*S.angularPart n x u)
    ((envelope_summable.mul_left (C*8)).mul_left (x/S.ν))
    (fun n u => S.d_angular n hx u)
    (fun n u => by
      rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ x/S.ν)]
      exact mul_le_mul_of_nonneg_left (S.transverse_bound hc n hx hx' u) (by positivity))
    (S.mode_sum hc hx hx' t) t
  rw [tsum_mul_left] at h₂
  exact h₂.const_add _

end Polygon.Capacity.Expansion
