import Polygon.OrbitWordParamConeAngularBound

/-! # Uniform bound of the Gaussian-tested absolute diffracted wave -/

noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory Hexagon.Packet
variable {a u k r s ω : ℝ}

lemma weighted_abs (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hω : 0 < ω)
    (hk : 1 ≤ π/ω) (ψ : ℝ) :
    (∫ t in Ioi (0:ℝ), |testing a (r+s+t)*emitted ω ψ r s t|) ≤
      exp (-((r^2+s^2)/(4*a))) / (2*a*ω*π) * (4*π) := by
  let u := r*s/(2*a)
  let f := Front.angularFactor (π/ω*π) (π*ψ/ω) (π/ω)⁻¹
  let c := -2 / (4*π^2*(ω/π)*√2) / √(r*s) / (4*a*√(π*a))
  have hu : 0 < u := by unfold u;positivity
  have hc : 0 ≤ -c := by unfold c;rw [neg_div,neg_div,neg_div,neg_neg];positivity
  let F := average (fun q => |f q|)
  have he (t : ℝ) : testing a (r+s+t) * emitted ω ψ r s t = c * rayLaplace a r s (average f) t := by
    rw [testing,emitted_eq,rayLaplace]
    unfold c f
    ring
  have hf := angular_abs hu hk (π/ω*π) (π*ψ/ω)

  have h₁ : IntegrableOn (rayLaplace a r s F) (Ioi (0:ℝ)) :=
    offset_integrable ha hr hs F hf.1
  have h₂ : (∫ t in Ioi (0:ℝ), |testing a (r+s+t)*emitted ω ψ r s t|) ≤
      ∫ t in Ioi (0:ℝ), (-c) * rayLaplace a r s F t := by
    refine integral_mono_ae (emitted_integrable ha hr hs hω ψ).abs (h₁.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [he,abs_mul,abs_of_nonpos (neg_nonneg.mp hc),rayLaplace,rayLaplace,abs_mul,
      abs_of_pos (show 0 < (r+s+t)*exp (-((r+s+t)^2/(4*a))) by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (average_abs_le f _) (by positivity)) hc
  refine h₂.trans ?_
  rw [integral_const_mul,offset_laplace ha hr hs]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf.2 (by positivity)) hc).trans (le_of_eq ?_)
  have h₀ := constants ha hr hs hω (4*π)
  unfold c u
  rw [neg_mul,h₀,neg_mul,neg_neg]

lemma diffractive_bound (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hω : 0 < ω)
    (hk : 1 ≤ π/ω) (ψ : ℝ) :
    (∫ t in Ioi (0:ℝ), |testing a t * diffractiveWave ω ψ r s t|) ≤ 2/(a*ω) := by
  have hD := add_pos hr hs
  let f := fun t => |testing a t * emitted ω ψ r s (t-(r+s))|
  have he (t) : |testing a t * diffractiveWave ω ψ r s t| = (Ioi (r+s)).indicator f t := by
    by_cases ht : r+s < t <;> simp [diffractiveWave,launch,f,ht]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hD.le),
    (shift _ _).1]
  simp only [f,add_sub_cancel_left]
  refine (weighted_abs ha hr hs hω hk ψ).trans ?_
  calc
    _ ≤ 1 / (2*a*ω*π) * (4*π) := by
      gcongr
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    _ = _ := by field_simp;ring

end Polygon.CornerRate.Angle.Sommerfeld
