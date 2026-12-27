import Polygon.OrbitWordParamConeAngularBound
import Polygon.OrbitWordParamConeExchange
import Polygon.OrbitWordParamConeGateSum
import Polygon.OrbitHexWaveSommerfeldUnique

/-! # Integral weight of the diffracted continuum in the direct-image representation -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}


def weight (ω ψ u : ℝ) :=
  (-2/ω) * angular (0+(π/ω)*u) (π/ω*π) (π*ψ/ω)

def length (r s u : ℝ) := √(r^2+s^2+2*r*s*cosh u)

lemma length_cont (r s : ℝ) : Continuous (length r s) := by unfold length; fun_prop

lemma length_sq (hr : 0 < r) (hs : 0 < s) (u : ℝ) :
    length r s u ^ 2 = r^2+s^2+2*r*s*cosh u := by
  exact sq_sqrt (by have := cosh_pos u; positivity)

lemma length_ge (hr : 0 < r) (hs : 0 < s) (u : ℝ) : r+s ≤ length r s u := by
  have h := mul_le_mul_of_nonneg_left (one_le_cosh u) (by positivity : 0 ≤ 2*r*s)
  nlinarith [length_sq hr hs u,show 0 ≤ length r s u from sqrt_nonneg _]

lemma weight_meas (ω ψ : ℝ) : Measurable (weight ω ψ) :=
  measurable_const.mul (angular_meas _ _ _ _)

lemma mass (hω : ω ∈ Ioc (0:ℝ) π) (ψ : ℝ) :
    IntegrableOn (weight ω ψ) (Ioi (0:ℝ)) ∧
      (∫ u in Ioi (0:ℝ), |weight ω ψ u|) ≤ (2/ω)*(4*π) := by
  have hk := (one_le_div hω.1).mpr hω.2
  obtain ⟨f,hi,hf,he⟩ := sine_majorant hk (π/ω*π+π*ψ/ω)
  obtain ⟨g,hj,hg,hd⟩ := sine_majorant hk (π/ω*π-π*ψ/ω)
  have hI : IntegrableOn (fun u => (2/ω)*((f u+g u)/2)) (Ioi (0:ℝ)) :=
    ((hi.add hj).div_const 2).const_mul _
  have hp : 0 ≤ 2/ω := div_nonneg (by norm_num) hω.1.le
  have hm : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), |weight ω ψ u| ≤ (2/ω)*((f u+g u)/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [weight,abs_mul,neg_div,abs_neg,abs_of_nonneg hp]
    apply mul_le_mul_of_nonneg_left _ hp
    rw [angular,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (he _ hu) (hd _ hu))) (by norm_num)
  have h : IntegrableOn (weight ω ψ) (Ioi (0:ℝ)) :=
    hI.mono' (weight_meas ω ψ).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hm)
  refine ⟨h,(integral_mono_ae h.abs hI hm).trans ?_⟩
  rw [integral_const_mul,integral_div,integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (by linarith) hp

end Polygon.CornerRate.Sector.Radial
