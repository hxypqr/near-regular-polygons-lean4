import Polygon.OrbitSpatialCoherent

/-! # Identify the L² analysis for a translated cutoff with the actual Fourier integral -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open SchwartzMap
open scoped ContDiff RealInnerProductSpace

theorem pointwise (v : Ambient) (hv : Integrable (fun x => v x)) :
    ∀ᵐ ξ ∂volume, (𝓕 v) ξ = 𝓕 (fun x => v x) ξ := by
  have hc : Continuous (𝓕 (fun x => v x)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hv
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hk
  let ψ : 𝓢(Plane,ℂ) := (hk.comp_left (g:=Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have he := congrArg (fun F : 𝓢'(Plane,ℂ) => F ψ) (Lp.fourier_toTemperedDistribution_eq v)
  change 𝓕 (Lp.toTemperedDistribution v) ψ = Lp.toTemperedDistribution (𝓕 v) ψ at he
  rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply,SchwartzMap.fourier_coe] at he
  simp_rw [Complex.real_smul]
  change (∫ x, ψ x • (𝓕 v) x) = ∫ x, ψ x • 𝓕 (fun y => v y) x
  rw [← he]
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ Plane)
    Real.continuous_fourierChar continuous_inner (ψ.integrable (μ:=volume)) hv

end Polygon.Transfer.NormalForm.Sectors.Coherent

