import Polygon.OrbitHexWaveSommerfeldSpatialDensity
import Polygon.OrbitWordParamConeOffProduct
import Polygon.OrbitSpatialLink
import Polygon.OrbitWordParamWindowIntegral

/-! # Frequency integration preserves off-front decay on a short edge -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Set Tail Transfer NormalForm.Cone CornerRate
open Window
variable {δ h t : ℝ} {W : Slab} {C D : Cutoff} {T : Plane → Plane}

namespace Region

lemma waveKernel_majorant {M : ℝ} {x y : Plane}
    (he : ∀ p, C.band.weight p ≠ 0 → ‖W.normalized δ (T x) (T y) h p t‖ ≤ M) :
    ‖waveKernel W C h t δ T x y‖ ≤ (∫ p, |C.chi 3 p|) * M := by
  rw [waveKernel,←integral_smul,←integral_mul_const]
  apply norm_integral_le_of_norm_le ((NormalForm.chi_integrable 2 C).abs.mul_const M)
  filter_upwards with p
  have hv : (2*π*h)⁻¹ • waveDensity W C h t δ T x y p =
      (C.chi 3 p : ℂ) * W.normalized δ (T x) (T y) h p t := by
    rw [waveDensity,Slab.normalized,Complex.real_smul,Complex.ofReal_inv,mul_left_comm]
  rw [hv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases hp : C.band.weight p = 0
  · simp [Cutoff.chi,hp]
  exact mul_le_mul_of_nonneg_left (he p hp) (abs_nonneg _)

lemma waveKernel_rapid (hc : Away C) {U : Bool → Set NormalForm.Cone.Rays}
    (H : W.Rapid U) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ ∈ Ioo (0:ℝ) π, ∀ (T : Plane → Plane) x y,
      (∀ e, physicalRays δ (T x) (T y) e ∈ U e) → ∀ h t : ℝ, 0 < h →
      ‖waveKernel W C h t δ T x y‖ ≤ B * h^j := by
  obtain ⟨ε,hε,hp⟩ := hc
  obtain ⟨B,hB,hb⟩ := H.normalized hε j
  refine ⟨(∫ p, |C.chi 3 p|) * B, mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hB,
    fun δ hδ T x y hu h t hh => ?_⟩
  rw [mul_assoc]
  exact waveKernel_majorant fun p he => hb δ hδ _ _ hu h p t hh ((hp _ he).trans (le_abs_self p))

end Region
end Polygon.Hexagon.Packet.Spectral
