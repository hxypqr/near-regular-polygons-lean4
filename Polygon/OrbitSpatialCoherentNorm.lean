import Polygon.OrbitSpatialCoherentScale
import Polygon.OrbitSpatialCoherentDilate

/-! # Supports and norms of the modulated packets at angular resolution -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open scoped ContDiff
namespace Profile
variable (G : Profile) {h : ℝ} (x ξ : Plane)

theorem norm_packet : ‖G.packet x ξ‖ = 1 := by
  have hs : ⟪G.packet x ξ,G.packet x ξ⟫_ℂ = 1 := by
    rw [L2.inner_def]
    calc
      _ = ∫ z, (↑(‖G.g (z-x)‖^2) : ℂ) := by
        apply integral_congr_ae
        filter_upwards [(G.wave_mem x ξ).coeFn_toLp] with z hz
        rw [packet,hz,inner_self_eq_norm_sq_to_K]
        simp [wave]
      _ = 1 := by
        rw [integral_complex_ofReal,integral_sub_right_eq_self (fun z => ‖G.g z‖^2),
          G.mass,Complex.ofReal_one]
  have ht := congrArg norm hs
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,norm_one] at ht
  nlinarith [norm_nonneg (G.packet x ξ)]

theorem wave_local (hh : 0 < h) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    {z : Plane} (hz : (G.dilate hh).wave x ξ z ≠ 0) : dist z x < √h := by
  rw [dist_eq_norm]
  exact G.dilate_support hh hg (fun he => hz (by simp [wave,he]))

theorem localization (m : ℕ) {r : ℝ} (hr : 0 < r)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ x ξ : Plane,
    ∀ᵐ z ∂volume, (G.dilate hh).scaled h x ξ z ≠ 0 →
      dist z x ≤ r*h^(angleExponent m)/512 := by
  filter_upwards [clearance m hr] with h hc hh x ξ
  filter_upwards [((G.dilate hh).wave_mem x ((2*π*h)⁻¹ • ξ)).coeFn_toLp] with z hz
  rw [scaled,packet,hz]
  exact fun h' => (G.wave_local _ _ hh hg h').le.trans hc

end Profile
end Polygon.Transfer.NormalForm.Sectors.Coherent
