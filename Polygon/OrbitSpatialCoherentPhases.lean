import Polygon.OrbitSpatialCoherentNorm
import Polygon.OrbitRoutePacketPhase

/-! # Phase gradients on the supports of actual normalized moving packets -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open OrbitMark Transfer.Ray Shear.Billiard Shear.Billiard.Angular

variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i : Fin n} {u : FilterMask}
    {U : Set Plane} {r t : ℝ}

theorem Profile.initial_or_terminal (G : Profile)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (m : ℕ) (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ x ξ : Plane,
      ∀ᵐ p ∂volume, (G.dilate hh).scaled h x ξ p ≠ 0 →
        Alternative z K i r (h^angleExponent m) t u U →
        p ∈ U → p ≠ point (i+1) z → u.f p ≠ 1 →
        Departure z K x (unitDir ξ) → ∀ κ : ℝ, 0 < κ →
        (κ*h^angleExponent m/128 <
          ‖fderiv ℝ (Shear.Billiard.Angular.phase x ξ (point (i+1) z) (-κ)) p‖ ∧
          ‖ξ‖ - κ ≤ ‖fderiv ℝ (Shear.Billiard.Angular.phase x ξ (point (i+1) z) (-κ)) p‖) ∨
        (κ/2 < ‖ξ‖ ∧ Transmits z K r (h^angleExponent m) t x ξ) := by
  filter_upwards [G.localization m hr hg] with h he hh x ξ
  filter_upwards [he hh x ξ] with p hp hn H h₁ h₂ h₃ hd κ hk
  exact H.phases h₁ h₂ h₃ (hp hn) hd hk

end Polygon.Transfer.NormalForm.Sectors.Coherent

