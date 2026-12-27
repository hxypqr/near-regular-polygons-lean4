import Polygon.OrbitSpatialCoherentReserve
import Polygon.OrbitSpatialCoherentRadial
import Polygon.OrbitSpatialCoherentGain

/-! # Finite spatial jets suffice for nonstationary radial integrals -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail Shear.Billiard.Angular
variable {v ξ : Plane} {h κ c M b q : ℝ} {m : ℕ} {a : Plane → ℂ}

lemma shifted_large (hh : 0 < h)
    (hs : 2*π*√h ≤ h^reserve m * (c * h^angleExponent m))
    (hv : c * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir v‖) :
    1 + ‖ξ‖ ≤ h^reserve m * ‖shifted v ξ (√h) κ‖ := by
  have ht : 0 < 2*π*√h := by positivity
  rw [shifted,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr ht),
    ←div_eq_inv_mul,←mul_div_assoc,le_div_iff₀ ht,mul_comm (1+‖ξ‖)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+‖ξ‖)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem radial_gain (m : ℕ) (hc : 0 < c) (b q : ℝ) :
    ∃ d : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (v ξ : Plane) (κ M : ℝ) (a : Plane → ℂ),
    0 ≤ M → (∀ u, a u ≠ 0 → √h * ‖u‖ < ‖v‖) →
    c * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir v‖ →
    Envelope (curved v (√h) κ a) d (M*h^b) →
    ‖radialIntegral v ξ (√h) κ a‖ ≤ jetLoss d * M * h^q * weight ξ := by
  obtain ⟨d,hk,hd⟩ := sufficient_order (reserve_pos m) b q
  refine ⟨d,?_⟩
  filter_upwards [reserve_small m hc,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with h hs hh hu
  change 0 < h at hh
  change h < 1 at hu
  intro v ξ κ M a hm ha hv he
  rw [radial_fourier (Real.sqrt_pos.mpr hh)
    (by simpa only [abs_of_nonneg (Real.sqrt_nonneg h)] using ha),norm_mul,norm_phase,one_mul]
  exact he.gain hh hu.le hm hk hd (shifted_large hh hs hv)

end Polygon.Transfer.NormalForm.Sectors.Coherent
