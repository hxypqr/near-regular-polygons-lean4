import Polygon.OrbitSpatialCoherentDecay
import Polygon.OrbitSpatialCoherentCenter

/-! # It suffices to test the gradient on the nonzero spatial amplitude -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail Shear.Billiard.Angular
variable {r R c : ℝ}

lemma center_small (m : ℕ) (hc : 0 < c) (hr : 0 < r) (hR : 0 < R) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 2*R*√h/r ≤ c/2 * h^angleExponent m := by
  filter_upwards [clearance m (r:=128*c*r/R) (by positivity)] with h ht
  rw [div_le_iff₀ hr]
  calc
    _ ≤ 2*R*(128*c*r/R*h^angleExponent m/512) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by field_simp; ring

theorem gradient_center (m : ℕ) (hc : 0 < c) (hr : 0 < r) (hR : 0 < R) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ξ q p : Plane, ∀ κ : ℝ, |κ| ≤ R →
      r ≤ ‖x-q‖ → p ≠ q → dist p x ≤ √h →
      c * h^angleExponent m * (1+‖ξ‖) ≤
        ‖fderiv ℝ (Shear.Billiard.Angular.phase x ξ q κ) p‖ →
      c/2 * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir (x-q)‖ := by
  filter_upwards [center_small m hc hr hR,self_mem_nhdsWithin] with h ht hh x ξ q p κ hk hx hp hu hb
  change 0 < h at hh
  rw [phase_norm hp] at hb
  have hw : ‖(p-q)-(x-q)‖ ≤ √h := by rwa [sub_sub_sub_cancel_right,←dist_eq_norm]
  have he := center_cost hr hx hk (sub_ne_zero.mpr hp) hw ξ
  have h₁ : 0 ≤ c*h^angleExponent m * ‖ξ‖ := by positivity
  linarith

end Polygon.Transfer.NormalForm.Sectors.Coherent
