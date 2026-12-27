import Polygon.OrbitSpatialCoherentBend

/-! # Exact Fourier formula for the radial packet on its natural scale -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Transfer.Ray Shear.Billiard.Angular
variable {a : Plane → ℂ} {v u ξ : Plane} {t κ : ℝ}

def shifted (v ξ : Plane) (t κ : ℝ) :=
  (-(2*π*t)⁻¹) • (ξ + κ • unitDir v)

def curved (v : Plane) (t κ : ℝ) (a : Plane → ℂ) (u : Plane) :=
  Hexagon.Packet.phase (κ * bend v t u) * a u

def radialIntegral (v ξ : Plane) (t κ : ℝ) (a : Plane → ℂ) :=
  ∫ u, Hexagon.Packet.phase ((inner ℝ ξ (t • u) + κ*‖v + t • u‖)/t^2) * a u

lemma split_frequency (ht : 0 < t) (hu : |t| * ‖u‖ < ‖v‖) (ξ : Plane) (κ : ℝ) :
    (inner ℝ ξ (t • u) + κ*‖v + t • u‖)/t^2 =
      κ*‖v‖/t^2 + (-2*π*inner ℝ u (shifted v ξ t κ) + κ * bend v t u) := by
  rw [radial_split hu,real_inner_smul_right,shifted,real_inner_smul_right,inner_add_right,
    real_inner_smul_right,radialSlope,real_inner_comm ξ u,real_inner_comm (unitDir v) u]
  field_simp
  ring

theorem radial_fourier (ht : 0 < t) (ha : ∀ u, a u ≠ 0 → |t| * ‖u‖ < ‖v‖)
    (ξ : Plane) (κ : ℝ) :
    radialIntegral v ξ t κ a =
    Hexagon.Packet.phase (κ*‖v‖/t^2) * 𝓕 (curved v t κ a) (shifted v ξ t κ) := by
  rw [radialIntegral,Real.fourier_eq',←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : a u = 0
  · simp [curved,hu]
  rw [split_frequency ht (ha u hu),phase_add,phase_add,curved,smul_eq_mul]
  simp only [mul_assoc,Hexagon.Packet.phase]

end Polygon.Transfer.NormalForm.Sectors.Coherent
