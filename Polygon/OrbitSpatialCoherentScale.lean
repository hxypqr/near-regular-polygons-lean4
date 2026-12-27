import Polygon.OrbitSpatialCoherentProduct

/-! # Semiclassical normalization and the two powers lost in resolving a packet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open Tail ContinuousLinearMap

namespace Profile
variable (G : Profile) (A B : Operators Ambient)

def scaled (h : ℝ) (x ξ : Plane) := G.packet x ((2*π*h)⁻¹ • ξ)

theorem scaled_bound {h M : ℝ} (hh : 0 < h)
    {k : Plane → Plane → ℝ} (hk : ∀ x, Integrable (k x))
    (hm : Integrable (fun x => ∫ ξ, k x ξ))
    (hp : ∀ x ξ, ‖A (G.scaled h x ξ)‖ * ‖adjoint B (G.scaled h x ξ)‖ ≤ M * k x ξ) :
    ‖A*B‖ ≤ M * (2*π*h)⁻¹^2 * (∫ x, ∫ ξ, k x ξ) := by
  let a := 2*π*h
  have ha : 0 < a := by unfold a; positivity
  let K := fun (x ξ : Plane) => M * k x (a • ξ)
  have he (x : Plane) : (∫ ξ, K x ξ) = M*a⁻¹^2 * (∫ ξ, k x ξ) := by
    unfold K
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume _ a (hR:=ha.le)]
    simp only [Plane,finrank_euclideanSpace, Fintype.card_fin,smul_eq_mul,inv_pow,mul_assoc]
  have hi (x : Plane) : Integrable (K x) :=
    ((integrable_comp_smul_iff volume (k x) ha.ne').mpr (hk x)).const_mul M
  have hj : Integrable (fun x => ∫ ξ, K x ξ) := by
    simp_rw [he]
    exact hm.const_mul _
  have hb (x ξ : Plane) : ‖A (G.packet x ξ)‖ * ‖adjoint B (G.packet x ξ)‖ ≤ K x ξ := by
    simpa only [scaled,K,← show a = 2*π*h from rfl,inv_smul_smul₀ ha.ne'] using hp x (a • ξ)
  have hr := G.norm_product A B hi hj hb
  simp_rw [he,integral_const_mul] at hr
  exact hr

end Profile
end Polygon.Transfer.NormalForm.Sectors.Coherent
