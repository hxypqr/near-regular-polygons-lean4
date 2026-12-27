import Polygon.OrbitSpatialCoherentScale
import Polygon.OrbitSpatialAngularAdjacent

/-! # A scale-explicit sufficient estimate for one off-direction product -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open Tail ContinuousLinearMap
variable {q h M : ℝ} {A B : Operators Ambient}

def Overlap (h q M : ℝ) (A B : Operators Ambient) :=
  ∃ (G : Profile) (k : Plane → Plane → ℝ),
    (∀ x, Integrable (k x)) ∧ Integrable (fun x => ∫ ξ, k x ξ) ∧
    (∫ x, ∫ ξ, k x ξ) ≤ M ∧
    ∀ x ξ, ‖A (G.scaled h x ξ)‖ * ‖adjoint B (G.scaled h x ξ)‖ ≤ h^(q+2) * k x ξ

theorem Overlap.product (H : Overlap h q M A B) (hh : 0 < h) :
    ‖A*B‖ ≤ (2*π)⁻¹^2 * M * h^q := by
  obtain ⟨G,k,hk,hm,hb,hp⟩ := H
  refine (G.scaled_bound A B hh hk hm hp).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity :
      0 ≤ h^(q+2) * (2*π*h)⁻¹^2)).trans (le_of_eq ?_))
  rw [Real.rpow_add hh,Real.rpow_two]
  field_simp

variable {m : ℕ} (D T U V : Fin (m+4) → Operators Ambient)

def Unmatched (h q M : ℝ) :=
  ∀ i, Overlap h q M (D i * (1-V i)) (T i * D (i+1)) ∧
    Overlap h q M (D i * V i * T i) ((1-U (i+1)) * D (i+1))

theorem Unmatched.adjacent (H : Unmatched D T U V h q M) (hh : 0 < h) :
    Angular.Adjacent D T U V ((2*π)⁻¹^2 * M * h^q) := by
  intro i
  obtain ⟨ha,hb⟩ := H i
  simpa only [mul_assoc] using And.intro (ha.product hh) (hb.product hh)

end Polygon.Transfer.NormalForm.Sectors.Coherent

