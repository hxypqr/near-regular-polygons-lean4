import Polygon.OrbitSpatialCoherentBox
import Polygon.OrbitSpatialCoherentNorm

/-! # A single rapid side suffices at each point of phase space -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail ContinuousLinearMap
variable {q h M R L : ℝ} {A B : Operators Ambient} {G : Profile}

def Rapid (G : Profile) (h q M R : ℝ) (A B : Operators Ambient) :=
  ∀ x ξ, ‖x‖ ≤ R →
    ‖A (G.scaled h x ξ)‖ ≤ M * h^(q+2) * weight ξ ∨
    ‖adjoint B (G.scaled h x ξ)‖ ≤ M * h^(q+2) * weight ξ

set_option maxHeartbeats 550000 in
theorem Rapid.overlap (H : Rapid G h q M R A B)
    (ha : ‖A‖ ≤ L) (hb : ‖B‖ ≤ L)
    (hf : ∀ x ξ, R < ‖x‖ →
      A (G.scaled h x ξ) = 0 ∨ adjoint B (G.scaled h x ξ) = 0) :
    Overlap h q (packetCost R (L*M)) A B := by
  refine overlap_of_box (A:=A) (B:=B) G ?_ ?_
  · intro x ξ hx
    rcases hf x ξ hx with h₁|h₂
    · exact mul_eq_zero.mpr (.inl (norm_eq_zero.mpr h₁))
    exact mul_eq_zero.mpr (.inr (norm_eq_zero.mpr h₂))
  intro x ξ hx
  have h₁ := A.le_opNorm (G.scaled h x ξ)
  have h₂ := (adjoint B).le_opNorm (G.scaled h x ξ)
  simp only [Profile.scaled,Profile.norm_packet,mul_one,adjoint.norm_map] at h₁ h₂
  rcases H x ξ hx with hA|hB
  · exact (mul_le_mul_of_nonneg_left (h₂.trans hb) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hA ((norm_nonneg _).trans hb)).trans (le_of_eq (by ring)))
  exact (mul_le_mul_of_nonneg_right (h₁.trans ha) (norm_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hB ((norm_nonneg _).trans ha)).trans (le_of_eq (by ring)))

end Polygon.Transfer.NormalForm.Sectors.Coherent
