import Polygon.OrbitSpatialCoherentRapid
import Polygon.OrbitRouteLiftedPhases

/-! # Reduction to the two propagated factors on a bounded momentum annulus -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open OrbitMark Tail Shear.Billiard.Angular ContinuousLinearMap
variable {G : Profile} {A B : Operators Ambient} {r b D C L h q : ℝ}

def Retained {n : ℕ} [NeZero n] (z : space n) (K : Body) (ρ a t b D : ℝ) (x ξ : Plane) :=
  b/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*D ∧ Transport z K (ρ/2) a t x ξ

def uniformCost (C L D : ℝ) := C + L * (1 + 2*D)^4

lemma uniformCost_nonneg (D : ℝ) (hc : 0 ≤ C) (hl : 0 ≤ L) : 0 ≤ uniformCost C L D :=
  add_nonneg hc (mul_nonneg hl (by positivity))

lemma absorb_annulus {ξ : Plane} {v : ℝ} (hh : 0 < h) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hD : ‖ξ‖ ≤ 2*D) (hv : v ≤ L*h^q) :
    v ≤ uniformCost C L D * h^q * weight ξ := by
  have h₁ : L * (1+‖ξ‖)^4 ≤ uniformCost C L D :=
    le_add_of_nonneg_of_le hc (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hl)
  rw [weight,Real.rpow_neg (by positivity),show (4:ℝ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hv (by positivity)).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h₁ (by positivity))

lemma absorb_fast {ξ : Plane} {v : ℝ} (hh : 0 < h) (hl : 0 ≤ L)
    (hv : v ≤ C*h^q*weight ξ) :
    v ≤ uniformCost C L D * h^q * weight ξ :=
  hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hl (show 0 ≤ (1+2*D)^4 by positivity))) (by positivity)) (weight_nonneg _))

variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {ρ a t : ℝ}

theorem rapid_input (hh : 0 < h) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hi : ∀ x ξ, ‖A (G.scaled h x ξ)‖ ≤ C*h^(q+2)*weight ξ ∨ Retained z K ρ a t b D x (-ξ))
    (ht : ∀ x ξ, ‖x‖ ≤ r → Retained z K ρ a t b D x (-ξ) →
        ‖adjoint B (G.scaled h x ξ)‖ ≤ L*h^(q+2)) :
    Rapid G h q (uniformCost C L D) r A B := by
  intro x ξ hx
  rcases hi x ξ with hi'|hi'
  · exact Or.inl (absorb_fast hh hl hi')
  exact Or.inr (absorb_annulus hh hc hl (by simpa using hi'.2.1) (ht x ξ hx hi'))

theorem rapid_output (hh : 0 < h) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hi : ∀ x ξ, ‖adjoint B (G.scaled h x ξ)‖ ≤ C*h^(q+2)*weight ξ ∨ Retained z K ρ a t b D x ξ)
    (ht : ∀ x ξ, ‖x‖ ≤ r → Retained z K ρ a t b D x ξ →
        ‖A (G.scaled h x ξ)‖ ≤ L*h^(q+2)) :
    Rapid G h q (uniformCost C L D) r A B := by
  intro x ξ hx
  rcases hi x ξ with hi'|hi'
  · exact Or.inr (absorb_fast hh hl hi')
  exact Or.inl (absorb_annulus hh hc hl hi'.2.1 (ht x ξ hx hi'))

end Polygon.Transfer.NormalForm.Sectors.Coherent
