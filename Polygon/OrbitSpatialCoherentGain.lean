import Polygon.OrbitSpatialCoherentEnvelope
import Polygon.OrbitSpatialCoherentBox

/-! # An arbitrary power of h together with an integrable frequency tail -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail
variable {γ M b h q : ℝ} {d : ℕ} {ξ η : Plane} {a : Plane → ℂ}

lemma sufficient_order (hg : 0 < γ) (b q : ℝ) :
    ∃ d : ℕ, 4 ≤ d ∧ q ≤ γ*d+b := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((q-b)/γ)
  rw [div_lt_iff₀ hg] at hd
  refine ⟨d+4,Nat.le_add_left _ _,?_⟩
  push_cast
  linarith

theorem Envelope.gain (hh : 0 < h) (hu : h ≤ 1) (hm : 0 ≤ M)
    (hk : 4 ≤ d) (hd : q ≤ γ*d+b)
    (he : 1 + ‖ξ‖ ≤ h^γ * ‖η‖) (ha : Envelope a d (M*h^b)) :
    ‖𝓕 a η‖ ≤ jetLoss d * M * h^q * weight ξ := by
  rw [weight,Real.rpow_neg (by positivity),show (4:ℝ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have hl : (1+‖ξ‖)^4 ≤ (h^γ * ‖η‖)^d :=
    (pow_le_pow_right₀ (by simp : 1 ≤ 1+‖ξ‖) hk).trans (pow_le_pow_left₀ (by positivity) he d)
  calc
    _ ≤ (h^γ * ‖η‖)^d * ‖𝓕 a η‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ ≤ (h^γ)^d * (jetLoss d * (M*h^b)) := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha.decay η) (by positivity)
    _ = jetLoss d * M * h^(γ*d+b) := by
      rw [Real.rpow_add hh,Real.rpow_mul_natCast hh.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu hd)
      (by unfold jetLoss; positivity)

end Polygon.Transfer.NormalForm.Sectors.Coherent
