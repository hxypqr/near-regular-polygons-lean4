import Polygon.OrbitSpatialCoherentPacket

/-! # Bound the product by the overlap of its incoming and outgoing coherent packets -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open Tail ContinuousLinearMap
namespace Profile
variable (G : Profile) (A B : Operators Ambient)
    {k : Plane → Plane → ℝ}

theorem pair_bound
    (hk : ∀ x, Integrable (k x)) (hm : Integrable (fun x => ∫ ξ, k x ξ))
    (hp : ∀ x ξ, ‖A (G.packet x ξ)‖ * ‖adjoint B (G.packet x ξ)‖ ≤ k x ξ)
    (u v : Ambient) :
    ‖⟪u,(A*B) v⟫_ℂ‖ ≤ (∫ x, ∫ ξ, k x ξ) * (‖u‖ * ‖v‖) := by
  change ‖⟪u,A (B v)⟫_ℂ‖ ≤ _
  rw [← adjoint_inner_left,← G.resolve_packets (adjoint A u) (B v),← integral_mul_const]
  apply norm_integral_le_of_norm_le (hm.mul_const _)
  filter_upwards with x
  change ‖∫ ξ, _‖ ≤ (∫ ξ, k x ξ) * _
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hk x).mul_const _)
  filter_upwards with ξ
  rw [RCLike.inner_apply,norm_mul,RCLike.norm_conj,adjoint_inner_right,← adjoint_inner_left]
  refine (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _)
    (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hp x ξ) (by positivity : 0 ≤ ‖u‖*‖v‖))
  ring

theorem norm_product
    (hk : ∀ x, Integrable (k x)) (hm : Integrable (fun x => ∫ ξ, k x ξ))
    (hp : ∀ x ξ, ‖A (G.packet x ξ)‖ * ‖adjoint B (G.packet x ξ)‖ ≤ k x ξ) :
    ‖A*B‖ ≤ ∫ x, ∫ ξ, k x ξ := by
  have h₀ : 0 ≤ ∫ x, ∫ ξ, k x ξ :=
    integral_nonneg fun x => integral_nonneg fun ξ =>
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hp x ξ)
  apply opNorm_le_bound _ h₀
  intro v
  have hb := G.pair_bound A B hk hm hp ((A*B) v) v
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hb
  rcases (norm_nonneg ((A*B) v)).eq_or_lt with h|h
  · exact h.symm.le.trans (mul_nonneg h₀ (norm_nonneg _))
  apply le_of_mul_le_mul_left _ h
  exact (le_trans (le_of_eq (pow_two _).symm) hb).trans (le_of_eq (by ring))

end Profile
end Polygon.Transfer.NormalForm.Sectors.Coherent
