import Polygon.OrbitSpatialCoherentOverlap

/-! # An integrable majorant for both variables of a planar packet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open Tail ContinuousLinearMap
variable {q h M R : ℝ} {A B : Operators Ambient}

def weight (ξ : Plane) := (1 + ‖ξ‖)^(-(4:ℝ))

lemma weight_int : Integrable weight := by
  unfold weight
  apply integrable_one_add_norm
  norm_num [Plane]

lemma weight_nonneg (ξ : Plane) : 0 ≤ weight ξ := by
  unfold weight
  positivity

def box (R : ℝ) (x : Plane) := (Metric.closedBall (0:Plane) R).indicator (fun _ => (1:ℝ)) x

lemma box_int (R : ℝ) : Integrable (box R) := by
  exact (integrableOn_const (isCompact_closedBall (0:Plane) R).measure_lt_top.ne).integrable_indicator
    Metric.isClosed_closedBall.measurableSet

def packetCost (R M : ℝ) := M * (∫ x, box R x) * ∫ ξ, weight ξ

lemma cost_nonneg (R : ℝ) (hM : 0 ≤ M) : 0 ≤ packetCost R M := by
  have he (x : Plane) : 0 ≤ box R x := indicator_nonneg (fun _ _ => zero_le_one) _
  exact mul_nonneg (mul_nonneg hM (integral_nonneg he)) (integral_nonneg weight_nonneg)

theorem overlap_of_box (G : Profile)
    (h₁ : ∀ x ξ, R < ‖x‖ →
      ‖A (G.scaled h x ξ)‖ * ‖adjoint B (G.scaled h x ξ)‖ = 0)
    (h₂ : ∀ x ξ, ‖x‖ ≤ R →
      ‖A (G.scaled h x ξ)‖ * ‖adjoint B (G.scaled h x ξ)‖ ≤
        M * h^(q+2) * weight ξ) :
    Overlap h q (packetCost R M) A B := by
  let k (x ξ : Plane) := M * box R x * weight ξ
  have hk (x : Plane) : (∫ ξ, k x ξ) = M * box R x * ∫ ξ, weight ξ := integral_const_mul _ _
  refine ⟨G,k,fun _ => weight_int.const_mul _,?_,?_,?_⟩
  · simp_rw [hk]
    exact ((box_int R).const_mul M).mul_const _
  · simp_rw [hk]
    rw [integral_mul_const,integral_const_mul,packetCost]
  intro x ξ
  by_cases hx : ‖x‖ ≤ R
  · simpa [k,box,Metric.mem_closedBall,hx,mul_assoc,mul_left_comm,mul_comm] using h₂ x ξ hx
  rw [h₁ _ _ (lt_of_not_ge hx)]
  simp [k,box,Metric.mem_closedBall,hx]

end Polygon.Transfer.NormalForm.Sectors.Coherent
