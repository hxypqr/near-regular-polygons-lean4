import Polygon.OrbitWordParamConeJetPacketAverage

/-! # Finite seminorms for noncompact terminal packets

Only values are constrained outside the growing disk. The derivative
bounds inside it may be uniform over the whole disk. -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


structure PacketJets (a : Plane → ℂ) (m : ℕ) (h : ℝ) (d k : ℕ) (M : ℝ) : Prop where
  measurable : AEStronglyMeasurable a volume
  tail : ∀ u, (1+‖u‖)^(k+4)*‖a u‖ ≤ M
  smooth : ∀ u, ‖u‖ ≤ 2 * packetRadius m h → ContDiffAt ℝ ∞ a u
  bound : ∀ j ≤ d, ∀ u, ‖u‖ ≤ 2 * packetRadius m h → ‖iteratedFDeriv ℝ j a u‖ ≤ M

lemma le_weight_iff {A : ℝ} (y : Plane) :
    A ≤ M * weight y ↔ (1+‖y‖)^4 * A ≤ M := by
  rw [weight,Real.rpow_neg (by positivity),show (4:ℝ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm A]

lemma PacketJets.integrable (H : PacketJets a m h d k M) : Integrable a := by
  refine (weight_int.const_mul M).mono' H.measurable ?_
  filter_upwards with y
  rw [le_weight_iff]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (show 1 ≤ 1+‖y‖ by simp) (Nat.le_add_left 4 k)) (norm_nonneg _)).trans (H.tail y)

lemma PacketJets.near (H : PacketJets a m h d k M)
    (hh : 0 < h) (hu : h ≤ 1) (hy : ‖y‖ ≤ packetRadius m h) :
    LocalJets (fun u => a (y+u)) d M := by
  have he (u : Plane) (hx : u ∈ disk) : ‖y+u‖ ≤ 2 * packetRadius m h := by
    have hh' : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add hy (hh'.trans (packetRadius_ge m hh hu)))
  refine ⟨fun u hx => (H.smooth _ (he u hx)).comp u
    (f:=fun v => y+v) (contDiffAt_const.add contDiffAt_id),fun j hj u hx => ?_⟩
  rw [iteratedFDeriv_comp_add_left]
  exact H.bound j hj _ (he u hx)

lemma PacketJets.far (H : PacketJets a m h d k M)
    (hh : 0 < h) (hy : packetRadius m h ≤ ‖y‖) (u : Plane) (hu : u ∈ disk) :
    ‖a (y+u)‖ ≤ 16*M*h^(reserve m*k) * weight y := by
  have hx : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  have hl : ‖y‖ ≤ 1+‖y+u‖ := by
    linarith [norm_sub_le (y+u) u,show ‖y+u-u‖ = ‖y‖ by simp]
  have h₁ : (1+‖y‖)^4 ≤ 16*(1+‖y+u‖)^4 := by
    rw [show (16:ℝ) = 2^4 by norm_num, ←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (y+u)]) _
  have h₂ : (h^(reserve m*k))⁻¹ ≤ (1+‖y+u‖)^k := by
    rw [Real.rpow_mul_natCast hh.le,← inv_pow]
    exact pow_le_pow_left₀ (show 0 ≤ (h^reserve m)⁻¹ by positivity) (hy.trans hl) _
  rw [le_weight_iff,←div_inv_eq_mul (16*M) (h^(reserve m*k)),le_div_iff₀ (by positivity)]
  calc
    _ ≤ 16*(1+‖y+u‖)^4 * ‖a (y+u)‖ * (1+‖y+u‖)^k := by gcongr
    _ = 16*((1+‖y+u‖)^(k+4)*‖a (y+u)‖) := by rw [pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.tail _) (by norm_num)

end Polygon.Transfer.NormalForm.Sectors.Coherent
