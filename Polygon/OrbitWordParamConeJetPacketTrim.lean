import Polygon.OrbitWordParamConeJetPacketTerminal
import Polygon.OrbitHexWaveSommerfeldMovingCarrier

/-! # Hard spatial truncation beyond the region where jets are required -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


def trimmed (a : Plane → ℂ) (m : ℕ) (h : ℝ) :=
  (closedBall (0:Plane) (3*packetRadius m h)).indicator a

lemma trim_support (a : Plane → ℂ) (m : ℕ) (h : ℝ) :
    tsupport (trimmed a m h) ⊆ closedBall 0 (3*packetRadius m h) ∩ tsupport a := by
  refine closure_minimal ?_ (isClosed_closedBall.inter (isClosed_tsupport a))
  intro u hu
  change (closedBall (0:Plane) (3*packetRadius m h)).indicator a u ≠ 0 at hu
  by_cases hx : u ∈ closedBall (0:Plane) (3*packetRadius m h)
  · rw [indicator_of_mem hx] at hu
    exact ⟨hx,subset_tsupport _ hu⟩
  exact False.elim (hu (indicator_of_notMem hx _))

lemma PacketJets.trim (ha : PacketJets a m h d k M) (hh : 0 < h) :
    PacketJets (trimmed a m h) m h d k M := by
  have he (u : Plane) (hu : ‖u‖ ≤ 2*packetRadius m h) :
      trimmed a m h =ᶠ[𝓝 u] a := by
    have hr : 0 < packetRadius m h := by unfold packetRadius;positivity
    have hx : u ∈ ball (0:Plane) (3*packetRadius m h) :=
      mem_ball_zero_iff.mpr (by linarith)
    filter_upwards [isOpen_ball.mem_nhds hx] with v hv
    exact indicator_of_mem (ball_subset_closedBall hv) _
  refine ⟨ha.measurable.indicator measurableSet_closedBall,fun u => ?_,
    fun u hu => (ha.smooth _ hu).congr_of_eventuallyEq (he u hu),fun j hj u hu => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self (s:=closedBall (0:Plane) (3*packetRadius m h)) a u)
      (by positivity)).trans (ha.tail u)
  rw [((he u hu).iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  exact ha.bound j hj u hu

lemma PacketJets.trim_loss (ha : PacketJets a m h d k M)
    (hm : 0 ≤ M) (hh : 0 < h) (hu : h ≤ 1) (hq : q ≤ reserve m*k) (u : Plane) :
    ‖a u - trimmed a m h u‖ ≤ M*h^q * weight u := by
  by_cases hx : u ∈ closedBall (0:Plane) (3*packetRadius m h)
  · rw [trimmed,indicator_of_mem hx,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (weight_nonneg _)
  have h₁ : packetRadius m h ≤ 1+‖u‖ := by
    have := packetRadius_ge m hh hu
    rw [mem_closedBall_zero_iff] at hx
    linarith
  have h₂ : (h^(reserve m*k))⁻¹ ≤ (1+‖u‖)^k := by
    rw [Real.rpow_mul_natCast hh.le,← inv_pow]
    exact pow_le_pow_left₀ (show 0 ≤ (h^reserve m)⁻¹ by positivity) h₁ _
  rw [trimmed,indicator_of_notMem hx,sub_zero,le_weight_iff]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu hq) hm)
  rw [← div_inv_eq_mul M (h^(reserve m*k)),le_div_iff₀ (by positivity)]
  calc
    _ ≤ (1+‖u‖)^4 * ‖a u‖ * (1+‖u‖)^k := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (1+‖u‖)^(k+4)*‖a u‖ := by rw [pow_add];ring
    _ ≤ _ := ha.tail _

namespace Moving

lemma state_support_trim (a : Plane → ℂ) (m : ℕ) (hh : 0 < h) (y ξ : Plane) :
    Function.support (state (trimmed a m h) h y ξ) ⊆
      closedBall y (3*(h^reserve m*h^angleExponent m)) := by
  intro p hp
  have ht : trimmed a m h ((√h)⁻¹ • (p-y)) ≠ 0 :=
    right_ne_zero_of_mul hp
  have hu := mem_closedBall_zero_iff.mp (trim_support a m h (subset_tsupport _ ht)).1
  rw [mem_closedBall,dist_eq_norm,←packetRadius_scale m hh]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (√h)⁻¹),
    ← div_eq_inv_mul,div_le_iff₀ (by positivity)] at hu
  exact hu.trans_eq (by ring)

end Moving

end Polygon.Transfer.NormalForm.Sectors.Coherent
