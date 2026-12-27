import Polygon.OrbitWordParamConeJetPacketLoss
import Polygon.OrbitWordParamConeJetPacketFamily
import Polygon.OrbitHexWaveSommerfeldMovingMoment

/-! # The truncated state approximates the true ambient packet in L² -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


namespace Moving
open SchwartzMap

lemma state_trim_mem (g : 𝓢(Plane,ℂ)) (m : ℕ) (hh : 0 < h) (x ξ : Plane) :
    MemLp (state (trimmed g m h) h x ξ) 2 volume := by
  let V := (fun z : Plane => (√h)⁻¹ • (z-x)) ⁻¹' closedBall 0 (3*packetRadius m h)
  have hv : MeasurableSet V := measurableSet_closedBall.preimage (by fun_prop)
  have he : state (trimmed g m h) h x ξ = V.indicator (state g h x ξ) := by
    funext z
    by_cases hz : z ∈ V
    · rw [indicator_of_mem hz,state,trimmed,indicator_of_mem (mem_preimage.mp hz)]
      rfl
    rw [indicator_of_notMem hz,state,trimmed,indicator_of_notMem
      (show (√h)⁻¹ • (z-x) ∉ closedBall 0 (3*packetRadius m h) from hz),mul_zero]
  rw [he]
  exact (state_mem g hh x ξ).indicator hv

def trimPacket (g : 𝓢(Plane,ℂ)) (m : ℕ) (hh : 0 < h) (x ξ : Plane) : Ambient :=
  (state_trim_mem g m hh x ξ).toLp _

lemma trimPacket_ae (g : 𝓢(Plane,ℂ)) (m : ℕ) (hh : 0 < h) (x ξ : Plane) :
    ⇑(trimPacket g m hh x ξ) =ᵐ[volume] state (trimmed g m h) h x ξ :=
  (state_trim_mem g m hh x ξ).coeFn_toLp

theorem trimPacket_loss (g : 𝓢(Plane,ℂ)) (ha : PacketJets g m h d k M) (hm : 0 ≤ M)
    (hh : 0 < h) (hu : h ≤ 1) (hq : q ≤ reserve m*k) (x ξ : Plane) :
    ‖packet g hh x ξ - trimPacket g m hh x ξ‖ ≤ M*h^q * √(∫ y, weight y) := by
  have hw : 0 ≤ ∫ y, weight y := integral_nonneg weight_nonneg
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [ambient_norm,mul_pow,Real.sq_sqrt hw]
  refine le_trans (le_of_eq ?_) (state_trim_l2 ha hm hh hu hq x ξ)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (packet g hh x ξ) (trimPacket g m hh x ξ),
    packet_ae g hh x ξ,trimPacket_ae g m hh x ξ] with u hu hv ht
  rw [hu,Pi.sub_apply,hv,ht]

theorem trimPacket_rapid {S : Set 𝓢(Plane,ℂ)} (hs : Bornology.IsVonNBounded ℂ S)
    (m : ℕ) (q : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ S, ∀ h ∈ Ioc (0:ℝ) 1, ∀ hh : 0 < h, ∀ x ξ : Plane,
      ‖packet g hh x ξ - trimPacket g m hh x ξ‖ ≤ B*h^q := by
  obtain ⟨k,_,hk⟩ := sufficient_order (reserve_pos m) 0 q
  rw [add_zero] at hk
  obtain ⟨M,hM,hm⟩ := bounded_packets hs 0 k
  refine ⟨M*√(∫ y, weight y),by positivity,fun g hg h hu hh x ξ => ?_⟩
  exact (trimPacket_loss g (hm g hg m h) hM hh hu.2 hk x ξ).trans_eq (by ring)

end Moving

end Polygon.Transfer.NormalForm.Sectors.Coherent
