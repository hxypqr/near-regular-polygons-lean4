import Polygon.OrbitWordParamConeJetPacketSchwartz
import Polygon.OrbitWordParamConeJetPacketProduct
import Polygon.OrbitHexWaveSommerfeldMovingProfile

/-! # Uniform finite seminorm estimates after free propagation -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


open SchwartzMap

lemma PacketJets.mono {L : ℝ} (ha : PacketJets a m h d k M) (hML : M ≤ L) :
    PacketJets a m h d k L :=
  ⟨ha.measurable,fun u => (ha.tail u).trans hML,ha.smooth,
    fun j hj u hu => (ha.bound j hj u hu).trans hML⟩

namespace Moving

theorem envelope_seminorm (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane,ℂ)) (d k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F : Frame r R, packetSeminorm d k (F.envelope hr g) ≤ M := by
  have ht (l i : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ F : Frame r R,
      SchwartzMap.seminorm ℝ l i (F.envelope hr g) ≤ M := by
    obtain ⟨M,hM,hm⟩ := envelope_bound hr R g l i
    exact ⟨M,hM,fun F => SchwartzMap.seminorm_le_bound ℝ l i _ hM.le (hm F)⟩
  choose B hB hb using ht
  have hs : 0 ≤ ∑ j ∈ Finset.range (d+1), B 0 j :=
    Finset.sum_nonneg fun j _ => (hB 0 j).le
  refine ⟨2^(k+4)*(B 0 0+B (k+4) 0) + ∑ j ∈ Finset.range (d+1), B 0 j,?_,fun F => ?_⟩
  · exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (hB 0 0).le (hB _ _).le)) hs
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hb 0 0 F) (hb (k+4) 0 F)) (by positivity))
    (Finset.sum_le_sum (fun j _ => hb 0 j F))

theorem envelope_packets (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane,ℂ)) (d k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F : Frame r R, ∀ (m : ℕ) (h : ℝ),
      PacketJets (F.envelope hr g) m h d k M := by
  obtain ⟨M,hM,hm⟩ := envelope_seminorm hr R g d k
  exact ⟨M,hM,fun F m h => (PacketJets.schwartz _ m h d k).mono (hm F)⟩

end Moving

end Polygon.Transfer.NormalForm.Sectors.Coherent
