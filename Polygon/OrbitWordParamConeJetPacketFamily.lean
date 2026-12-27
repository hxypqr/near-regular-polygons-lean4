import Polygon.OrbitWordParamConeJetPacketMoving

/-! # Bounded sets of Schwartz functions give uniform finite packet jets -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


open SchwartzMap

theorem bounded_packets {S : Set 𝓢(Plane,ℂ)} (hs : Bornology.IsVonNBounded ℂ S)
    (d k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ (m : ℕ) (h : ℝ), PacketJets g m h d k M := by
  have ht (l i : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ g ∈ S, SchwartzMap.seminorm ℝ l i g ≤ M := by
    obtain ⟨M,hM,hm⟩ := (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mp
      hs (l,i)
    exact ⟨M,hM,fun g hg => SchwartzMap.seminorm_le_bound ℝ l i _ hM.le
      (fun y => (SchwartzMap.le_seminorm ℂ l i g y).trans (hm _ hg).le)⟩
  choose B hB hb using ht
  have h₀ : 0 ≤ ∑ j ∈ Finset.range (d+1), B 0 j :=
    Finset.sum_nonneg fun j _ => (hB 0 j).le
  refine ⟨2^(k+4)*(B 0 0+B (k+4) 0) + ∑ j ∈ Finset.range (d+1), B 0 j,?_,fun g hg m h => ?_⟩
  · exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (hB 0 0).le (hB _ _).le)) h₀
  apply (PacketJets.schwartz g m h d k).mono
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (hb 0 0 g hg) (hb (k+4) 0 g hg)) (by positivity))
    (Finset.sum_le_sum (fun j _ => hb 0 j g hg))

end Polygon.Transfer.NormalForm.Sectors.Coherent
