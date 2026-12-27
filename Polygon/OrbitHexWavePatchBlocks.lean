import Polygon.OrbitHexWavePatchChain
import Polygon.OrbitHexWavePrune

/-! Replacement at the level of all classified itinerary blocks. Paths
that violate the metric speed condition are removed before the models
are chosen. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Itineraries
open Real Filter Topology Transfer OrbitMark Physical Spectral
attribute [local instance] Spectral.pathFinite

variable {j : Fin 12} {U : Routes j} {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C D : Cutoff} {x : space 6} {b d : ℕ} {δ : ℝ} {H : Surrounds D C}

abbrev Models (T : Itineraries U b d) :=
  ∀ h s : ℝ, Paths (T.stops h s) → Charts.Atlas

variable (T : Itineraries U b d) (hn : 3 ≤ 6) (hR : Regular 6 R)
    (H : Surrounds D C) (x : space 6) (δ : ℝ) (A : T.Models)

open scoped Classical in
def chartBlock (i : Class U b d) (h s : ℝ) :=
  ∑ p : Paths (T.stops h s) with T.classify h s p = i,
    if Blocked δ (T.stops h s) p then 0 else
      bandTrace (moving hn hR x h s) C h (Charts.restrictTo (moving hn hR x h s)
        (Charts.compose (A h s p) H.away h δ (T.stops h s) p))

variable {T hn hR H x δ A}

theorem chartBlock_eq (hd : 0 < δ) (i : Class U b d) (h s : ℝ)
    (ha : ∀ p : Paths (T.stops h s), T.classify h s p = i → ¬ Blocked δ (T.stops h s) p →
      Charts.Matches (moving hn hR x h s) (A h s p) δ (T.stops h s) p) :
    T.localBlock hn hR H x δ i h s = T.chartBlock hn hR H x δ A i h s := by
  classical
  unfold localBlock chartBlock
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hu : Blocked δ (T.stops h s) p
  · rw [if_pos hu,blocked_trace _ _ _ _ _ p hu]
  rw [if_neg hu]
  exact Charts.word_eq C H.away h hd (T.stops h s) p (ha p (Finset.mem_filter.mp hp).2 hu)

theorem chartBlock_error (hd : 0 < δ) (i : Class U b d)
    (ha : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : Paths (T.stops h s),
      T.classify h s p = i → ¬ Blocked δ (T.stops h s) p →
      Charts.Matches (moving hn hR x h s) (A h s p) δ (T.stops h s) p) :
    Discrepancy hn hR C x (fun h s =>
      T.localBlock hn hR H x δ i h s - T.chartBlock hn hR H x δ A i h s) := by
  apply Discrepancy.zero
  filter_upwards [ha] with h hh s hs
  exact sub_eq_zero.mpr (chartBlock_eq hd i h s (hh s hs))

end Polygon.Hexagon.Packet.Itineraries
