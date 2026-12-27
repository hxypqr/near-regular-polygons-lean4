import Polygon.OrbitHexWaveSommerfeldTemporalWeighted
import Polygon.OrbitSpatialIsolated
import Polygon.OrbitSpatialErasure

/-! Total-duration localization of individual isolated-vertex pieces and
of the masks remaining after specified sites have been erased. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Temporal

variable {C D : Cutoff} {N : ℕ} [NeZero N] {k d : ℕ}
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P) {r : ℝ} (b : CornerCutoff N r)

theorem isolated_duration (S : Finset (Fin (P.n+1))) (hc : Away C) (hd : Away D)
    (x : space N) (c : Y.Classify k d) (i : Fin k ⊕ Fin d) (q : ℝ) :
    Rate q (fun h s =>
      (∫ z, b.piece S (Y.grouped C D x c i h s) z) -
      Y.weightedTime (fun X => (b.weight S X:ℂ)) hc hd x c i h s) := by
  exact Y.weighted_grouped (Complex.continuous_ofReal.comp (b.weight_continuous S)).measurable
    (fun X => by rw [Function.comp_apply,Complex.norm_real,Real.norm_of_nonneg (b.weight_range S X).1]
                 exact (b.weight_range S X).2) hc hd x c i q

theorem exterior_duration (E : Finset (Fin (P.n+1))) (hc : Away C) (hd : Away D)
    (x : space N) (c : Y.Classify k d) (i : Fin k ⊕ Fin d) (q : ℝ) :
    Rate q (fun h s =>
      (∫ z : CycleSpace P.n, (b.exterior E z.1:ℂ) * Y.grouped C D x c i h s z) -
      Y.weightedTime (fun X => (b.exterior E X:ℂ)) hc hd x c i h s) := by
  exact Y.weighted_grouped (Complex.continuous_ofReal.comp (b.exterior_continuous E)).measurable
    (fun X => by rw [Function.comp_apply,Complex.norm_real,Real.norm_of_nonneg (b.exterior_range E X).1]
                 exact (b.exterior_range E X).2) hc hd x c i q

end Polygon.Transfer.NormalForm.Sectors.Mesh
