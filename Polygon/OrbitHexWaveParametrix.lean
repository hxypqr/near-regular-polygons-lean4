import Polygon.OrbitHexWavePatch
import Polygon.OrbitHexWaveActual

/-! Normal-chart formulation for the twelve hexagon windows. The
remaining propagation input contains no stationary phase approximation
and no estimated derivative of a spectral sum. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Finset MeasureTheory Transfer OrbitMark Physical Quadratic
open scoped SchwartzMap

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {j : Fin 12} {U : Routes j} {C : Cutoff} {x : space 6}

structure Parametrix (hn : 3 ≤ 6) (hR : Regular 6 R) (U : Routes j) (C : Cutoff) (x : space 6) where
  amplitude : Circuit 6 3 → ℝ → ℝ → 𝓢(Quadratic.E, ℂ)
  split : Rate (3/4) (fun h s => raw hn hR C (baseLength (trials j)) h (s • x) -
    ∑ D ∈ U.pool, oscillation (pull (amplitude D h s)) h)
  compact : ∀ D ∈ U.pool, CompactFamily (amplitude D)
  principal : ∀ D ∈ U.pool, Origin C D (baseLength (trials j)) x
    (fun h s => amplitude D h s 0)

theorem Parametrix.remainder (T : Parametrix hn hR U C x) :
    Remainder hn hR (trials_pos j) C x := by
  have hL : 0 < baseLength (trials j) := (family (trials_pos j)).pos
  let F := fun (D : Circuit 6 3) (h s : ℝ) =>
    oscillation (pull (T.amplitude D h s)) h - main C (baseLength (trials j)) D h (s • x)
  have he (D : Circuit 6 3) (hD : D ∈ U.pool) : Rate 1 (F D) :=
    (T.compact D hD).patch (T.principal D hD) hL
  have hr := T.split.add ((Rate.sum U.pool F he).lower (show (3:ℝ)/4 ≤ 1 by norm_num))
  simp only [F,sum_sub_distrib,U.principal,sub_add_sub_cancel] at hr
  exact hr

def Charts (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ (C : Cutoff) (U : Routes j), Away C ∧
    ∀ x, Nonempty (Parametrix hn hR U C x)

theorem Charts.expansion (H : Charts hn hR) : Expansion hn hR := by
  intro j
  obtain ⟨C,U,hc,h⟩ := H j
  exact ⟨C,hc,fun x => (h x).some.remainder⟩

theorem Charts.closed (H : Charts hn hR) : Physical.Bounds hn hR := H.expansion.closed

end Polygon.Hexagon.Packet
