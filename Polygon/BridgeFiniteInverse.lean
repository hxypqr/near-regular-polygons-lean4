import Polygon.TraceInverse
import Polygon.CapacityCornerContinuousInputs
import Polygon.BridgeFiniteLaw
import Polygon.OrbitHexWaveLocal

/-! # The inverse implication from finite bridge laws, wave and boundary estimates -/
noncomputable section
namespace Polygon
open Filter Topology Set MeasureTheory CornerRate OrbitFactor Capacity Hinge.Tent Clusters
attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

structure WaveEstimates (hn : 3 ≤ n) (hR : Regular n R) : Prop where
  packets : ∀ e : n = 6, Hexagon.Packet.Inputs (by decide) (e ▸ hR : Regular 6 R)
  general : 5 ≤ n → n ≠ 6 → Transfer.WordFormula hn hR

theorem WaveEstimates.data {hn : 3 ≤ n} {hR : Regular n R} (h : WaveEstimates hn hR) :
    WaveData hn hR := ⟨fun e => (h.packets e).bounds,h.general⟩

theorem WaveEstimates.small (hn : 3 ≤ n) (hR : Regular n R) (hl : n ≤ 4) :
    WaveEstimates hn hR := ⟨fun e => by omega,fun _ => by omega⟩

set_option maxHeartbeats 1500000 in
theorem finite_bridge_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (waves : WaveEstimates hn hR)
    (g : ℕ → Boundary R → ℝ) (tr : SideKernel.Traces R g)
    (q : ℝ → ℝ) (hq : Hinge.Weight q)
    (proj : Capacity.ContinuousInputs hn hR
      (((physicalHeat hn hR).chart hR (Construction.standardMotion CornerRate.Kernel.heat_diagonal)).atlas hn hR) g q)
    (law : FourBridge.FiniteBridge)
    (ground : SideKernel.Ground n R q)
    {σ : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), q x = (σ x)^2)
    (lead : Tendsto (fun x => σ x / x^((n:ℝ)/(n-2:ℝ)-1)) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α := by
  have h := law.positive_bridge_law.conditioned
  exact trace_inverse hn hR waves.data g tr q hq (proj.cartesian.corner rfl) (h.comparison hn hR)
    ground hd he lead (h.wedge hn)

end Polygon
