import Polygon.BoundaryInverse
import Polygon.BridgeGroundLead
import Polygon.OrbitHexWaveActual

/-! # Full probability and ground asymptotic reductions -/
noncomputable section
namespace Polygon
open Filter Topology Set MeasureTheory CornerRate OrbitFactor Capacity Hinge.Tent Clusters
attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

structure WaveRemainders (hn : 3 ≤ n) (hR : Regular n R) : Prop where
  six : ∀ e : n = 6, Hexagon.Packet.Expansion (by decide) (e ▸ hR : Regular 6 R)
  general : 5 ≤ n → n ≠ 6 → Transfer.WordFormula hn hR

theorem WaveRemainders.data {hn : 3 ≤ n} {hR : Regular n R} (h : WaveRemainders hn hR) :
    WaveData hn hR := ⟨fun e => (h.six e).closed,h.general⟩

theorem WaveRemainders.small (hn : 3 ≤ n) (hR : Regular n R) (hl : n ≤ 4) :
    WaveRemainders hn hR := ⟨fun e => by omega,fun _ => by omega⟩

set_option maxHeartbeats 1500000 in
theorem regularity_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (waves : WaveRemainders hn hR)
    (g : ℕ → Boundary R → ℝ) (tr : SideKernel.Traces R g)
    (q : ℝ → ℝ) (hq : Hinge.Weight q)
    (proj : Capacity.HelmInputs hn hR
      (((physicalHeat hn hR).chart hR (Construction.standardMotion CornerRate.Kernel.heat_diagonal)).atlas hn hR) g q)
    (ground : SideKernel.Ground n R q)
    {f : Plane → ℝ} (ext : SideKernel.Extension R 0 f) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α := by
  obtain ⟨σ,d,hd,he,lead⟩ := ext.lead hn hR ground
  exact trace_inverse hn hR waves.data g tr q hq (proj.continuous.cartesian.corner rfl)
    (FourBridge.polygon_comparison hn hR) ground hd he lead (FourBridge.wedge_formula hn)

end Polygon
