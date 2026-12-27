import Polygon.BridgePositiveLaw
import Polygon.OrbitHexWave
import Polygon.CapacityHelmInputs

/-! # Boundary and wave inputs to the inverse spectral theorem

All heat-kernel, probabilistic and order-six arithmetic identities
are supplied by the constructions in this project. -/
noncomputable section
namespace Polygon
open Filter Topology Set MeasureTheory CornerRate OrbitFactor Capacity Hinge.Tent Clusters
attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

structure WaveBounds (hn : 3 ≤ n) (hR : Regular n R) : Prop where
  local_six : ∀ e : n = 6, Hexagon.Packet.Patches (by decide) (e ▸ hR : Regular 6 R)
  modes : ∀ e : n = 6, ∀ x, Hexagon.Packet.ModeDiscs (by decide) (e ▸ hR : Regular 6 R) x
  general : 5 ≤ n → n ≠ 6 → Transfer.WordFormula hn hR

theorem WaveBounds.data {hn : 3 ≤ n} {hR : Regular n R} (h : WaveBounds hn hR) :
    WaveData hn hR := ⟨fun e => (h.local_six e).bounds (h.modes e),h.general⟩

theorem WaveBounds.small (hn : 3 ≤ n) (hR : Regular n R) (hl : n ≤ 4) :
    WaveBounds hn hR := ⟨fun e => by omega,fun e => by omega,fun _ => by omega⟩

set_option maxHeartbeats 1500000 in
theorem boundary_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (waves : WaveBounds hn hR)
    (g : ℕ → Boundary R → ℝ) (tr : SideKernel.Traces R g)
    (q : ℝ → ℝ) (hq : Hinge.Weight q)
    (proj : Capacity.HelmInputs hn hR
      (((physicalHeat hn hR).chart hR (Construction.standardMotion CornerRate.Kernel.heat_diagonal)).atlas hn hR) g q)
    (ground : SideKernel.Ground n R q)
    {σ : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), q x = (σ x)^2)
    (lead : Tendsto (fun x => σ x / x^((n:ℝ)/(n-2:ℝ)-1)) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α := by
  exact trace_inverse hn hR waves.data g tr q hq (proj.continuous.cartesian.corner rfl)
    (FourBridge.polygon_comparison hn hR) ground hd he lead (FourBridge.wedge_formula hn)

end Polygon
