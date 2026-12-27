import Polygon.ConcreteInverse
import Polygon.RegularInverse
import Polygon.BridgeTraceData
import Polygon.CapacityCornerInputs

/-! # Inverse results using only wave estimates and boundary data

The polygonal heat coefficient, the order-six matrix calculation and
the matching of complete boundary clusters have been discharged. -/
noncomputable section
namespace Polygon
open Filter Topology Set MeasureTheory CornerRate OrbitFactor Capacity Hinge.Tent Clusters
attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

structure WaveData (hn : 3 ≤ n) (hR : Regular n R) : Prop where
  paths : ∀ e : n = 6, Hexagon.Physical.Bounds (by decide) (e ▸ hR : Regular 6 R)
  general : 5 ≤ n → n ≠ 6 → Transfer.WordFormula hn hR

theorem WaveData.path {hn : 3 ≤ n} {hR : Regular n R} (h : WaveData hn hR) :
    PathData hn hR := ⟨h.paths,fun _ => Hexagon.Graded.specializes,h.general⟩

theorem WaveData.small (hn : 3 ≤ n) (hR : Regular n R) (hl : n ≤ 4) :
    WaveData hn hR := ⟨fun e => by omega,fun _ => by omega⟩

theorem WaveData.stability {hn : 3 ≤ n} {hR : Regular n R} (h : WaveData hn hR) :
    PolygonStability n R :=
  polygon_inverse_of_paths hn hR h.path (fun _ => Sector.propagation)

set_option maxHeartbeats 1500000 in
theorem trace_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (waves : WaveData hn hR)
    (g : ℕ → Boundary R → ℝ) (tr : SideKernel.Traces R g)
    (q : ℝ → ℝ) (hq : Hinge.Weight q)
    (proj : Capacity.CornerInputs hn hR
      (((physicalHeat hn hR).chart hR (Construction.standardMotion CornerRate.Kernel.heat_diagonal)).atlas hn hR) g q)
    (bridge : SideKernel.BridgeComparison n R)
    (ground : SideKernel.Ground n R q)
    {σ : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), q x = (σ x)^2)
    (lead : Tendsto (fun x => σ x / x^((n:ℝ)/(n-2:ℝ)-1)) (𝓝[>] (0:ℝ)) (𝓝 d))
    (wedge : Wedge.Formula (FourBridge.joint n) ((n:ℝ)/(n-2:ℝ))) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α := by
  exact concrete_inverse hn hR Sector.propagation waves.path g (tr.symmetry hn hR) q hq
    (proj.boundary rfl) tr.cont bridge (tr.boundary hn hR ground hq) (tr.one hn hR ground hq) hd he lead wedge

end Polygon
