import Polygon.PhysicalInverse
import Polygon.BridgeSideValues
import Polygon.OrbitSectorPacket
import Polygon.OrbitHexGradedCoefficients
import Polygon.CapacityBesselBoundaryInputs

/-! # The inverse theorem with concrete bridges and eigenfunction values

Order-six coordinates are now fixed. The remaining arithmetic question
is a numerical specialization of explicit Fourier coefficients. The
probabilistic data use the constructed bridge on the four-path space
and the scalar uniform variable for its endpoint angle. -/
noncomputable section
namespace Polygon
open Filter Topology Set MeasureTheory CornerRate OrbitFactor Capacity Hinge.Tent Clusters
attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

structure PathData (hn : 3 ≤ n) (hR : Regular n R) : Prop where
  paths : ∀ e : n = 6, Hexagon.Physical.Bounds (by decide) (e ▸ hR : Regular 6 R)
  matrix : n = 6 → Hexagon.Graded.Specializes Hexagon.Graded.numbers
  general : 5 ≤ n → n ≠ 6 → Transfer.WordFormula hn hR

theorem PathData.physical {hn : 3 ≤ n} {hR : Regular n R} (h : PathData hn hR) :
    PhysicalRank hn hR := by
  refine ⟨h.paths,fun e => ?_,h.general⟩
  exact Hexagon.Graded.arithmetic _ Hexagon.Graded.numbers_represent (h.matrix e)

theorem polygon_inverse_of_paths (hn : 3 ≤ n) (hR : Regular n R)
    (paths : PathData hn hR) (sector : n = 3 → CornerRate.Sector.Propagation) :
    PolygonStability n R := by
  by_cases ht : n = 3
  · subst n
    exact triangle_polygon_stability hR (sector rfl).classical
  by_cases h₄ : n = 4
  · subst n
    exact square_polygon_stability hR
  by_cases h₆ : n = 6
  · subst n
    exact hexagon_polygon_stability hR (paths.paths rfl) (paths.physical.matrix rfl)
  exact general_polygon_stability (by omega) h₆ hR (paths.general (by omega) h₆)

set_option maxHeartbeats 1500000 in
theorem concrete_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (sector : CornerRate.Sector.Propagation)
    (paths : PathData hn hR)
    (g : ℕ → Boundary R → ℝ) (symm : Side.Symmetry hn hR g)
    (q : ℝ → ℝ) (hq : Hinge.Weight q)
    (proj : Capacity.BoundaryInputs hn hR
      (((physicalHeat hn hR).chart hR (Construction.standardMotion CornerRate.Kernel.heat_diagonal)).atlas hn hR) g q)
    (hc : ∀ j, Continuous (g j))
    (bridge : SideKernel.BridgeComparison n R)
    (boundary : SideKernel.BoundaryValues hn hR g q)
    (h₀ : ∀ x, g 0 x = 1)
    {σ : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), q x = (σ x)^2)
    (lead : Tendsto (fun x => σ x / x^((n:ℝ)/(n-2:ℝ)-1)) (𝓝[>] (0:ℝ)) (𝓝 d))
    (wedge : Wedge.Formula (FourBridge.joint n) ((n:ℝ)/(n-2:ℝ))) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α := by
  exact physical_inverse hn hR sector.modes.expansion paths.physical g symm q hq proj.bessel
    hc (FourBridge.joint n) (SideKernel.bridge_values hn hR symm bridge boundary)
    h₀ hd he lead wedge

end Polygon
