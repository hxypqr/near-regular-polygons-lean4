import Polygon.PolygonGlobal
import Polygon.OrbitAngleSommerfeld
import Polygon.OrbitHexPhysical
import Polygon.CapacityBesselInputs

/-! # Finite determination from explicit sector and path data

The sector input concerns only the angular average for a standard planar
bridge. At order six the two actual path families have already been
constructed. The boundary conditions are stated in terms of angular
moments and do not require convergence of a postulated series. -/
noncomputable section
namespace Polygon
open Filter Topology MeasureTheory Real Set Module OrbitMark
open OrbitFactor CornerRate Erosion Clusters Capacity Hinge.Tent

variable {n : ℕ} [NeZero n] {R : Body}
variable {Ω E V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

attribute [local instance] CornerRate.Construction.realSpace CornerRate.Construction.realBorel CornerRate.pathSpace CornerRate.pathBorel


structure PhysicalRank (hn : 3 ≤ n) (hR : Regular n R) : Prop where
  paths : ∀ e : n = 6, Hexagon.Physical.Bounds (by decide) (e ▸ hR : Regular 6 R)
  matrix : n = 6 → Hexagon.Physical.Arithmetic (Dihedral.invariants (n := 6) (by decide))
  general : 5 ≤ n → n ≠ 6 → Transfer.WordFormula hn hR

theorem PhysicalRank.rank {hn : 3 ≤ n} {hR : Regular n R}
    (h : PhysicalRank hn hR) : RankInput hn hR := by
  refine ⟨?_,h.general⟩
  intro e
  subst n
  exact Hexagon.Physical.data (h.paths rfl) (h.matrix rfl)

theorem hexagon_polygon_stability (hR : Regular 6 R)
    (p : Hexagon.Physical.Bounds (by decide) hR)
    (m : Hexagon.Physical.Arithmetic (Dihedral.invariants (n := 6) (by decide))) :
    PolygonStability 6 R := by
  have gen := Hexagon.Physical.generation p m (Tail.marked_contours (by decide) hR)
    (Tail.marked_estimates (by decide) hR).marked
  exact (physical_polygon_stability (by decide) hR gen).unrestricted (by decide) hR

theorem general_polygon_stability (hn : 5 ≤ n) (h₆ : n ≠ 6) (hR : Regular n R)
    (h : Transfer.WordFormula (by omega) hR) : PolygonStability n R := by
  have hn' : 3 ≤ n := by omega
  have gen := h.generation (Tail.marked_contours hn' hR)
    (Tail.marked_estimates hn' hR).marked hn h₆
  exact (physical_polygon_stability hn' hR gen).unrestricted hn' hR

set_option maxHeartbeats 1500000 in
theorem physical_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (sector : CornerRate.Angle.AngularExpansion)
    (hjets : PhysicalRank hn hR)
    (g : ℕ → Boundary R → ℝ) (symm : Side.Symmetry hn hR g)
    (q : ℝ → ℝ) (hq : Hinge.Weight q)
    (proj : BesselInputs hn hR
      (((physicalHeat hn hR).chart hR (Construction.standardMotion CornerRate.Kernel.heat_diagonal)).atlas hn hR) g q)
    (hc : ∀ j, Continuous (g j))
    {D : Excursion μ (Chord.slope n) E} (P : Joint D V)
    (kernel : SideKernel.Values P (Side.folding hn hR symm) q)
    (h₀ : ∀ x, g 0 x = 1)
    {σ : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), q x = (σ x)^2)
    (lead : Tendsto (fun x => σ x / x^((n:ℝ)/(n-2:ℝ)-1)) (𝓝[>] (0:ℝ)) (𝓝 d))
    (wedge : Wedge.Formula P ((n:ℝ)/(n-2:ℝ))) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α := by
  exact planar_inverse hn hR sector.classical hjets.rank g symm q hq proj.series hc P kernel
    h₀ hd he lead wedge

end Polygon
