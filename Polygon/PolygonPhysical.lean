import Polygon.PlanarInverse
import Polygon.PolygonStability

/-! # Inverse results on the stratum with a fixed number of sides

The local theorem for quadrilaterals uses the physical square doublets.
Both the cutoff and the neighbourhood are uniform in the two polygons. -/
noncomputable section
namespace Polygon
open MeasureTheory OrbitFactor OrbitMark CornerRate Erosion
attribute [local instance] CornerRate.Construction.realSpace CornerRate.Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

open Module
omit [NeZero n] in
theorem local_of_packets {V E G ι I : Type} [Fintype ι] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [Fintype G] {ρ : G →* (V →ₗ[ℝ] V)}
    (D : Atlas n R E) (hjets : Generation D.a n)
    (A : Orbit.Coordinates ρ D ι) (hcard : Fintype.card G = 2*n)
    (ho : OrbitMetric.Orthogonal ρ) (b : Basis I ℝ (Dual ℝ V))
    (hp : ∀ i, A.p i ∈ OrbitMetric.polys V)
    (ht : ∀ a : OrbitMetric.Index G I,
      OrbitMetric.generator ρ b a ∈ Algebra.adjoin ℝ (Set.range A.p))
    (hi : ∀ i g z, A.p i (ρ g z) = A.p i z) (hd : OrbitMetric.Degrees A.p n) :
    LocalPolygonStability n R := by
  obtain ⟨B⟩ := A.estimate hcard ho (OrbitMetric.generates_of_packets ρ b hp ht) hi hd
  exact D.polygon_stability hjets B

theorem marked_polygon_stability {ι Ξ : Type} [Fintype ι] [MeasurableSpace Ξ] {L : Law Ξ}
    (hn : 3 ≤ n) (hR : Regular n R) (B : Motion L) (H : MarkedHeat hn R ι L)
    (gen : Generation H.a n) (halg : H.Covers)
    (hi : ∀ i g z, H.p i (action n g z) = H.p i z)
    (hd : OrbitMetric.Degrees (V := ↥(space n)) H.p n) : LocalPolygonStability n R := by
  exact local_of_packets (G := DihedralGroup n) (V := ↥(space n))
    ((H.chart hR B).atlas hn hR) gen (H.coordinates hR B)
    (DihedralGroup.card (n := n)) (orthogonal n) (MarkedHeat.basis ↥(space n)) H.polynomial halg hi hd

set_option maxHeartbeats 500000 in
theorem physical_polygon_stability (hn : 3 ≤ n) (hR : Regular n R)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow
      (Dihedral.invariants hn)) n) : LocalPolygonStability n R := by
  let B := Construction.standardMotion CornerRate.Kernel.heat_diagonal
  exact marked_polygon_stability hn hR B (physicalHeat hn hR) gen (physical_covers hn hR)
    (Dihedral.invariants hn).invariant (Dihedral.invariants hn).degrees

theorem square_local_stability (hR : Regular 4 R) : LocalPolygonStability 4 R :=
  physical_polygon_stability (by decide) hR (square_generation hR)

theorem square_local_finite (hR : Regular 4 R) :
    ∃ (r : ℝ) (J : ℕ), 0 < r ∧ 0 < J ∧
      ∀ P K, NGon 4 P → NGon 4 K → gap P R < r → gap K R < r →
      (∀ j < J, eigen P j = eigen K j) → Congruent P K :=
  (square_local_stability hR).finite (by decide)

theorem polygon_stability (hn : 3 ≤ n) (hR : Regular n R)
    (poly : ClassicalPolygon) (rank : RankInput hn hR) : PolygonStability n R := by
  have gen := rank.generation (Tail.marked_estimates hn hR).expansion poly
    (Tail.marked_contours hn hR)
  exact (physical_polygon_stability hn hR gen).global (regular_unique hn hR
    (Construction.standardGeometry hn hR CornerRate.Kernel.heat_diagonal poly).coefficients)

theorem triangle_polygon_stability (hR : Regular 3 R) (poly : ClassicalPolygon) :
    PolygonStability 3 R :=
  polygon_stability (by decide) hR poly (RankInput.triangle hR)

theorem square_polygon_stability_of_classical (hR : Regular 4 R) (poly : ClassicalPolygon) :
    PolygonStability 4 R :=
  polygon_stability (by decide) hR poly (RankInput.square hR)

end Polygon
