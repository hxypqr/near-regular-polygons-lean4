import Polygon.OrbitSectorTheorem
import Polygon.PhysicalInverse
import Polygon.OrbitHexGraded

/-! # Unconditional spectral rigidity at every regular polygon

The competitor in the first theorem is an arbitrary planar convex body.
The triangle theorems allow a moving triangle and a moving triangular
competitor, with only the first triangle close to regular. -/
noncomputable section
namespace Polygon
open CornerRate Metric
attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n : ℕ} {R : Body}

theorem regular_inverse (hn : 3 ≤ n) (hR : Regular n R) (K : Body)
    (he : eigen K = eigen R) : Congruent K R :=
  regular_unique hn hR (Construction.standardGeometry hn hR
    CornerRate.Kernel.heat_diagonal Sector.classical_polygon).coefficients K he

theorem triangle_stability (hR : Regular 3 R) : PolygonStability 3 R :=
  triangle_polygon_stability hR Sector.classical_polygon

theorem triangle_finite (hR : Regular 3 R) :
    ∃ (r : ℝ) (J : ℕ), 0 < r ∧ 0 < J ∧
      ∀ P K, NGon 3 P → NGon 3 K → gap P R < r →
      (∀ j < J, eigen P j = eigen K j) → Congruent P K :=
  (triangle_stability hR).finite (by decide)

theorem triangle_inverse (hR : Regular 3 R) :
    ∃ (r C : ℝ) (J : ℕ), 0 < r ∧ 0 < C ∧ 0 < J ∧
      ∀ P K, NGon 3 P → NGon 3 K → gap P R < r →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ r → Matches P K J δ →
      ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ ^ ((1:ℝ)/3) := by
  simpa only [PolygonStability,Nat.cast_ofNat] using triangle_stability hR

theorem hexagon_stability (hR : Regular 6 R)
    (p : Hexagon.Physical.Bounds (by decide) hR) : PolygonStability 6 R :=
  hexagon_polygon_stability hR p
    (Hexagon.Graded.arithmetic _ Hexagon.Graded.numbers_represent Hexagon.Graded.specializes)

end Polygon
