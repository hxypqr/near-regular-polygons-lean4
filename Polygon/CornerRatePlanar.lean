import Polygon.CornerRateFinite
import Polygon.CornerRateDirections
import Polygon.CornerRateVariation

/-! The comparison for arbitrary convex bodies using only unscaled
mixed-area facts. The path is replaced by its closed convex hull,
and the supporting lines in the comparison are actual contacts of
the eroded body. No first or second derivatives are required. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}
  {N : NormalData K} {n : ℕ} {H : Set Plane}

/-- The ordinary surface-area measure and its mixed-area identity. -/
structure Surface (K : Body) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  total : ν.real univ = perimeter K
  formula : ∀ X, Figure X → surfaceIntegral ν X = crossArea K.pts X

def PlaneAreas.variation (P : PlaneAreas) (D : Surface K)
    (he : Essential K N.normalsSet) : Variation N where
  ν := D.ν
  finite := D.finite
  total := D.total
  minimal := he
  compare := by
    intro H hc h0 s hs hi
    have hH := filled_figure hc h0
    have hz := subset_filled H h0
    obtain ⟨c,hc'⟩ := hi
    rw [← filled_erode K H s] at hc'
    obtain ⟨r,hr,hin⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc')
    obtain ⟨R,hR,hout⟩ := K.compact.isBounded.subset_ball_lt 0 c
    have hl := P.lower_bound (described K) hH hz hin hr hout hR hs
    have hu := P.upper_bound (described K) hH hz hin hr hout hR hs
    have hlen : surfaceIntegral D.ν H = crossArea K.pts (filled H) := by
      rw [← D.formula _ hH,surfaceIntegral,surfaceIntegral,filled_support hc h0]
    have ho : firstOrder K D.ν H s = volume.real (erode K.pts s (filled H)) - area K +
        s * crossArea K.pts (filled H) := by
      rw [firstOrder,← hull K.convex,filled_erode,hlen]
    let T := contacts K (filled H) s
    have hw : normalOuter T H = normalOuter T (filled H) := by
      rw [normalOuter,normalOuter,filled_support hc h0]
    rw [ho]
    refine ⟨by linarith only [hl],s,⟨hs.le,le_rfl⟩,T,?_,by rw [hw]; exact hu⟩
    rw [← filled_erode K H s,contacts_capture (described K) hH hs.le hin hr,filled_support hc h0]

/-- Arbitrary-body erosion from planar mixed areas and the classical
polygonal heat coefficient. -/
def plane_geometry (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (F : ∀ P, Stages (normals P))
    (P : PlaneAreas) (D : ∀ Q, Surface Q)
    (he : ∀ Q, Essential Q (normals Q).normalsSet)
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (h : ClassicalPolygon) : Geometry n K Ω :=
  geometry_of_variation hn hK L normals F (fun Q => P.variation (D Q) (he Q)) hc ht h

end Polygon.CornerRate
