import Polygon.CornerRateSampledFans

/-! Construct all normal data intrinsically from the mixed-area law.
No normal fans, angular labels, angular probability law, contacts, or
deterministic erosion inequalities are passed to the final constructor. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {K : Body} {P : PlanarLaw} {n : ℕ}

def CircleSupport.cut (A : CircleSupport P K) (B : Samples A.C) : CutFans P K where
  S := A.C.S
  origin := A.o
  F := B.fan A.o
  recorded := A.recorded
  concentrated := A.concentrated
  starts k i := by
    change B.raw k i + A.o - A.o ∈ A.C.S
    rw [add_sub_cancel_right]
    exact (B.point k i).val.property
  zero k := by
    obtain ⟨i,hi⟩ := B.enumerates k (B.zero k)
    refine ⟨i,?_⟩
    change B.raw k i + A.o - A.o = 0
    rw [add_sub_cancel_right]
    exact hi
  ι := A.C.Gap
  a := A.C.a
  δ := A.C.δ
  positive := A.C.positive
  left := A.C.left
  right := A.C.right
  disjoint := A.C.disjoint
  arcs := A.C.arcs

theorem PlanarLaw.fans (P : PlanarLaw) (K : Body) : Nonempty (CutFans P K) := by
  obtain ⟨A⟩ := CircleSupport.exists_support P K
  obtain ⟨B⟩ := A.exists_samples
  exact ⟨A.cut B⟩

/-- Full deterministic and angular construction for every convex body,
using the classical mixed-area measure and equality law. -/
def intrinsic_geometry (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (P : PlanarLaw) (hm : MixedEquality)
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (h : ClassicalPolygon) : Geometry n K Ω :=
  cut_geometry hn hK L P hm (fun Q => Classical.choice (P.fans Q)) hc ht h

end Polygon.CornerRate
