import Polygon.CornerRateGap

/-! Away from the countable set of one-sided isolated directions,
the limiting gap on the support itself vanishes. Thus only geometric
fan hypotheses are needed for the angular input. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric Angles
variable {Ω : Type} [MeasurableSpace Ω] {K : Body} {P : PlanarLaw} {n : ℕ}

namespace CutFans

variable (D : CutFans P K)

lemma outside : ∀ᵐ x ∂uniformAngle,
    x ∉ ⋃ i, Ioo (D.a i) (D.a i + D.δ i) → D.X x = 0 := by
  filter_upwards [uniformAngle_ae,
    uniformAngle_avoid (countable_setOf_isolated_left_within (s := D.S)),
    uniformAngle_avoid (countable_setOf_isolated_right_within (s := D.S))]
    with x hx hl hr ho
  have hs : x ∈ D.S := by rw [D.arcs]; exact ⟨hx,ho⟩
  haveI : NeBot (𝓝[D.S ∩ Iio x] x) := ⟨fun h => hl ⟨hs,h⟩⟩
  haveI : NeBot (𝓝[D.S ∩ Ioi x] x) := ⟨fun h => hr ⟨hs,h⟩⟩
  apply le_antisymm
  · by_contra! h
    have he : 0 < D.X x/3 := by positivity
    obtain ⟨u,⟨hu,hu'⟩,hu''⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := D.S ∩ Iio x) (a := x))
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self x he)))).exists
    obtain ⟨v,⟨hv,hv'⟩,hv''⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := D.S ∩ Ioi x) (a := x))
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right x he)))).exists
    have h' := D.gap_ub (a := x-D.X x/3) (b := x+D.X x/3) hx
      ⟨u,hu,hu'',hu'⟩ (Or.inl ⟨v,hv,hv',hv''⟩)
    linarith
  exact le_ciInf fun k => ((D.F.order k).gap _).1.le

def data : OrientedData P K where
  S := D.S
  origin := D.origin
  F := D.F
  recorded := D.recorded
  concentrated := D.concentrated
  law := uniformAngle
  prob := inferInstance
  label := D.label
  X := D.X
  maxGap := D.maxGap
  measurable := D.measurable
  weights := D.weights
  bound := D.bound
  lengths_le := D.lengths_le
  limit := D.limit
  ι := D.ι
  a := D.a
  δ := D.δ
  positive := D.positive
  left := D.left
  right := D.right
  disjoint := D.disjoint
  arcs := D.arcs
  measure := D.measure
  gap_val i := Eventually.of_forall fun _ hx => D.gap_val i hx
  outside := D.outside

end CutFans

/-- No coupling of lengths or convergence of angular labels is assumed. -/
def cut_geometry (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (P : PlanarLaw) (hm : MixedEquality)
    (D : ∀ Q, CutFans P Q) (hc : ∀ ω, IsCompact (L.path ω))
    (ht : ProjectionTail L) (h : ClassicalPolygon) : Geometry n K Ω :=
  oriented_geometry hn hK L P hm (fun Q => (D Q).data) hc ht h

end Polygon.CornerRate
