import Polygon.CornerRateClassical
import Polygon.CornerRateDeterministic

/-! Combine tangential calibration with the arbitrary-body argument.
The classical polygonal expansion replaces all two-direction
probability assumptions. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}
  {N : NormalData K} {n : ℕ}

namespace Stages

variable (F : Stages N)

include F in
theorem calibrated (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (D : ∀ P, Bounds L P) (h : ClassicalPolygon) :
    (∫ ω, volume.real (normalOuter N.normalsSet (L.path ω)) ∂L.μ) = N.B := by
  have hi (k) := fan_integrable (ht.mean hc) (ht.second hc) (F.angle k) (N.lengths k)
  have hpos : ∀ᵐ ω ∂L.μ, ∀ k i, 0 < support (L.path ω) (F.angle k i) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ht.positive hc _
  have hlim : Tendsto (fun k => ∫ ω, fanSum (F.angle k) (N.lengths k) (L.path ω) ∂L.μ) atTop
      (𝓝 (∫ ω, volume.real (normalOuter N.normalsSet (L.path ω)) ∂L.μ)) := by
    apply tendsto_integral_of_dominated_convergence _ (fun k => (hi k).aestronglyMeasurable)
      (hi 0)
    · intro k
      filter_upwards [hpos] with ω hω
      exact F.dominate (hc ω) ⟨_,L.origin ω⟩ hω k
    · filter_upwards [hpos] with ω hω
      exact F.area_limit (hc ω) ⟨_,L.origin ω⟩ hω
  apply tendsto_nhds_unique hlim
  apply N.bridge.congr
  intro k
  exact (h.identify (F.order k) (D _) hc).symm

end Stages

theorem ClassicalPolygon.regular_limit (h : ClassicalPolygon)
    (hn : 3 ≤ n) (hK : Regular n K) (D : ∀ P, Bounds L P)
    (hc : ∀ ω, IsCompact (L.path ω)) :
    Tendsto (corner K) (𝓝[>] 0) (𝓝 ((2*π/12)*(Angles.target n+1))) := by
  have hlim : ∀ᵐ ω ∂L.μ, Tendsto (fun s => (D K).error s ω) (𝓝[>] (0:ℝ))
      (𝓝 (volume.real (outer n (L.path ω)))) := by
    filter_upwards [actual_quadratic hn hK (D K) (Eventually.of_forall hc)] with ω he
    exact tendsto_const_nhds.congr' (he.mono fun _ hp => hp.symm)
  rw [← h.regular_outer hn D hc]
  exact (tendsto_integral_filter_of_dominated_convergence (D K).envelope (D K).measurable
    (D K).bound (D K).envelope_int hlim).congr' ((D K).integral.mono fun _ he => he.symm)

theorem ClassicalPolygon.reference (h : ClassicalPolygon) (hn : 3 ≤ n) (hK : Regular n K)
    (N : NormalData K) (D : ∀ P, Bounds L P) (hc : ∀ ω, IsCompact (L.path ω))
    (he : (∫ ω, (D K).outer ω ∂L.μ) = N.B) :
    N.B = (2*π/12)*(Angles.target n+1) := by
  apply reference_of_lower hn hK N
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  obtain ⟨s,hs,hs'⟩ := (((D K).average_upper b (he.trans_lt hb)).and
    ((h.regular_limit hn hK D hc).eventually (lt_mem_nhds hb'))).exists
  exact hs.not_ge hs'.le

def geometry_of_classical (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (bounds : ∀ P, Bounds L P)
    (F : ∀ P, Stages (normals P))
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L) (h : ClassicalPolygon)
    (he : ∀ P, ∀ᵐ ω ∂L.μ,
      (bounds P).outer ω = volume.real (normalOuter (normals P).normalsSet (L.path ω))) :
    Geometry n K Ω := by
  have hm (P) : (∫ ω, (bounds P).outer ω ∂L.μ) = (normals P).B :=
    (integral_congr_ae (he P)).trans ((F P).calibrated hc ht bounds h)
  have hr := h.reference hn hK (normals K) bounds hc (hm K)
  exact geometry_of_mean hn hK L normals bounds hm hr (Eventually.of_forall hc)
    ((h.regular_outer hn bounds hc).trans hr.symm)

/-- The calibrated geometric constructor. All comparisons are
deterministic. The single projection input is the ordinary one-sided
maximum distribution. -/
def calibrated_geometry (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (F : ∀ P, Stages (normals P))
    (D : ∀ P, Comparison (normals P))
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (h : ClassicalPolygon) : Geometry n K Ω :=
  geometry_of_classical hn hK L normals (fun P => (D P).bounds (F P) hc ht) F hc ht h
    (fun _ => Eventually.of_forall fun _ => rfl)

end Polygon.CornerRate
