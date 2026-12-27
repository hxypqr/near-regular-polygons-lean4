import Polygon.CornerRateProjection
import Polygon.CornerRateCovariance

/-! Exact heat coefficients on the regular body from directional
support distributions. One angle suffices for the regular body.
The arbitrary-body comparison can be one-sided. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Real Filter Topology Tangential Erosion

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body} {n : ℕ}

/-- The one-sided comparison for the regular body is enough to saturate
the limiting angle inequality. There is no hypothesis identifying the
normal support of the regular body. -/
theorem reference_of_lower (hn : 3 ≤ n) (hK : Regular n K) (N : NormalData K)
    (hle : (2*π/12)*(Angles.target n+1) ≤ N.B) :
    N.B = (2*π/12)*(Angles.target n+1) := by
  haveI := N.prob
  rw [show 2*π/12*(Angles.target n+1) = 2*π*((Angles.target n+1)/12) by ring] at hle ⊢
  exact (Angles.rigidity_from_finite hn N.measurable N.weights N.bound N.lengths_pos
    N.limit N.bridge N.disk hle (area_pos K) N.mixed N.support
    (regular_ratio hn hK)).2.2.1

theorem regular_reference (hn : 3 ≤ n) (hK : Regular n K) (N : NormalData K)
    (D : Bounds L K) (hc : ∀ ω, IsCompact (L.path ω))
    (ht : ProjectionTail L) (hp : ProjectionPair L (turn n))
    (hle : (∫ ω, D.outer ω ∂L.μ) ≤ N.B) :
    N.B = (2*π/12)*(Angles.target n+1) ∧
      (∫ ω, D.outer ω ∂L.μ) = N.B ∧
      ∀ᵐ ω ∂L.μ, ∀ᶠ s in 𝓝[>] (0:ℝ), D.error s ω = D.outer ω := by
  have hmean := ht.mean hc
  have hsecond := ht.second hc
  have hactual := regular_outer_expected hn hc hmean hsecond hp
  have hupper : (∫ ω, volume.real (outer n (L.path ω)) ∂L.μ) ≤ ∫ ω, D.outer ω ∂L.μ := by
    apply integral_mono_ae (regular_outer_integrable hn hc hmean hsecond) D.outer_int
    filter_upwards [actual_quadratic hn hK D (Eventually.of_forall hc),D.upper] with ω he hu
    by_contra! h
    obtain ⟨b,hb,hb'⟩ := exists_between h
    obtain ⟨s,he',hs⟩ := (he.and (hu b hb)).exists
    exact hb'.not_ge (he'.symm.trans_lt hs).le
  have hN := reference_of_lower hn hK N (hactual.ge.trans (hupper.trans hle))
  have heq := hle.antisymm (hN.le.trans (hactual.ge.trans hupper))
  refine ⟨hN,heq,quadratic_of_mean hn hK D (Eventually.of_forall hc) ?_ ?_⟩
  · rw [hactual,heq,hN]
  · rw [heq,hN]
    have h := zero_lt_one.trans (Angles.target_gt_one hn)
    positivity

def geometry_of_projection (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (bounds : ∀ P, Bounds L P)
    (expected : ∀ P, (∫ ω, (bounds P).outer ω ∂L.μ) = (normals P).B)
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (hp : ProjectionPair L (turn n)) : Geometry n K Ω where
  law := L
  normals := normals
  ratio := regular_ratio hn hK
  bounds := bounds
  expected := expected
  reference := (regular_reference hn hK _ (bounds K) hc ht hp (expected K).le).1
  quadratic := (regular_reference hn hK _ (bounds K) hc ht hp (expected K).le).2.2

theorem regular_corner (hn : 3 ≤ n) (hK : Regular n K)
    (hc : ∀ ω, IsCompact (L.path ω))
    (ht : ProjectionTail L) (hp : ProjectionPair L (turn n)) :
    Tendsto (corner K) (𝓝[>] 0) (𝓝 ((2*π/12)*(Angles.target n+1))) := by
  rw [← regular_outer_expected hn hc (ht.mean hc) (ht.second hc) hp]
  exact (regularBounds hn hK hc (ht.mean hc) (ht.second hc)).equality
    (Eventually.of_forall fun ω => regular_exact_eventually hn hK (hc ω))

/-- A weaker interface for exact spectral rigidity. The comparison
variables need only have the stated upper bound in expectation. -/
def coefficients_of_projection (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (bounds : ∀ P, Bounds L P)
    (upper : ∀ P, (∫ ω, (bounds P).outer ω ∂L.μ) ≤ (normals P).B)
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (hp : ProjectionPair L (turn n)) : ErosionInputs n K where
  normals := normals
  ratio := regular_ratio hn hK
  linear P := (bounds P).linear
  upper P b hb := (bounds P).average_upper b ((upper P).trans_lt hb)
  quad := regular_corner hn hK hc ht hp

/-- The exponential remainder with the explicit constant in the trace. -/
theorem regular_trace_explicit (hn : 3 ≤ n) (hK : Regular n K)
    (B : Motion L) (ht : ProjectionTail L) (hp : ProjectionPair L (turn n))
    {d : ℝ} (hd : 0 < d) (hda : d < (regularCut n)^2) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖heat K t - area K/(4*π*t) + perimeter K/(8*sqrt (π*t)) -
        (Angles.target n+1)/12‖ ≤ A*ShapeRate.damp d t := by
  have h := regular_bridge_trace hn hK B (ht.mean B.compact) hd hda
  rw [regular_outer_expected hn B.compact (ht.mean B.compact) (ht.second B.compact) hp,
    show (2*π/12)*(Angles.target n+1)/(2*π) = (Angles.target n+1)/12 by field_simp] at h
  exact h

end Polygon.CornerRate
