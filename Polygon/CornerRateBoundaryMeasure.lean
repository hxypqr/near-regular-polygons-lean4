import Polygon.CornerRateProjected
import Polygon.CornerRateFromMeasure

/-! The area measure, support regularity, perimeter normalization,
Minkowski inequality and equality case all come from the classical
boundary position / normal measure and its support integral formula. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {X : Set Plane} {K : Body}

def NormalBundle.surface (D : NormalBundle X) (hx : Figure X) : AreaMeasure X where
  ν := D.μ.map Prod.snd
  finite := by haveI := D.finite; infer_instance
  regular := D.regular hx
  formula Y hy := by
    rw [surfaceIntegral,integral_map measurable_snd.aemeasurable
      (support_continuous hy.compact).aestronglyMeasurable]
    exact D.formula _ hy

theorem NormalBundle.perimeter_eq (D : NormalBundle K.pts) :
    (D.surface (figure_body K)).ν.real univ = perimeter K := by
  change (D.μ.map Prod.snd).real univ = _
  have h : multiplicity K.pts = 1 := by simp [multiplicity,K.inside]
  rw [Measure.real,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ]
  have hm : D.μ.map Prod.fst univ = D.μ univ := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
  rw [← hm,D.points,h,one_smul,Measure.restrict_apply_univ]
  rfl

/-- In particular, no regularity assertion about the chosen normal
direction, including at singular boundary points, is assumed. -/
def bundle_law (D : ∀ X, Figure X → NormalBundle X) : MeasureLaw where
  measure X hx := (D X hx).surface hx
  total Q := (D _ (figure_body Q)).perimeter_eq

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}

def bundle_geometry (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (D : ∀ X, Figure X → NormalBundle X) (hc : ∀ ω, IsCompact (L.path ω))
    (ht : ProjectionTail L) (h : ClassicalPolygon) : Geometry n K Ω :=
  measure_geometry hn hK L (bundle_law D) hc ht h

end Polygon.CornerRate
