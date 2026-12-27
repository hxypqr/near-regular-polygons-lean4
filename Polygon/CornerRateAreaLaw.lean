import Polygon.CornerRateContactNormal

/-! The planar area polynomial, monotonicity on supporting directions
and minimality of the normal support all follow from the ordinary mixed
area representation by a finite measure on regular boundary normals. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {Ω : Type} [MeasurableSpace Ω] {K : Body} {N : NormalData K}
  {X Y Z : Set Plane} {T : Set ℝ} {n : ℕ}

structure AreaMeasure (X : Set Plane) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  regular : ∀ᵐ θ ∂ν, RegularNormal X θ
  formula : ∀ Y, Figure Y → surfaceIntegral ν Y = crossArea X Y

/-- A normal lies in the support of the surface-area measure.
The angle need not be the same representative as in the measure. -/
def Recorded (D : AreaMeasure X) (S : Set ℝ) : Prop :=
  ∀ θ ∈ S, ∀ ε > 0, 0 < D.ν (saturate (ball θ ε))

lemma Recorded.minimal {D : AreaMeasure K.pts} {S : Set ℝ} (h : Recorded D S) :
    Essential K S := by
  intro T ht θ hθ
  by_contra hne
  have ho := (isClosed_closure (s:=saturate T)).isOpen_compl
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho θ hne
  apply (h θ hθ ε hε).ne'
  refine measure_mono_null ?_ (ae_iff.mp D.regular)
  rintro u ⟨v,hv,hu⟩ hr
  have hrv : RegularNormal K.pts v := by
    unfold RegularNormal
    rw [← face_support_congr hu,← hu]
    exact hr
  exact he hv (regular_essential (figure_body K) hrv ht)

lemma Figure.support_scaled (hY : Figure Y) {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    CornerRate.support (s • Y) θ = s * CornerRate.support Y θ := by
  obtain ⟨y,hy,he,hu⟩ := support_max hY.compact hY.nonempty θ
  apply IsGreatest.csSup_eq
  refine ⟨⟨s • y,Set.mem_smul_set.mpr ⟨_,hy,rfl⟩,by rw [map_smul,smul_eq_mul,he]⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hx
  rw [map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hu _ hz) hs

lemma AreaMeasure.scale (D : AreaMeasure X) (hY : Figure Y) {s : ℝ} (hs : 0 ≤ s) :
    crossArea X (s • Y) = s * crossArea X Y := by
  rw [← D.formula _ (hY.smul s),← D.formula _ hY,surfaceIntegral,surfaceIntegral]
  simp_rw [hY.support_scaled hs]
  rw [integral_const_mul]

lemma Figure.integrable_support (h : Figure X) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (support X) ν :=
  Integrable.of_bound (support_continuous h.compact).aestronglyMeasurable (boxRadius X)
    (Eventually.of_forall fun θ => support_le h.compact h.nonempty θ (boxRadius_contains h.compact))

lemma AreaMeasure.by_support (D : AreaMeasure X) (hx : Figure X) (hy : Figure Y) (hz : Figure Z)
    (ht : normalOuter T X = X) (hle : ∀ t ∈ T, support Y t ≤ support Z t) :
    crossArea X Y ≤ crossArea X Z := by
  haveI := D.finite
  rw [← D.formula _ hy,← D.formula _ hz]
  apply integral_mono_ae (hy.integrable_support D.ν) (hz.integrable_support D.ν)
  filter_upwards [D.regular] with θ hθ
  have hsub : saturate T ⊆ {t | support Y t ≤ support Z t} := by
    rintro t ⟨u,hu,he⟩
    change support Y t ≤ support Z t
    rw [face_support_congr he,face_support_congr he]
    exact hle u hu
  exact closure_minimal hsub
    (isClosed_le (support_continuous hy.compact) (support_continuous hz.compact))
    (regular_essential hx hθ ht)

structure PlanarLaw where
  measure : ∀ X, Figure X → AreaMeasure X
  total : ∀ K : Body, (measure K.pts (figure_body K)).ν.real univ = perimeter K
  minkowski : ∀ ⦃X Y : Set Plane⦄, Figure X → Figure Y →
    4 * volume.real X * volume.real Y ≤ crossArea X Y ^ 2

namespace PlanarLaw

variable (P : PlanarLaw)

def surface (K : Body) : Surface K :=
  let D := P.measure K.pts (figure_body K)
  ⟨D.ν,D.finite,P.total K,D.formula⟩

include P in
theorem polynomial : AreaPolynomial := by
  intro X Y hx hy s hs
  have he := (P.measure _ hx).scale hy hs
  rw [crossArea,scale_area hs] at he
  linarith only [he]

include P in
theorem areas : PlaneAreas where
  polynomial := P.polynomial
  minkowski := P.minkowski
  by_support := fun _ _ _ _ hx hy hz hT hle =>
    (P.measure _ hx).by_support hx hy hz hT hle

end PlanarLaw

def geometry_of_area_law (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (F : ∀ P, Stages (normals P))
    (P : PlanarLaw) (hr : ∀ Q, Recorded (P.measure Q.pts (figure_body Q)) (normals Q).normalsSet)
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (h : ClassicalPolygon) : Geometry n K Ω :=
  plane_geometry hn hK L normals F P.areas P.surface (fun Q => (hr Q).minimal) hc ht h

end Polygon.CornerRate
