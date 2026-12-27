import Polygon.Regular

/-! Erosion of arbitrary convex bodies, including degenerate erosions.
We assume the external spectral representation by diagonal bridge survival.
Passing to the convex hull, removing boundary contacts and interchanging
the two integrations are all proved here. -/
noncomputable section
namespace Polygon.Erosion
open MeasureTheory Filter Topology Set Real

def erode (S : Set Plane) (s : ℝ) (B : Set Plane) : Set Plane :=
  {x | ∀ y ∈ B, x + s • y ∈ S}

theorem hull {S : Set Plane} (hS : Convex ℝ S) (s : ℝ) (B : Set Plane) :
    erode S s B = erode S s (convexHull ℝ B) := by
  ext x
  constructor
  · intro h
    have hc : Convex ℝ {y : Plane | x + s • y ∈ S} := by
      intro y hy z hz a b ha hb hab
      change x + s • (a • y + b • z) ∈ S
      have he : x + s • (a • y + b • z) = a • (x + s • y) + b • (x + s • z) := by
        rw [smul_add,smul_add,smul_add,smul_comm s a,smul_comm s b]
        rw [show a • x + a • s • y + (b • x + b • s • z) =
          (a • x + b • x) + (a • s • y + b • s • z) by abel, Convex.combo_self hab]
      rw [he]
      exact hS hy hz ha hb hab
    exact fun _ hy => convexHull_min (fun y hy' => h y hy') hc hy
  · exact fun h y hy => h y (subset_convexHull ℝ B hy)

theorem convex (K : Body) (s : ℝ) (B : Set Plane) : Convex ℝ (erode K.pts s B) := by
  intro x hx y hy a b ha hb hab z hz
  have he : a • x + b • y + s • z = a • (x+s • z) + b • (y+s • z) := by
    rw [smul_add,smul_add,show a • x + a • s • z + (b • y + b • s • z) =
      (a • x + b • y) + (a • s • z + b • s • z) by abel, Convex.combo_self hab]
  rw [he]
  exact K.convex (hx z hz) (hy z hz) ha hb hab

theorem survival (K : Body) (s : ℝ) (B : Set Plane) :
    volume.real (erode (interior K.pts) s B) =
    volume.real (erode K.pts s (convexHull ℝ B)) := by
  rw [← hull K.convex,measureReal_def,measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have hn : ∀ᵐ x ∂volume, x ∉ frontier (erode K.pts s B) := by
    rw [ae_iff]
    simpa using (convex K s B).addHaar_frontier volume
  filter_upwards [hn] with x hx
  apply propext
  constructor
  · exact fun h y hy => interior_subset (h y hy)
  intro h y hy
  have hi : x ∈ interior (erode K.pts s B) := by
    by_contra he
    exact hx ⟨subset_closure h,he⟩
  exact (isOpenMap_add_right (s • y)).mapsTo_interior
    (show MapsTo (fun z => z + s • y) (erode K.pts s B) K.pts from fun _ hz => hz y hy) hi

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def event (K : Body) (s : ℝ) (B : Ω → Set Plane) : Set (Plane × Ω) :=
  {z | z.1 ∈ erode (interior K.pts) s (B z.2)}

def sample (K : Body) (s : ℝ) (B : Ω → Set Plane) (ω : Ω) :=
  volume.real (erode K.pts s (convexHull ℝ (B ω)))

lemma fubini (K : Body) (s : ℝ) (B : Ω → Set Plane) (hb : ∀ ω, 0 ∈ B ω)
    (hm : MeasurableSet (event K s B)) :
    (∫ x, μ.real {ω | x ∈ erode (interior K.pts) s (B ω)} ∂volume) =
    ∫ ω, sample K s B ω ∂μ := by
  let F : Plane → Ω → ℝ := fun x ω => (event K s B).indicator 1 (x,ω)
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    change Integrable ((event K s B).indicator (1 : Plane × Ω → ℝ)) _
    rw [integrable_indicator_iff hm]
    refine integrableOn_const ?_
    have hsub : event K s B ⊆ K.pts ×ˢ Set.univ := by
      rintro ⟨x,ω⟩ h
      have hh : x+s • (0:Plane) ∈ interior K.pts := h 0 (hb ω)
      exact ⟨interior_subset (by simpa using hh), mem_univ _⟩
    apply ne_of_lt
    refine (measure_mono hsub).trans_lt ?_
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact K.compact.measure_lt_top
  have hleft (x : Plane) : (∫ ω, F x ω ∂μ) =
      μ.real {ω | x ∈ erode (interior K.pts) s (B ω)} := by
    have h : MeasurableSet ((fun ω => (x,ω)) ⁻¹' event K s B) :=
      hm.preimage (measurable_const.prodMk measurable_id)
    exact integral_indicator_one (μ := μ) h
  have hright (ω : Ω) : (∫ x, F x ω ∂volume) = sample K s B ω := by
    have h : MeasurableSet ((fun x => (x,ω)) ⁻¹' event K s B) :=
      hm.preimage (measurable_id.prodMk measurable_const)
    rw [sample,← survival]
    exact integral_indicator_one (μ := volume) h
  simp_rw [← hleft,← hright]
  exact integral_integral_swap hi

/-- The path range contains zero. This also gives an integrable bound
on the survival indicator, regardless of the size of the path. -/
structure Law (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  path : Ω → Set Plane
  origin : ∀ ω, 0 ∈ path ω
  measurable : ∀ K s, 0 < s → MeasurableSet (event K s path)
  /-- External diagonal heat-kernel representation for the chosen bridge law. -/
  diagonal : ∀ K s, 0 < s → scaled K s =
    ∫ x, μ.real {ω | x ∈ erode (interior K.pts) s (path ω)} ∂volume

theorem Law.formula (L : Law Ω) (K : Body) {s : ℝ} (hs : 0 < s) :
    scaled K s = ∫ ω, sample K s L.path ω ∂L.μ := by
  haveI := L.prob
  rw [L.diagonal K s hs]
  exact fubini K s L.path L.origin (L.measurable K s hs)

end Polygon.Erosion
