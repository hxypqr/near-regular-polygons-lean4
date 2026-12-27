import Polygon.CornerRateNormalDisk

/-! The fan angles here are physical directions in the original
Euclidean coordinates. The cut for the probability law can be chosen
at any point of the support, independently for each competitor. -/

noncomputable section
namespace Polygon.CornerRate.Fans
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω}
  {H : Set Plane} {S : Set ℝ} (F : Fans S)

lemma finite_intersection (hc : IsCompact H) :
    (⋂ k, fanOuter (F.angle k) H) = normalOuter S H := by
  rw [← normalOuter_closure hc S,← F.dense,normalOuter_closure hc]
  ext x
  rw [mem_iInter]
  constructor
  · intro h t ht
    obtain ⟨k,hk⟩ := mem_iUnion.mp ht
    obtain ⟨i,rfl⟩ := hk
    exact h k i
  intro h k i
  exact h _ (mem_iUnion.mpr ⟨k,mem_range_self i⟩)

lemma decreasing (H : Set Plane) : Antitone (fun k => fanOuter (F.angle k) H) := by
  intro j k hjk x hx i
  obtain ⟨l,he⟩ := F.nested hjk (mem_range_self i)
  rw [← he]
  exact hx l

lemma area_limit (hc : IsCompact H) (hne : H.Nonempty)
    (hp : ∀ k i, 0 < support H (F.angle k i)) :
    Tendsto (fun k => fanSum (F.angle k) (F.gap k) H) atTop
      (𝓝 (volume.real (normalOuter S H))) := by
  have he := F.finite_intersection hc
  have h0 := ((F.order 0).area_positive hc hne (hp 0)).1
  have hfin : volume (normalOuter S H) ≠ ⊤ := by
    rw [← he]
    exact ne_top_of_le_ne_top h0 (measure_mono (iInter_subset _ 0))
  have ht := tendsto_measure_iInter_atTop (μ:=volume)
    (fun k => (fanOuter_closed (F.angle k) H).measurableSet.nullMeasurableSet)
    (F.decreasing H) ⟨0,h0⟩
  rw [he] at ht
  simp_rw [fun k => ((F.order k).area_fan hc hne (hp k)).symm]
  exact (ENNReal.tendsto_toReal hfin).comp ht

lemma dominate (hc : IsCompact H) (hne : H.Nonempty)
    (hp : ∀ k i, 0 < support H (F.angle k i)) (k : ℕ) :
    ‖fanSum (F.angle k) (F.gap k) H‖ ≤ fanSum (F.angle 0) (F.gap 0) H := by
  rw [← (F.order k).area_fan hc hne (hp k),← (F.order 0).area_fan hc hne (hp 0),
    Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (F.decreasing H (Nat.zero_le k))
    ((F.order 0).area_positive hc hne (hp 0)).1

include F in
theorem integrable (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L) :
    Integrable (fun ω => volume.real (normalOuter S (L.path ω))) L.μ := by
  have hi (k) := fan_integrable (ht.mean hc) (ht.second hc) (F.angle k) (F.gap k)
  have hpos : ∀ᵐ ω ∂L.μ, ∀ k i, 0 < support (L.path ω) (F.angle k i) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ht.positive hc _
  apply (hi 0).mono'
  · apply aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hi k).aestronglyMeasurable)
    filter_upwards [hpos] with ω hω
    exact F.area_limit (hc ω) ⟨_,L.origin ω⟩ hω
  filter_upwards [hpos] with ω hω
  exact le_of_tendsto (F.area_limit (hc ω) ⟨_,L.origin ω⟩ hω).norm
    (Eventually.of_forall (F.dominate (hc ω) ⟨_,L.origin ω⟩ hω))

theorem calibrated (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (D : ∀ P, Bounds L P) (h : ClassicalPolygon)
    {B : ℝ} (hb : Tendsto (fun k => 2*π * ∑ j,
      (Angles.ratio (F.gap k j) - 1/Angles.ratio (F.gap k j))/24) atTop (𝓝 B)) :
    (∫ ω, volume.real (normalOuter S (L.path ω)) ∂L.μ) = B := by
  have hi (k) := fan_integrable (ht.mean hc) (ht.second hc) (F.angle k) (F.gap k)
  have hpos : ∀ᵐ ω ∂L.μ, ∀ k i, 0 < support (L.path ω) (F.angle k i) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ht.positive hc _
  have hlim : Tendsto (fun k => ∫ ω, fanSum (F.angle k) (F.gap k) (L.path ω) ∂L.μ) atTop
      (𝓝 (∫ ω, volume.real (normalOuter S (L.path ω)) ∂L.μ)) := by
    apply tendsto_integral_of_dominated_convergence _ (fun k => (hi k).aestronglyMeasurable)
      (hi 0)
    · intro k
      filter_upwards [hpos] with ω hω
      exact F.dominate (hc ω) ⟨_,L.origin ω⟩ hω k
    · filter_upwards [hpos] with ω hω
      exact F.area_limit (hc ω) ⟨_,L.origin ω⟩ hω
  apply tendsto_nhds_unique hlim
  apply hb.congr
  intro k
  exact (h.identify (F.order k) (D _) hc).symm

end Polygon.CornerRate.Fans
