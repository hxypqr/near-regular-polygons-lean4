import Polygon.CornerRateIrregular
import Polygon.CornerRateProjection

/-! Approximation of the normal support by nested finite fans.
No convergence of random areas or integrable dominating radius is
assumed. The first fan already supplies a suitable majorant. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}
  {H : Set Plane} {m : ℕ} {θ δ : Fin m → ℝ}

lemma ProjectionTail.positive (ht : ProjectionTail L) (hc : ∀ ω, IsCompact (L.path ω))
    (θ : ℝ) : ∀ᵐ ω ∂L.μ, 0 < support (L.path ω) θ := by
  haveI := L.prob
  let S := {ω | 0 < support (L.path ω) θ}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (support_measurable hc θ)
  have hlim : Tendsto (fun k => exp (-2*step k^2)) atTop (𝓝 1) := by
    simpa using ((step_lim.pow 2).const_mul (-2)).rexp
  have hl : 1 ≤ L.μ.real S := by
    refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    rw [← ht θ (step k) (step_pos k)]
    exact measureReal_mono fun ω h => (step_pos k).trans h
  apply (mem_ae_iff_prob_eq_one hs).mpr
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact (measureReal_mono (μ:=L.μ) (subset_univ S)).trans_eq probReal_univ |>.antisymm hl

lemma fanOuter_closed (θ : Fin m → ℝ) (H : Set Plane) : IsClosed (fanOuter θ H) := by
  have he : fanOuter θ H = ⋂ i, {x | face (θ i) x ≤ support H (θ i)} := by
    ext x
    simp [fanOuter]
  rw [he]
  exact isClosed_iInter fun _ =>
    isClosed_le (face _).continuous_of_finiteDimensional continuous_const

lemma support_continuous (hc : IsCompact H) : Continuous (support H) := by
  exact hc.continuous_sSup (f:=fun θ x => face θ x) (by
    simp only [face,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop)

def normalOuter (S : Set ℝ) (H : Set Plane) : Set Plane :=
  {x | ∀ t ∈ S, face t x ≤ support H t}

lemma normalOuter_closure (hc : IsCompact H) (S : Set ℝ) :
    normalOuter (closure S) H = normalOuter S H := by
  ext x
  constructor
  · exact fun h t ht => h t (subset_closure ht)
  intro h t ht
  have hh : IsClosed {a | face a x ≤ support H a} := isClosed_le
    (show Continuous (fun a => face a x) by
      simp only [face,LinearMap.coe_mk,AddHom.coe_mk]; fun_prop)
    (support_continuous hc)
  exact closure_minimal (show S ⊆ _ from fun a ha => h a ha) hh ht

structure Stages (N : NormalData K) where
  angle : ∀ k, Fin (N.count k) → ℝ
  order : ∀ k, Cyclic (angle k) (N.lengths k)
  nested : Monotone (fun k => range (angle k))
  dense : closure (⋃ k, range (angle k)) = closure N.normalsSet

namespace Stages

variable {N : NormalData K} (F : Stages N)

lemma finite_intersection (hc : IsCompact H) :
    (⋂ k, fanOuter (F.angle k) H) = normalOuter N.normalsSet H := by
  rw [← normalOuter_closure hc N.normalsSet,← F.dense,normalOuter_closure hc]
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
    Tendsto (fun k => fanSum (F.angle k) (N.lengths k) H) atTop
      (𝓝 (volume.real (normalOuter N.normalsSet H))) := by
  have he := F.finite_intersection hc
  have h0 := ((F.order 0).area_positive hc hne (hp 0)).1
  have hfin : volume (normalOuter N.normalsSet H) ≠ ⊤ := by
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
    ‖fanSum (F.angle k) (N.lengths k) H‖ ≤ fanSum (F.angle 0) (N.lengths 0) H := by
  rw [← (F.order k).area_fan hc hne (hp k),← (F.order 0).area_fan hc hne (hp 0),
    Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (F.decreasing H (Nat.zero_le k))
    ((F.order 0).area_positive hc hne (hp 0)).1

include F in
theorem integrable (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L) :
    Integrable (fun ω => volume.real (normalOuter N.normalsSet (L.path ω))) L.μ := by
  have hi (k) := fan_integrable (ht.mean hc) (ht.second hc) (F.angle k) (N.lengths k)
  have hpos : ∀ᵐ ω ∂L.μ, ∀ k i, 0 < support (L.path ω) (F.angle k i) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ht.positive hc _
  apply (hi 0).mono'
  · apply aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hi k).aestronglyMeasurable)
    filter_upwards [hpos] with ω hω
    exact F.area_limit (hc ω) ⟨_,L.origin ω⟩ hω
  filter_upwards [hpos] with ω hω
  exact le_of_tendsto (F.area_limit (hc ω) ⟨_,L.origin ω⟩ hω).norm
    (Eventually.of_forall (F.dominate (hc ω) ⟨_,L.origin ω⟩ hω))

include F in
theorem expected (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (hp : ∀ d ∈ Ioo (0:ℝ) π, ProjectionPair L d) :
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
  exact (fan_expected (ht.mean hc) (ht.second hc) _ _ (F.order k).gap
    (fun i => hp _ ((F.order k).gap i))).symm

end Stages
end Polygon.CornerRate
