import Polygon.CornerRateNonsmooth

/-! Push an almost everywhere statement through the continuous angular
projection. Compact inner approximation avoids any Borel assumption
on the predicate describing regular supporting directions. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

lemma projected_ae (μ : Measure (Plane × ℝ)) [IsFiniteMeasure μ] {p : ℝ → Prop}
    (h : ∀ᵐ z ∂μ, p z.2) : ∀ᵐ θ ∂μ.map Prod.snd, p θ := by
  rw [ae_iff] at h ⊢
  let T := toMeasurable μ {z | ¬ p z.2}
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  have hz : μ T = 0 := (measure_toMeasurable _).trans h
  by_contra he
  obtain ⟨Y,hY,hc,hy⟩ := ht.compl.exists_isCompact_sdiff_lt
    (show μ Tᶜ ≠ ⊤ from measure_ne_top _ _) he
  have hs : {θ | ¬ p θ} ⊆ (Prod.snd '' Y)ᶜ := by
    rintro _ hθ ⟨z,hz',rfl⟩
    exact hY hz' (subset_toMeasurable _ _ hθ)
  have hle : μ.map Prod.snd {θ | ¬ p θ} ≤ μ (Tᶜ \ Y) := by
    apply (measure_mono hs).trans
    rw [Measure.map_apply measurable_snd (hc.image continuous_snd).measurableSet.compl]
    have hsub : Prod.snd ⁻¹' (Prod.snd '' Y)ᶜ ⊆ (Tᶜ \ Y) ∪ T := by
      intro z hz'
      by_cases hx : z ∈ T
      · exact Or.inr hx
      exact Or.inl ⟨hx,fun hy' => hz' ⟨z,hy',rfl⟩⟩
    apply (measure_mono hsub).trans
    exact (measure_union_le _ _).trans (by rw [hz,add_zero])
  exact hy.not_ge hle

/-- A joint boundary position and outer normal. The first marginal is
arclength for bodies. A segment is traversed in both directions. -/
def multiplicity (X : Set Plane) : ENNReal := by
  classical
  exact if (interior X).Nonempty then 1 else 2

structure NormalBundle (X : Set Plane) where
  μ : Measure (Plane × ℝ)
  finite : IsFiniteMeasure μ
  points : μ.map Prod.fst = multiplicity X •
    ((Measure.hausdorffMeasure 1 : Measure Plane).restrict (frontier X))
  contact : ∀ᵐ z ∂μ, z.1 ∈ X ∧ face z.2 z.1 = support X z.2
  formula : ∀ Y, Figure Y → (∫ z, support Y z.2 ∂μ) = crossArea X Y

namespace NormalBundle
variable {X : Set Plane} (D : NormalBundle X)

lemma regular (hx : Figure X) : ∀ᵐ θ ∂D.μ.map Prod.snd, RegularNormal X θ := by
  haveI := D.finite
  apply projected_ae
  have hcnt := countable_nonsmooth hx
  haveI : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane zero_lt_one
  have hz : ∀ᵐ z ∂D.μ, z.1 ∉ nonsmooth X := by
    rw [ae_iff]
    change D.μ {z | ¬z.1 ∉ nonsmooth X} = 0
    simp only [not_not]
    change D.μ (Prod.fst ⁻¹' nonsmooth X) = 0
    rw [← Measure.map_apply measurable_fst hcnt.measurableSet,D.points,
      Measure.smul_apply,Measure.restrict_apply hcnt.measurableSet,
      measure_mono_null inter_subset_left (hcnt.measure_zero _)]
    exact smul_zero _
  filter_upwards [hz,D.contact] with z hz' hc
  exact normal_of_smooth hc.1 hc.2 hz'

end NormalBundle
end Polygon.CornerRate
