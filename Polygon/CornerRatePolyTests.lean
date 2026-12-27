import Polygon.CornerRateIncreasing
import Polygon.CornerRateBoundaryMeasure

/-! Reducing the test bodies in the support integral identity to
finite convex hulls. Increasing inscribed hulls also cover
lower-dimensional tests. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {X Y : Set Plane}

lemma inscribed_test (hY : Figure Y) :
    ∃ A : IncreasingFigures Y,
      ∀ k, ∃ s : Set Plane, s.Finite ∧ s.Nonempty ∧ A.S k = convexHull ℝ s := by
  haveI : Nonempty Y := hY.nonempty.to_subtype
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq Y
  let g := fun k => (u k).val
  let s := fun k => g '' Set.Iic k
  let Z := fun k => convexHull ℝ (s k)
  have hf (k) : (s k).Finite := (Set.finite_Iic _).image _
  have hn (k) : (s k).Nonempty := ⟨g k,mem_image_of_mem g (Set.mem_Iic.mpr le_rfl)⟩
  have hsub (k) : Z k ⊆ Y := convexHull_min
    (by rintro _ ⟨i,_,rfl⟩; exact (u i).property) hY.convex
  have hd : closure (⋃ k, Z k) = Y := by
    apply Set.Subset.antisymm (closure_minimal (iUnion_subset hsub) hY.compact.isClosed)
    intro x hx
    have h : x ∈ closure (Subtype.val '' range u) :=
      image_closure_subset_closure_image continuous_subtype_val ⟨_,hu ⟨x,hx⟩,rfl⟩
    refine closure_mono ?_ h
    rintro _ ⟨y,⟨k,rfl⟩,rfl⟩
    exact mem_iUnion.mpr ⟨k,subset_convexHull ℝ (s k) (mem_image_of_mem g (Set.mem_Iic.mpr le_rfl))⟩
  have hc (k) : Figure (Z k) := ⟨(hf k).isCompact_convexHull _,convex_convexHull _ _,
    (hn k).mono (subset_convexHull _ _)⟩
  have hm : Monotone Z := fun _ _ hk => convexHull_mono (image_mono (Iic_subset_Iic.mpr hk))
  exact ⟨⟨Z,hc,hm,hd⟩,fun k => ⟨_,hf k,hn k,rfl⟩⟩

lemma finite_test_extension (hX : Figure X) (hY : Figure Y)
    (μ : Measure (Plane × ℝ)) [IsFiniteMeasure μ]
    (h : ∀ s : Set Plane, s.Finite → s.Nonempty →
      (∫ z, support (convexHull ℝ s) z.2 ∂μ) = crossArea X (convexHull ℝ s)) :
    (∫ z, support Y z.2 ∂μ) = crossArea X Y := by
  obtain ⟨A,hA⟩ := inscribed_test hY
  have ht : Tendsto (fun n => ∫ z, support (A.S n) z.2 ∂μ) atTop
      (𝓝 (∫ z, support Y z.2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => boxRadius Y)
    · exact fun n => ((support_continuous (A.figure n).compact).comp
        continuous_snd).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun z =>
        support_le (A.figure n).compact (A.figure n).nonempty z.2
          ((A.sub n).trans (boxRadius_contains hY.compact))
    exact Eventually.of_forall fun z => A.support_limit hY z.2
  refine tendsto_nhds_unique ht ((A.cross_limit hY hX).congr ?_)
  intro n
  obtain ⟨s,hf,hn,he⟩ := hA n
  rw [he,h s hf hn]

end Polygon.CornerRate
