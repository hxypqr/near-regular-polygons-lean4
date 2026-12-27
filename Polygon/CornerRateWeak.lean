import Polygon.CornerRateAtomic

/-! A weak cluster measure of the atomic edge sums has the full
support integral formula, without a boundary integral hypothesis. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped NNReal ENNReal

variable {X Y : Set Plane}

lemma Figure.mesh_cluster (hX : Figure X) :
    ∃ μ : FiniteMeasure ℝ, MapClusterPt μ atTop (meshMeasure X) := by
  obtain ⟨C,hC⟩ := (pairing_limit hX disk_figure).bddAbove_range
  have hmem (k) : (meshMeasure X k).mass ≤ Real.toNNReal C := by
    apply NNReal.coe_le_coe.mp
    rw [mesh_mass hX]
    exact (hC (mem_range_self k)).trans (Real.le_coe_toNNReal C)
  have hc := isCompact_setOf_finiteMeasure_le_of_isCompact (Real.toNNReal C)
    (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))
  obtain ⟨μ,_,hμ⟩ := hc.exists_clusterPt (f:=map (meshMeasure X) atTop)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall fun k =>
      ⟨hmem k,mesh_outside X k⟩)))
  exact ⟨μ,hμ⟩

/-- A genuine filter of refinements converging weakly to the limit. -/
structure Flux (X : Set Plane) where
  μ : FiniteMeasure ℝ
  F : Filter ℕ
  ne : F.NeBot
  refine : F ≤ atTop
  weak : Tendsto (meshMeasure X) F (𝓝 μ)

theorem Figure.flux (hX : Figure X) : Nonempty (Flux X) := by
  obtain ⟨μ,hμ⟩ := hX.mesh_cluster
  let F := atTop ⊓ comap (meshMeasure X) (𝓝 μ)
  have he : F.NeBot := by
    unfold F
    rw [neBot_inf_comap_iff_map,inf_comm]
    exact hμ
  exact ⟨⟨μ,F,he,inf_le_left,tendsto_iff_comap.mpr inf_le_right⟩⟩

namespace Flux
variable (D : Flux X)

lemma formula (hX : Figure X) (hY : Figure Y) :
    surfaceIntegral (D.μ : Measure ℝ) Y = crossArea X Y := by
  haveI := D.ne
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (support Y)
    (support_continuous hY.compact) (boxRadius Y)
    (fun θ => support_le hY.compact hY.nonempty θ (boxRadius_contains hY.compact))
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp D.weak f
  apply tendsto_nhds_unique ht
  refine ((pairing_limit hX hY).mono_left D.refine).congr fun k => ?_
  exact (mesh_integral hX k (support Y)).symm

end Flux
end Polygon.CornerRate
