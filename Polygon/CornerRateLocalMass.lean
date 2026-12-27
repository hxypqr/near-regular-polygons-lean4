import Polygon.CornerRateLocal
import Polygon.CornerRateClip

/-! Quantitative control of all directions whose contact side lies
in a prescribed disk. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise NNReal ENNReal

variable {X : Set Plane} {x : Plane} {r : ℝ}

lemma mesh_local_mass (hX : Figure X) (hx : x ∈ X) (hr : 0 < r) (k m : ℕ) (hkm : k ≤ m) :
    (meshMeasure X m : Measure ℝ).real (localAngles X x r k) ≤
      r * pairing (meshSize m) unitDisk unitDisk := by
  classical
  let W := outer (meshSize m) X
  let Z := W ∩ closedBall x r
  have hc : IsCompact Z := (hX.mesh_compact m).inter_right isClosed_closedBall
  have hz : Z.Nonempty :=
    ⟨x,path_subset_outer hX.compact hX.nonempty _ hx,mem_closedBall_self hr.le⟩
  let U := localAngles X x r k
  rw [← integral_indicator_one (μ:=(meshMeasure X m : Measure ℝ))
    (local_open hX x r k).measurableSet,mesh_integral hX]
  apply le_trans _ (clipped_width_sum (mesh_three m) hc hz (x:=x) (r:=r) inter_subset_right)
  apply Finset.sum_le_sum
  intro i _
  by_cases h : normal i ∈ U
  · rw [Set.indicator_of_mem h,Pi.one_apply,mul_one]
    apply covered_width hX (mesh_three m) i hc hz inter_subset_left
    intro y hy he
    exact ⟨hy,ball_subset_closedBall (h y (mesh_decreasing X hkm hy) he.ge)⟩
  rw [Set.indicator_of_notMem h,mul_zero]
  exact width_nonneg hc hz (turn_mem (mesh_three m)) (turn_mem (mesh_three m)) _

lemma Flux.open_le (D : Flux X) {U : Set ℝ} (ho : IsOpen U) {c : ℝ}
    (h : ∀ᶠ m in D.F, (meshMeasure X m : Measure ℝ).real U ≤ c) :
    (D.μ : Measure ℝ) U ≤ ENNReal.ofReal c := by
  haveI := D.ne
  let B := ENNReal.ofReal c
  have hm : Tendsto (fun k => (meshMeasure X k : Measure ℝ) univ) D.F
      (𝓝 ((D.μ : Measure ℝ) univ)) := by
    have h' := (ENNReal.continuous_coe.tendsto _).comp D.weak.mass
    simpa only [Function.comp_def,FiniteMeasure.ennreal_mass] using h'
  have he : ∀ᶠ k in D.F, (meshMeasure X k : Measure ℝ) univ - B ≤
      (meshMeasure X k : Measure ℝ) Uᶜ := by
    filter_upwards [h] with k hk
    rw [measure_compl ho.measurableSet (measure_ne_top _ _)]
    apply tsub_le_tsub_left
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal hk)
  have hs := FiniteMeasure.limsup_measure_closed_le_of_tendsto D.weak ho.isClosed_compl
  have ht : Tendsto (fun k => (meshMeasure X k : Measure ℝ) univ - B) D.F
      (𝓝 ((D.μ : Measure ℝ) univ - B)) := ((ENNReal.continuous_sub_right B).tendsto _).comp hm
  have hle := (limsup_le_limsup he).trans hs
  rw [ht.limsup_eq] at hle
  have h' := tsub_le_iff_left.mp hle
  have hsub : (D.μ : Measure ℝ) univ - (D.μ : Measure ℝ) Uᶜ ≤ B :=
    tsub_le_iff_left.mpr (by simpa [add_comm] using h')
  rwa [measure_compl ho.measurableSet (measure_ne_top _ _),
    ENNReal.sub_sub_cancel (measure_ne_top _ _) (measure_mono (Set.subset_univ U))] at hsub

end Polygon.CornerRate
