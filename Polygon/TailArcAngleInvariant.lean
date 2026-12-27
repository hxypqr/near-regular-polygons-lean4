import Polygon.TailArcAngleLimit

/-! Congruence of marked hulls gives invariance of every coefficient.
The angular expectation is uniquely determined by the heat trace, without
any assumption about the explicit numerical value of the angle term. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Filter Topology Real CornerRate Tangential OrbitMark OrbitFactor
open MeasureTheory Erosion
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
variable {n : ℕ} [NeZero n] {R : Body}


lemma area_of_congruent {P Q : Body} (h : Congruent P Q) : area P = area Q := by
  obtain ⟨e,he⟩ := h
  rw [area, area, ← he, isometry_area]

lemma perimeter_of_congruent {P Q : Body} (h : Congruent P Q) :
    perimeter P = perimeter Q := by
  obtain ⟨e,he⟩ := h
  have h' : e '' frontier P.pts = frontier Q.pts := by
    rw [← he]
    exact e.toHomeomorph.image_frontier _
  symm
  rw [perimeter, Measure.real, ← h', e.hausdorffMeasure_image, perimeter, Measure.real]

lemma twoTerms_of_congruent {P Q : Body} (h : Congruent P Q) :
    twoTerms P = twoTerms Q := by
  funext t
  rw [twoTerms, twoTerms, heat, heat, eigen_congr h, area_of_congruent h,
    perimeter_of_congruent h]

theorem area_invariant (hn : 3 ≤ n) (hR : Regular n R) (g : DihedralGroup n)
    (p : space n) : area (body hn hR (OrbitMark.action n g p)) = area (body hn hR p) :=
  (area_of_congruent (body_congr hn hR p g)).symm

theorem perimeter_invariant (hn : 3 ≤ n) (hR : Regular n R) (g : DihedralGroup n)
    (p : space n) :
    perimeter (body hn hR (OrbitMark.action n g p)) = perimeter (body hn hR p) :=
  (perimeter_of_congruent (body_congr hn hR p g)).symm

theorem NormalData.twoTerms_limit {K : Body} {p : space n} (h : NormalData K p) :
    Tendsto (twoTerms K) (𝓝[>] 0) (𝓝 (angleMean p)) := by
  have ht : Tendsto (fun t : ℝ => √(2*t)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (ht'.const_mul 2).sqrt
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact show 0 < √(2*t) by positivity
  apply (h.angle_limit.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Function.comp_apply, scale_bridge (by positivity) K, sq_sqrt (by positivity),
    mul_div_cancel_left₀ _ (by positivity : (2:ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)]

lemma action_zero_limit (g : DihedralGroup n) :
    Tendsto (OrbitMark.action n g) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh : (fun x : space n => ‖OrbitMark.action n g x‖) = fun x => ‖x‖ :=
    funext (OrbitMark.orthogonal n g)
  change Tendsto (fun x : space n => ‖OrbitMark.action n g x‖) (𝓝 0) (𝓝 0)
  rw [hh]
  exact tendsto_zero_iff_norm_tendsto_zero.mp tendsto_id

theorem angleMean_invariant (hn : 3 ≤ n) (hR : Regular n R) (g : DihedralGroup n) :
    ∀ᶠ p in 𝓝 (0 : space n), angleMean (OrbitMark.action n g p) = angleMean p := by
  filter_upwards [normal_data hn hR, (action_zero_limit g).eventually (normal_data hn hR)]
    with p hp hq
  have h := hq.twoTerms_limit
  rw [← twoTerms_of_congruent (body_congr hn hR p g)] at h
  exact tendsto_nhds_unique h hp.twoTerms_limit

theorem angleCoeff_invariant (hn : 3 ≤ n) (hR : Regular n R) (hc : ClassicalPolygon)
    (g : DihedralGroup n) :
    ∀ᶠ p in 𝓝 (0 : space n), angleCoeff (OrbitMark.action n g p) = angleCoeff p := by
  filter_upwards [angleMean_invariant hn hR g, angle_identify hn hc,
    (action_zero_limit g).eventually (angle_identify hn hc)] with p he hi hj
  exact hj.symm.trans (he.trans hi)

end Polygon.Tail.Fan
