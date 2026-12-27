import Polygon.SimpleBase

/-! # Positive-measure overlap after one translation

Compute the measure of pairs `(x,h)` with `x ∈ A` and `x+h ∈ B` twice.
No topological or regularity condition on the sign sets is needed.
-/

noncomputable section
namespace Polygon
namespace Strict
open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem shifted_overlap {A B : Set Plane} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : 0 < volume A) (hb' : 0 < volume B) :
    ∃ h : Plane, 0 < volume {x | x ∈ A ∧ x+h ∈ B} := by
  let S : Set (Plane × Plane) := {p | p.1 ∈ A ∧ p.1 + p.2 ∈ B}
  have hS : MeasurableSet S :=
    (ha.preimage measurable_fst).inter (hb.preimage (measurable_fst.add measurable_snd))
  have hf (x : Plane) :
      volume (Prod.mk x ⁻¹' S) = A.indicator (fun _ => volume B) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,show Prod.mk x ⁻¹' S = (fun h => x+h) ⁻¹' B by
        ext h; simp [S,hx]]
      exact (measurePreserving_add_left volume x).measure_preimage hb.nullMeasurableSet
    · rw [indicator_of_notMem hx,show Prod.mk x ⁻¹' S = ∅ by ext h; simp [S,hx],measure_empty]
  have hp : 0 < ((volume : Measure Plane).prod volume) S := by
    rw [Measure.prod_apply hS]
    simp_rw [hf]
    rw [lintegral_indicator ha,setLIntegral_const]
    exact ENNReal.mul_pos hb'.ne' ha'.ne'
  by_contra! hn
  have hz (h : Plane) : volume ((fun x => (x,h)) ⁻¹' S) = 0 := le_antisymm (hn h) bot_le
  rw [Measure.prod_apply_symm hS] at hp
  simp only [hz,lintegral_zero,lt_self_iff_false] at hp

theorem crossing_of_signs (K : Body) (z : Scalar)
    (hp : 0 < volume {x | x ∈ interior K.pts ∧ 0 < z x})
    (hn : 0 < volume {x | x ∈ interior K.pts ∧ z x < 0}) :
    ∃ h, 0 < volume (crossing K z h) := by
  have hm := (Lp.stronglyMeasurable z).measurable
  obtain ⟨h,hh⟩ := shifted_overlap
    (isOpen_interior.measurableSet.inter (measurableSet_lt measurable_const hm))
    (isOpen_interior.measurableSet.inter (measurableSet_lt hm measurable_const)) hp hn
  exact ⟨h,hh.trans_le (measure_mono fun x hx => ⟨hx.1.1,hx.2.1,hx.1.2,hx.2.2⟩)⟩

/-- A nonzero, zero-mean L² function supported in the open domain must
take both signs there on sets of positive measure. -/
theorem signs_of_mean_zero {K : Body} {z : Scalar} (hn : ‖z‖ = 1)
    (hm : (∫ x in interior K.pts, z x) = 0)
    (hs : ∀ᵐ x ∂volume, x ∉ interior K.pts → z x = 0) :
    0 < volume {x | x ∈ interior K.pts ∧ 0 < z x} ∧
    0 < volume {x | x ∈ interior K.pts ∧ z x < 0} := by
  let U := interior K.pts
  have hU : MeasurableSet U := isOpen_interior.measurableSet
  letI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact measure_lt_top_of_subset interior_subset K.compact.measure_ne_top⟩
  have hi : IntegrableOn (fun x => z x) U :=
    ((Lp.memLp z).restrict U).integrable (by norm_num)
  have hne (h : (fun x => z x) =ᵐ[volume.restrict U] 0) : False := by
    have hz : z = 0 := by
      apply Lp.ext
      filter_upwards [(ae_restrict_iff' hU).mp h,hs,Lp.coeFn_zero ℝ 2 (volume : Measure Plane)]
        with x hx hx' h0
      rw [h0]
      by_cases hxU : x ∈ U
      · exact hx hxU
      · exact hx' hxU
    simp [hz] at hn
  constructor
  · by_contra! hp
    have h : 0 ≤ᵐ[volume.restrict U] fun x => -z x := by
      apply (ae_restrict_iff' hU).mpr
      have h' : ∀ᵐ x ∂volume, ¬(x ∈ U ∧ 0 < z x) := by
        rw [ae_iff]
        simpa only [not_not] using le_antisymm hp bot_le
      filter_upwards [h'] with x hx hxU
      exact neg_nonneg.mpr (le_of_not_gt fun hx' => hx ⟨hxU,hx'⟩)
    have hz := (integral_eq_zero_iff_of_nonneg_ae h hi.neg).mp
      (by rw [integral_neg]; exact neg_eq_zero.mpr hm)
    apply hne
    filter_upwards [hz] with x hx
    exact neg_eq_zero.mp hx
  · by_contra! hp
    have h : 0 ≤ᵐ[volume.restrict U] fun x => z x := by
      apply (ae_restrict_iff' hU).mpr
      have h' : ∀ᵐ x ∂volume, ¬(x ∈ U ∧ z x < 0) := by
        rw [ae_iff]
        simpa only [not_not] using le_antisymm hp bot_le
      filter_upwards [h'] with x hx hxU
      exact le_of_not_gt fun hx' => hx ⟨hxU,hx'⟩
    exact hne ((integral_eq_zero_iff_of_nonneg_ae h hi).mp hm)

end Strict
end Polygon
