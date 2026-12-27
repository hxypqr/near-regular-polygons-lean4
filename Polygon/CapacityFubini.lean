import Polygon.CapacityLayer
import Polygon.Hinge

/-! The hinge representation integrated against a signed continuous
test. Integrability is measured against the weighted side density. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set Filter

variable {h w : ℝ → ℝ}

lemma integrated_hinge (w : ℝ → ℝ) {a : ℝ} (ha : a ∈ Icc 0 edge) :
    (∫ x in Ioc (0:ℝ) edge, w x * max (a-x) 0) = Hinge.normFactor w a := by
  have hs : Ioc (0:ℝ) a ⊆ Ioc 0 edge := Ioc_subset_Ioc le_rfl ha.2
  unfold Hinge.normFactor
  rw [intervalIntegral.integral_of_le ha.1,
    ← Measure.restrict_restrict_of_subset (μ := volume) hs,
    ← integral_indicator (f := fun x => (a-x)*w x) (μ := volume.restrict (Ioc (0:ℝ) edge)) (s := Ioc (0:ℝ) a) measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  by_cases h : x ≤ a
  · rw [indicator_of_mem (show x ∈ Ioc 0 a from ⟨hx.1,h⟩),
      max_eq_left (sub_nonneg.mpr h),mul_comm]
  · rw [indicator_of_notMem (show x ∉ Ioc 0 a from fun h' => h h'.2),
      max_eq_right (sub_nonpos.mpr (not_le.mp h).le),mul_zero]

lemma product_integrable (H : Profile h)
    (hw : ContinuousOn w (Icc 0 edge))
    (hi : IntegrableOn (fun x => w x * h x) (Ioc 0 edge)) :
    Integrable (fun p : ℝ × ℝ => w p.1 * max (knot h p.2 - p.1) 0)
      ((volume.restrict (Ioc (0:ℝ) edge)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm : Measurable (fun p : ℝ × ℝ => max (knot h p.2 - p.1) 0) :=
    (((knot_anti h).measurable.comp measurable_snd).sub measurable_fst).max measurable_const
  have hs : AEStronglyMeasurable w (volume.restrict (Ioc (0:ℝ) edge)) := (hw.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (integrable_prod_iff (hs.comp_fst.mul hm.aestronglyMeasurable)).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (kernel_integrable H hx).const_mul (w x)
  · apply hi.norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change ‖w x * h x‖ = ∫ t in Ioi (0:ℝ), ‖w x * max (knot h t-x) 0‖
    rw [norm_mul,Real.norm_of_nonneg (H.nonneg _ hx),representation H hx,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul,Real.norm_of_nonneg (le_max_right _ _)]

theorem combine (H : Profile h)
    (hw : ContinuousOn w (Icc 0 edge))
    (hi : IntegrableOn (fun x => w x * h x) (Ioc 0 edge)) :
    IntegrableOn (fun t => Hinge.normFactor w (knot h t)) (Ioi (0:ℝ)) ∧
      (∫ x in Ioc (0:ℝ) edge, w x * h x) =
        ∫ t in Ioi (0:ℝ), Hinge.normFactor w (knot h t) := by
  have hp := product_integrable H hw hi
  have he (t : ℝ) := integrated_hinge w (knot_mem h t)
  constructor
  · exact hp.integral_prod_right.congr (Eventually.of_forall he)
  · simp_rw [← he]
    rw [← integral_integral_swap (f := fun x t => w x * max (knot h t-x) 0) hp]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [integral_const_mul,representation H hx]

end Polygon.Capacity.Side
