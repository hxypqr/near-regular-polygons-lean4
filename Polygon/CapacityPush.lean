import Polygon.CapacityFubini

/-! Push forward the positive layers to their knot positions. Zero
length layers are discarded before adding any vertex atom. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set Filter

variable {h w : ℝ → ℝ}

def active (h : ℝ → ℝ) := {t : ℝ | 0 < knot h t}
def layers (h : ℝ → ℝ) : Measure ℝ :=
  ((volume.restrict (Ioi (0:ℝ))).restrict (active h)).map (knot h)

lemma active_measurable (h : ℝ → ℝ) : MeasurableSet (active h) :=
  measurableSet_lt measurable_const (knot_anti h).measurable

def test (w : ℝ → ℝ) (z a : ℝ) :=
  if a ∈ Ioc 0 edge then Hinge.normFactor w a else z

lemma test_measurable (hw : ContinuousOn w (Icc 0 edge)) (z : ℝ) : Measurable (test w z) := by
  let g : ℝ → ℝ := fun x => if x ∈ Icc 0 edge then w x else 0
  have hg : Measurable g :=
    ContinuousOn.measurable_piecewise hw continuousOn_const measurableSet_Icc
  have hp : Measurable (fun p : ℝ × ℝ => g p.2 * max (p.1-p.2) 0) :=
    (hg.comp measurable_snd).mul ((measurable_fst.sub measurable_snd).max measurable_const)
  have hint : Measurable (fun a => ∫ x in Ioc (0:ℝ) edge, g x * max (a-x) 0) :=
    hp.stronglyMeasurable.integral_prod_right'.measurable
  suffices test w z = fun a => if a ∈ Ioc 0 edge then
      (∫ x in Ioc (0:ℝ) edge, g x * max (a-x) 0) else z by
    rw [this]
    exact Measurable.ite measurableSet_Ioc hint measurable_const
  funext a
  unfold test
  split_ifs with ha
  · rw [← integrated_hinge w (Ioc_subset_Icc_self ha)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [show g x = w x from if_pos (Ioc_subset_Icc_self hx)]
  · rfl

theorem layer_integral (H : Profile h) (hw : ContinuousOn w (Icc 0 edge))
    (hi : IntegrableOn (fun x => w x * h x) (Ioc 0 edge)) (z : ℝ) :
    Integrable (test w z) (layers h) ∧
    (∫ a, test w z a ∂(layers h)) = ∫ x in Ioc (0:ℝ) edge, w x * h x := by
  obtain ⟨hi',he⟩ := combine H hw hi
  let μ := volume.restrict (Ioi (0:ℝ))
  have hm := (test_measurable hw z).aestronglyMeasurable (μ := layers h)
  have hk := (knot_anti h).measurable
  have hpoint : (test w z ∘ knot h) =ᵐ[μ.restrict (active h)]
      (fun t => Hinge.normFactor w (knot h t)) := by
    filter_upwards [ae_restrict_mem (active_measurable h)] with t ht
    exact if_pos (show knot h t ∈ Ioc 0 edge from ⟨ht,(knot_mem h t).2⟩)
  constructor
  · rw [layers,integrable_map_measure hm hk.aemeasurable]
    exact hi'.integrableOn.congr hpoint.symm
  · rw [layers,integral_map hk.aemeasurable hm,he]
    refine (integral_congr_ae hpoint).trans ?_
    rw [← integral_indicator (active_measurable h)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ active h
    · rw [indicator_of_mem ht]
    · have hz := le_antisymm (not_lt.mp (show ¬ 0 < knot h t from ht)) (knot_mem h t).1
      rw [indicator_of_notMem ht]
      dsimp only
      rw [hz,Hinge.normFactor,intervalIntegral.integral_same]

end Polygon.Capacity.Side
