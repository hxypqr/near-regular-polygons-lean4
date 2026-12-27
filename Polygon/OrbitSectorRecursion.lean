import Polygon.OrbitSectorSplit
import Polygon.OrbitSectorObservation

/-! # First-observation recursion of a killed scalar bridge -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

lemma prob_prod {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U : Set (X × Y)} (hm : MeasurableSet U) :
    (μ.prod ν).real U = ∫ x, ν.real (Prod.mk x ⁻¹' U) ∂μ := by
  have hi : Integrable (U.indicator (1 : X × Y → ℝ)) (μ.prod ν) :=
    (integrable_const (1:ℝ)).indicator hm
  rw [← integral_indicator_one hm,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_indicator_one (hm.preimage (measurable_const.prodMk measurable_id :
    Measurable (Prod.mk x)))]
  rfl

variable (c : Cut) {h a b : ℝ}

theorem split_probability (hh : 0 < h) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) :
    loops.real (events h a b (insert c.point (I.image c.after)) S) =
    ((gaussianReal 0 1).prod (loops.prod loops)).real (splitSet c h a b I S) := by
  rw [← loops_law.measureReal_preimage (measurable_events _ _ _ _ hm).nullMeasurableSet,
    ← (split_law c).measureReal_preimage (split_meas c I hm).nullMeasurableSet]
  congr 1
  ext γ
  exact observation_iff c hh I S γ

theorem recurse (hh : 0 < h) (ha : 0 < a) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) :
    loops.real (events h a b (insert c.point (I.image c.after)) S) =
      ∫ z, firstWeight c h a b I S z ∂gaussianReal 0 1 := by
  rw [split_probability c hh I hm,prob_prod (split_meas c I hm)]
  exact integral_congr_ae (Eventually.of_forall (section_weight c hh ha I S))

lemma firstWeight_meas (hh : 0 < h) (ha : 0 < a) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) : Measurable (firstWeight c h a b I S) := by
  rw [show firstWeight c h a b I S = _ from (funext (section_weight c hh ha I S)).symm]
  exact (measurable_measure_prodMk_left (split_meas c I hm)).ennreal_toReal

lemma firstWeight_bound (hh : 0 < h) (ha : 0 < a) (I : Finset Time) (S : Time → Set ℝ) (z : ℝ) :
    firstWeight c h a b I S z ∈ Icc (0:ℝ) 1 := by
  rw [← section_weight c hh ha I S]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

end Hinge.Tent.FourBridge.Scalar
end Polygon
