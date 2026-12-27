import Polygon.OrbitSectorRadialEvents
import Polygon.OrbitSectorRadialFactor

/-! # First radial observation with Lebesgue transition density -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Radial
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma events_meas (h : ℝ) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) :
    Measurable (fun p : Space × Space => loops.real (events h p.1 p.2 I S)) := by
  have H : MeasurableSet {p : (Space × Space) × Other | p.2 ∈ events h p.1.1 p.1.2 I S} :=
    meas_events h I hm measurable_fst.fst measurable_fst.snd measurable_snd
  exact (measurable_measure_prodMk_left H).ennreal_toReal

lemma events_meas_right (h : ℝ) (u : Space) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) :
    Measurable (fun v => loops.real (events h u v I S)) := by
  have H : MeasurableSet {p : Space × Other | p.2 ∈ events h u p.1 I S} :=
    meas_events h I hm measurable_const measurable_fst measurable_snd
  exact (measurable_measure_prodMk_left H).ennreal_toReal

lemma events_integrable {h : ℝ} (hh : 0 < h) (v : Space) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    Integrable (fun w => g h (w-v) * loops.real (events h w v I S)) := by
  refine ((integrable_g hh).comp_sub_right v).mul_bdd (c:=1)
    (events_meas_left h v I hm).aestronglyMeasurable (ae_of_all _ fun _ => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

variable (c : Scalar.Cut) {h : ℝ}

theorem recurse_integrable (hh : 0 < h) (u v : Space) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    IntegrableOn (fun w => g (h*c.a) (u-w) *
      (g (h*c.b) (w-v) * loops.real (events (h*c.b) w v I (S ∘ c.after))))
        {w : Space | ‖w‖ ∈ S c.point} := by
  apply Integrable.integrableOn
  have hm' := events_integrable (mul_pos hh c.hb) v I (S:=S ∘ c.after) (fun _ => hm _)
  refine hm'.bdd_mul (c:=((sqrt (2*π*(h*c.a)))⁻¹)^3) (by unfold g; fun_prop)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (g_nonneg _ _)]
  exact g_bound (mul_pos hh c.ha) (u-w)

theorem recurse_real (hh : 0 < h) (u v : Space) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    g h (u-v) * loops.real (events h u v (insert c.point (I.image c.after)) S) =
      ∫ w in {w : Space | ‖w‖ ∈ S c.point}, g (h*c.a) (u-w) *
        (g (h*c.b) (w-v) * loops.real (events (h*c.b) w v I (S ∘ c.after))) := by
  have hm' : Measurable (fun z => weight c h v I S (mid c h u v z)) :=
    (weight_meas c h v I hm).comp (show Measurable (mid c h u v) by unfold mid; fun_prop)
  rw [recurse c hh u v I hm,normal_integral _ hm',← integral_const_mul,
    ← integral_indicator (show MeasurableSet {w : Space | ‖w‖ ∈ S c.point} from measurable_norm (hm c.point))]
  conv_rhs => rw [mid_integral c hh u v]
  apply integral_congr_ae
  filter_upwards with z
  unfold weight
  by_cases hz : mid c h u v z ∈ {w : Space | ‖w‖ ∈ S c.point}
  · rw [indicator_of_mem hz,indicator_of_mem hz,← mul_assoc (g h _),← factor c hh]
    ring
  rw [indicator_of_notMem hz,indicator_of_notMem hz]
  ring

end Hinge.Tent.FourBridge.Radial
end Polygon
