import Polygon.OrbitSectorRadialPieces
import Polygon.OrbitSectorRecursion

/-! # Radial observations of three independent pinned loops -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Radial
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma eval_continuous (t : Time) : Continuous (fun γ => eval γ t) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane).symm.continuous.comp
    (((continuous_eval_const t).comp continuous_fst).prodMk
      ((continuous_eval_const t).comp (planar.continuous.comp continuous_snd)))

lemma meas_events {α : Type} [MeasurableSpace α] (h : ℝ) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t))
    {a b : α → Space} {γ : α → Other} (ha : Measurable a) (hb : Measurable b)
    (hg : Measurable γ) : MeasurableSet {p | γ p ∈ events h (a p) (b p) I S} := by
  change MeasurableSet {p | ∀ t ∈ I, ‖pinned h (a p) (b p) (γ p) t‖ ∈ S t}
  simp only [setOf_forall]
  apply MeasurableSet.biInter I.countable_toSet
  intro t _
  have hc : Measurable (fun p => eval (γ p) t) := (eval_continuous t).measurable.comp hg
  have he : Measurable (fun p => ‖pinned h (a p) (b p) (γ p) t‖) := by unfold pinned; fun_prop
  exact he (hm t)

lemma measurable_events (h : ℝ) (u v : Space) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    MeasurableSet (events h u v I S) :=
  meas_events h I hm (measurable_const (a:=u)) (measurable_const (a:=v)) measurable_id

lemma events_meas_left (h : ℝ) (v : Space) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) :
    Measurable (fun w => loops.real (events h w v I S)) := by
  have H : MeasurableSet {p : Space × Other | p.2 ∈ events h p.1 v I S} :=
    meas_events h I hm measurable_fst measurable_const measurable_snd
  exact (measurable_measure_prodMk_left H).ennreal_toReal

theorem measure_empty (h : ℝ) (u v : Space) (S : Time → Set ℝ) :
    loops.real (events h u v ∅ S) = 1 := by
  simp [events]

variable (c : Scalar.Cut) {h : ℝ} {u v : Space}

def splitSet (h : ℝ) (u v : Space) (I : Finset Time) (S : Time → Set ℝ) : Set (Triple × Other) :=
  {p | ‖mid c h u v (pack p.1)‖ ∈ S c.point ∧
    p.2 ∈ events (h*c.b) (mid c h u v (pack p.1)) v I (S ∘ c.after)}

lemma split_meas (I : Finset Time) {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    MeasurableSet (splitSet c h u v I S) := by
  have hp : Measurable pack := preserves.measurable
  have he : Measurable (fun p : Triple × Other => mid c h u v (pack p.1)) := by unfold mid; fun_prop
  exact (he.norm (hm c.point)).inter
    (meas_events _ I (S:=S ∘ c.after) (fun _ => hm _) he measurable_const measurable_snd)

lemma observation_iff (hh : 0 < h) (u v : Space) (I : Finset Time)
    (S : Time → Set ℝ) (γ : Other) :
    looped γ ∈ events h u v (insert c.point (I.image c.after)) S ↔
      (midpoint c γ,second c γ) ∈ splitSet c h u v I S := by
  simp only [events,mem_setOf_eq,Finset.forall_mem_insert,Finset.forall_mem_image,splitSet,
    Function.comp_apply,pinned_mid c hh,pinned_second c hh]

def weight (h : ℝ) (v : Space) (I : Finset Time) (S : Time → Set ℝ) (w : Space) : ℝ :=
  {w : Space | ‖w‖ ∈ S c.point}.indicator
    (fun w => loops.real (events (h*c.b) w v I (S ∘ c.after))) w

lemma weight_meas (h : ℝ) (v : Space) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    Measurable (weight c h v I S) :=
  (events_meas_left _ _ _ (S:=S ∘ c.after) (fun _ => hm _)).indicator
    (measurable_norm (hm c.point))

theorem recurse (hh : 0 < h) (u v : Space) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) :
    loops.real (events h u v (insert c.point (I.image c.after)) S) =
      ∫ z, weight c h v I S (mid c h u v (pack z)) ∂normal := by
  have he : looped ⁻¹' events h u v (insert c.point (I.image c.after)) S =
      (fun γ => (midpoint c γ,second c γ)) ⁻¹' splitSet c h u v I S :=
    Set.ext (observation_iff c hh u v I S)
  rw [← looped_law.measureReal_preimage (measurable_events _ _ _ _ hm).nullMeasurableSet,he,
    (second_law c).measureReal_preimage (split_meas c I hm).nullMeasurableSet,
    Scalar.prob_prod (split_meas c I hm)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases ht : ‖mid c h u v (pack z)‖ ∈ S c.point
  · have hs : Prod.mk z ⁻¹' splitSet c h u v I S =
        events (h*c.b) (mid c h u v (pack z)) v I (S ∘ c.after) :=
      Set.ext fun _ => and_iff_right ht
    rw [hs,weight,indicator_of_mem (show _ ∈ {w : Space | ‖w‖ ∈ S c.point} from ht)]
  have hs : Prod.mk z ⁻¹' splitSet c h u v I S = ∅ :=
    eq_empty_of_forall_notMem fun _ h => ht h.1
  rw [hs,weight,indicator_of_notMem (show mid c h u v (pack z) ∉
    {w : Space | ‖w‖ ∈ S c.point} from ht),measureReal_empty]

end Hinge.Tent.FourBridge.Radial
end Polygon
