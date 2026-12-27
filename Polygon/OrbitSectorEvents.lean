import Polygon.OrbitSectorSplitDef

/-! # Measurability of constrained scalar bridge events and the empty grid -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

def path (h a b : ℝ) (γ : RPath) : Curve :=
  ⟨pinned h a b γ,by unfold pinned; fun_prop⟩

lemma cont_path (h : ℝ) :
    Continuous (fun q : ℝ × ℝ × RPath => path h q.1 q.2.1 q.2.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ × ℝ × RPath) × Time =>
    (1-z.2.val)*z.1.1 + z.2.val*z.1.2.1 - sqrt h * z.1.2.2 z.2)
  fun_prop

lemma meas_events {α : Type} [MeasurableSpace α] (h : ℝ) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t))
    {a b : α → ℝ} {γ : α → RPath} (ha : Measurable a) (hb : Measurable b) (hg : Measurable γ) :
    MeasurableSet {p | γ p ∈ events h (a p) (b p) I S} := by
  have hc : Measurable (fun p => path h (a p) (b p) (γ p)) :=
    (cont_path h).measurable.comp (ha.prodMk (hb.prodMk hg))
  have he : {p | γ p ∈ events h (a p) (b p) I S} =
      {p | peak (-path h (a p) (b p) (γ p)) < 0} ∩
        ⋂ t ∈ I, {p | path h (a p) (b p) (γ p) t ∈ S t} := by
    ext p
    simp only [events,mem_setOf_eq,mem_inter_iff,mem_iInter,strict_peak,
      ContinuousMap.neg_apply,neg_lt_zero]
    rfl
  rw [he]
  apply (measurableSet_lt (continuous_peak.measurable.comp hc.neg) measurable_const).inter
  apply MeasurableSet.biInter I.countable_toSet
  intro t _
  exact ((continuous_eval_const t).measurable.comp hc) (hm t)

lemma measurable_events (h a b : ℝ) (I : Finset Time)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    MeasurableSet (events h a b I S) :=
  meas_events h I hm (measurable_const (a:=a)) (measurable_const (a:=b)) measurable_id

def bare (h a b : ℝ) := {γ : RPath | ∀ t, 0 < pinned h a b γ t}

lemma bare_eq (h a b : ℝ) (S : Time → Set ℝ) : bare h a b = events h a b ∅ S := by
  ext γ
  simp [bare,events]

lemma measure_bare {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    loops.real (bare h a b) = 1 - exp (-2*a*b/h) := by
  have hm : MeasurableSet (bare h a b) := by
    rw [bare_eq _ _ _ (fun _ => univ)]
    exact measurable_events _ _ _ _ (fun _ => MeasurableSet.univ)
  rw [← loops_law.measureReal_preimage hm.nullMeasurableSet]
  exact positive_scaled ha hb hh

theorem measure_empty {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b)
    (S : Time → Set ℝ) :
    loops.real (events h a b ∅ S) = 1 - exp (-2*a*b/h) := by
  rw [← bare_eq,measure_bare hh ha hb]

end Hinge.Tent.FourBridge.Scalar
end Polygon
