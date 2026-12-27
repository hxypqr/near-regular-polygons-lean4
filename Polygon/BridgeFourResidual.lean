import Polygon.BridgeFourSupport
import Polygon.BridgeFourIndep

/-! # Independence after adjoining the transverse bridge -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

lemma Z_eq {p p' : Sample} (h : p.1.2 = p'.1.2) (h' : p.2 = p'.2) : Z p = Z p' := by
  ext t : 1
  change WithLp.toLp 2 (Cameron.loop (planar p.1) t 1,Cameron.loop (planar p.2) t) =
    WithLp.toLp 2 (Cameron.loop (planar p'.1) t 1,Cameron.loop (planar p'.2) t)
  rw [h']
  congr 2
  simp [Cameron.loop,pin,planar_apply,xy_one,h]

abbrev Other := RPath × Construction.Pair
def otherLaw := standardReal.prod standard

def remainder (a : ℝ) (w : RPath × Other) :=
  w.1 - a • radius (Z ((0,w.2.1),w.2.2))

lemma rem_eq (a : ℝ) (p : Sample) :
    remainder a (rest p.1.1,p.1.2,p.2) = residual a (b p) (Z p) := by
  rw [b_eq]
  have he : midValue (scalarLoop p.1.1) = M p.1.1 := rfl
  change rest p.1.1 - a • radius (Z ((0,p.1.2),p.2)) = _
  rw [Z_eq (p := ((0,p.1.2),p.2)) (p' := p) rfl rfl,residual,he,left]
  change -scalarLoop p.1.1 - M p.1.1 • weight - _ = _
  abel

lemma mid_eq (p : Sample) : midValue (b p) = M p.1.1 := by rw [b_eq]; rfl

theorem midpoint (l u : ℝ) (h : l ≤ u) :
    law.real ((fun ω => midValue (b ω)) ⁻¹' Ioc l u) =
      sqrt (2/π)*(∫ s in l..u, exp (-2*s^2)) := by
  simp_rw [mid_eq]
  rw [← M_interval h]
  have hp : MeasurePreserving (fun p : Sample => p.1.1) law standardReal :=
    (measurePreserving_fst (μ := standardReal) (ν := standardReal)).comp
      (measurePreserving_fst (μ := standard) (ν := standard))
  exact hp.measureReal_preimage (M.measurable measurableSet_Ioc).nullMeasurableSet

def jointSample (p : Sample) : ℝ × (RPath × Other) := (M p.1.1,rest p.1.1,p.1.2,p.2)

lemma joint_law : MeasurePreserving jointSample law
    ((standardReal.map M).prod ((standardReal.map rest).prod otherLaw)) := by
  haveI : IsProbabilityMeasure otherLaw := by unfold otherLaw; infer_instance
  haveI := Measure.isProbabilityMeasure_map M.measurable.aemeasurable (μ := standardReal)
  haveI := Measure.isProbabilityMeasure_map rest.measurable.aemeasurable (μ := standardReal)
  have h : MeasurePreserving (fun γ => (M γ,rest γ)) standardReal
      ((standardReal.map M).prod (standardReal.map rest)) :=
    ⟨M.measurable.prodMk rest.measurable,
      scalar_independent.map_prod_eq_prod_map_map M.measurable.aemeasurable rest.measurable.aemeasurable⟩
  have hp := measurePreserving_prodAssoc standardReal standardReal standard
  exact (measurePreserving_prodAssoc _ _ _).comp ((h.prod (MeasurePreserving.id otherLaw)).comp hp)

theorem independent (a : ℝ) :
    IndepFun (fun p => residual a (b p) (Z p)) (fun p => midValue (b p)) law := by
  haveI : IsProbabilityMeasure otherLaw := by unfold otherLaw; infer_instance
  haveI := Measure.isProbabilityMeasure_map M.measurable.aemeasurable (μ := standardReal)
  haveI := Measure.isProbabilityMeasure_map rest.measurable.aemeasurable (μ := standardReal)
  let μ := standardReal.map M
  let ν := (standardReal.map rest).prod otherLaw
  have hp : MeasurePreserving jointSample law (μ.prod ν) := joint_law
  have h₁ := (measurePreserving_fst (μ := μ) (ν := ν)).comp hp
  have h₂ := (measurePreserving_snd (μ := μ) (ν := ν)).comp hp
  have hi : IndepFun (Prod.fst ∘ jointSample) (Prod.snd ∘ jointSample) law := by
    apply (indepFun_iff_map_prod_eq_prod_map_map
      h₁.measurable.aemeasurable h₂.measurable.aemeasurable).mpr
    rw [h₁.map_eq,h₂.map_eq]
    exact hp.map_eq
  have hc : Continuous (remainder a) := by
    have hz : Continuous (fun w : RPath × Other => radius (Z ((0,w.2.1),w.2.2))) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (RPath × Other) × Time => ‖Z ((0,z.1.2.1),z.1.2.2) z.2‖)
      have := Z_continuous
      fun_prop
    unfold remainder
    fun_prop
  simp_rw [← rem_eq,mid_eq]
  exact (hi.comp measurable_id hc.measurable).symm

end Polygon.Hinge.Tent.FourBridge
