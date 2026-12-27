import Polygon.BridgeOriented

/-! # Removing the independent horizontal bridge

The positive-height comparison for all polygonal survival sets follows
by disintegrating with respect to the horizontal coordinate. The scalar
statement concerns only the law of the radial path. -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

variable {n : ℕ} [NeZero n] {R : Body}

open scoped ENNReal

abbrev RadialSample := Other × ℝ
def radialLaw := otherLaw.prod uniform
instance radialLaw_prob : IsProbabilityMeasure radialLaw := by
  unfold radialLaw otherLaw
  infer_instance

def separate (p : Ω) : RPath × RadialSample := (p.1.1.1,(p.1.1.2,p.1.2),p.2)
def transverseHeight (ε : ℝ) (p : RadialSample) : Curve := height ε (((0,p.1.1),p.1.2),p.2)

lemma separate_law : MeasurePreserving separate measure (standardReal.prod radialLaw) := by
  haveI : IsProbabilityMeasure otherLaw := by unfold otherLaw; infer_instance
  have hp := measurePreserving_prodAssoc standardReal standardReal standard
  exact (measurePreserving_prodAssoc standardReal otherLaw uniform).comp
    (hp.prod (MeasurePreserving.id uniform))

lemma transverse_eq (ε : ℝ) (p : Ω) : transverseHeight ε (separate p).2 = height ε p := by
  have he := Z_eq (p := ((0,p.1.1.2),p.1.2)) (p' := p.1) rfl rfl
  unfold transverseHeight separate height
  dsimp only
  rw [he]
  rfl

lemma transverse_meas (ε : ℝ) : Measurable (transverseHeight ε) := by
  exact ((joint 3).meas_Y ε).comp (show Measurable (fun p : RadialSample =>
    ((((0 : RPath),p.1.1),p.1.2),p.2)) by fun_prop)

lemma vertical_meas (ε : ℝ) : Measurable (vertical ε) :=
  (show Continuous (vertical ε) from continuous_const.sub scalarLoop.continuous).measurable

def PositiveBridge : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : Set Curve, MeasurableSet A →
    standardReal.real {γ | peak (scalarLoop γ) < ε ∧ vertical ε γ ∈ A} =
      (1-exp (-2*ε^2)) * radialLaw.real (transverseHeight ε ⁻¹' A)

theorem PositiveBridge.conditioned (h : PositiveBridge) : Conditioned := by
  intro ε hε A hA
  let S := {p : RPath × RadialSample | (scalarLoop p.1,transverseHeight ε p.2) ∈ A}
  have hm : MeasurableSet S :=
    ((scalarLoop.measurable.comp measurable_fst).prodMk
      ((transverse_meas ε).comp measurable_snd)) hA
  have he : {p : Ω | (b p.1,height ε p) ∈ A} = separate ⁻¹' S := by
    ext p
    change (b p.1,height ε p) ∈ A ↔
      (scalarLoop (separate p).1,transverseHeight ε (separate p).2) ∈ A
    rw [b_eq,transverse_eq]
    rfl
  have ha : MeasurableSet (Above ε A) :=
    (measurableSet_lt ((continuous_peak.comp scalarLoop.continuous).measurable.comp
      measurable_snd) measurable_const).inter
      (((scalarLoop.measurable.comp measurable_fst).prodMk
        ((vertical_meas ε).comp measurable_snd)) hA)
  have hn : 0 ≤ 1-exp (-2*ε^2) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  rw [he,separate_law.measureReal_preimage hm.nullMeasurableSet,Measure.real_def,
    Measure.real_def,← ENNReal.toReal_ofReal hn,← ENNReal.toReal_mul]
  congr 1
  unfold standard
  rw [Measure.prod_apply ha,Measure.prod_apply hm,← lintegral_const_mul'
    _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun γ => ?_
  have hv := congrArg ENNReal.ofReal
    (h ε hε _ ((measurable_const (a := scalarLoop γ) |>.prodMk measurable_id) hA))
  rw [Measure.real_def,Measure.real_def,ENNReal.ofReal_mul hn,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at hv
  exact hv

end Polygon.Hinge.Tent.FourBridge
