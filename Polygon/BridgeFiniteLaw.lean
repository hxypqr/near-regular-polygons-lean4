import Polygon.BridgeWindows
import Polygon.OrbitSectorSplitDef
import Polygon.OrbitSectorConditioned

/-! # Reduction of the conditioning law to finite interior observations -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

variable {n : ℕ} [NeZero n] {R : Body}

open scoped ENNReal

def FiniteBridge : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (I : Finset Time) (S : Time → Set ℝ),
    (∀ t ∈ I, t ∈ Ioo start finish) → (∀ t, MeasurableSet (S t)) →
    Scalar.loops.real (Scalar.events 1 ε ε I S) =
      (1-exp (-2*ε^2)) * radialLaw.real (transverseHeight ε ⁻¹' window I S)

def strictPositive (ε : ℝ) := {γ : RPath | peak (scalarLoop γ) < ε}

lemma positive_meas (ε : ℝ) : MeasurableSet (strictPositive ε) :=
  (isOpen_lt (continuous_peak.comp scalarLoop.continuous) continuous_const).measurableSet

lemma scalar_event_eq (ε : ℝ) (I : Finset Time) (S : Time → Set ℝ) :
    (scalarLoop ⁻¹' Scalar.events 1 ε ε I S) =
    {γ : RPath | peak (scalarLoop γ) < ε ∧ vertical ε γ ∈ window I S} := by
  ext γ
  have h (t : Time) : Scalar.pinned 1 ε ε (scalarLoop γ) t = ε - scalarLoop γ t := by
    rw [Scalar.pinned,sqrt_one]
    ring
  simp only [mem_preimage,Scalar.events,mem_setOf_eq,h,sub_pos,strict_peak,window,
    vertical,ContinuousMap.sub_apply,ContinuousMap.const_apply]

lemma scalar_event_meas (ε : ℝ) (I : Finset Time) {S : Time → Set ℝ}
    (hS : ∀ t, MeasurableSet (S t)) :
    MeasurableSet (Scalar.events 1 ε ε I S) := by
  have he : Scalar.events 1 ε ε I S =
      {γ : Curve | peak γ < ε} ∩ ((fun γ => ContinuousMap.const Time ε - γ) ⁻¹' window I S) := by
    ext γ
    have h (t : Time) : Scalar.pinned 1 ε ε γ t = ε - γ t := by
      rw [Scalar.pinned,sqrt_one]
      ring
    simp only [Scalar.events,mem_setOf_eq,h,sub_pos,strict_peak,window,mem_inter_iff,mem_preimage,
      ContinuousMap.sub_apply,ContinuousMap.const_apply]
  rw [he]
  exact (isOpen_lt continuous_peak continuous_const).measurableSet.inter
    ((continuous_const.sub continuous_id).measurable (measurable_window hS I))

theorem FiniteBridge.positive_bridge_law (h : FiniteBridge) : PositiveBridge := by
  intro ε hε A hA
  let r := 1-exp (-2*ε^2)
  have hr : 0 ≤ r := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  have he : (standardReal.restrict (strictPositive ε)).map (vertical ε) =
      ENNReal.ofReal r • radialLaw.map (transverseHeight ε) := by
    apply windows_ext
    intro I S hI hS
    have hm := measurable_window hS I
    rw [Measure.map_apply (vertical_meas ε) hm,Measure.restrict_apply
      ((vertical_meas ε) hm),inter_comm,Measure.smul_apply,smul_eq_mul,
      Measure.map_apply (transverse_meas ε) hm]
    have hs := h ε hε I S hI hS
    rw [← Scalar.loops_law.measureReal_preimage (scalar_event_meas ε I hS).nullMeasurableSet,
      scalar_event_eq] at hs
    have hl := congrArg ENNReal.ofReal hs
    rw [Measure.real_def,Measure.real_def,ENNReal.ofReal_mul hr,
      ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at hl
    exact hl
  have hs := congrArg (fun μ : Measure Curve => (μ A).toReal) he
  rw [Measure.map_apply (vertical_meas ε) hA,Measure.restrict_apply ((vertical_meas ε) hA),
    inter_comm,Measure.smul_apply,smul_eq_mul,Measure.map_apply (transverse_meas ε) hA,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hr] at hs
  exact hs

end Polygon.Hinge.Tent.FourBridge
