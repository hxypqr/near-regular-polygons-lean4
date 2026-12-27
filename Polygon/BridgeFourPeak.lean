import Polygon.BridgeFourProjection
import Polygon.BridgeFourMid
import Polygon.CornerRateKernelTheorem

/-! # One-dimensional tests of the pinned four-dimensional path -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Filter Topology Metric Real CornerRate Construction Tangential
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

lemma scalar_tail (s : ℝ) (hs : 0 < s) :
    standardReal.real {γ | s < peak (scalarLoop γ)} = exp (-2*s^2) := by
  have h₁ := standardProjection CornerRate.Kernel.heat_diagonal 0 s hs
  have h₀ : ∀ᵐ p ∂standard, planar p start = 0 :=
    (standardBrownian CornerRate.Kernel.heat_diagonal).wiener.start
  have hmeas : MeasurableSet {γ | s < peak (scalarLoop γ)} :=
    (isOpen_lt continuous_const (continuous_peak.comp scalarLoop.continuous)).measurableSet
  rw [← (measurePreserving_fst (μ := standardReal) (ν := standardReal)).measureReal_preimage
    hmeas.nullMeasurableSet,← h₁]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h₀] with p hp
  apply propext
  change s < sSup (range (scalarLoop p.1)) ↔
    s < sSup (face 0 '' range (pin (planar p)))
  rw [← range_comp]
  have he : face 0 ∘ pin (planar p) = scalarLoop p.1 := by
    funext t
    have hz := congrArg (fun z : Plane => z 0) hp
    simp only [planar_apply,xy_zero,PiLp.zero_apply] at hz
    simp [Function.comp_apply,face,pin,scalarLoop_apply,planar_apply,xy_zero,hz,
      show endpoint = finish from rfl]
  rw [he]

lemma scalar_ge (s : ℝ) (hs : 0 < s) :
    standardReal.real {γ | s ≤ peak (scalarLoop γ)} = exp (-2*s^2) := by
  refine le_antisymm ?_ ?_
  · have hc : Continuous (fun r : ℝ => exp (-2*r^2)) := by fun_prop
    refine ge_of_tendsto (hc.continuousWithinAt (s := Iio s) (x := s)) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
      with r (hr : r < s) (hr' : 0 < r)
    rw [← scalar_tail r hr']
    exact measureReal_mono (fun _ h => hr.trans_le h) (measure_ne_top _ _)
  · rw [← scalar_tail s hs]
    exact measureReal_mono (fun γ (h : s < peak (scalarLoop γ)) => (show s ≤ peak (scalarLoop γ) from h.le)) (measure_ne_top _ _)

def W (p : Sample) (t : Time) : Ambient := WithLp.toLp 2 (position (paths p) t)

lemma W_norm (p : Sample) (t : Time) :
    ‖W p t‖^2 = (b p t)^2 + ‖Z p t‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(position (paths p) t).1‖^2 + ‖(position (paths p) t).2‖^2 = _
  rw [← square,Real.norm_eq_abs,sq_abs]
  rfl

def test (u : Ambient) (p : Sample) : Curve :=
  path ((innerSL ℝ u).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ Plane Plane).symm.toContinuousLinearMap) (paths p)

def supTest (u : Ambient) (p : Sample) := peak (test u p)

lemma supTest_bound (u : Ambient) (p : Sample) (t : Time) :
    ⟪u,W p t⟫ ≤ supTest u p := (attained (test u p)).2 (mem_range_self t)

theorem supTest_law (u : Ambient) (hu : ‖u‖ = 1) (s : ℝ) (hs : 0 < s) :
    law.real {p | s ≤ supTest u p} = exp (-2*s^2) := by
  obtain ⟨f,hf,hproj⟩ := projection u hu
  have he (p) : test u p = scalarLoop (f p) := by
    ext t
    change ⟪u,W p t⟫ = _
    have hw : W p t = four p t - t.val • four p finish - (1-t.val) • four p start := by
      rw [W,four,four,four,← WithLp.toLp_smul,← WithLp.toLp_smul,
        ← WithLp.toLp_sub,← WithLp.toLp_sub]
      rfl
    rw [hw,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      hproj,hproj,hproj,scalarLoop_apply]
  simp_rw [supTest,he]
  rw [← scalar_ge s hs]
  have hm : MeasurableSet {γ | s ≤ peak (scalarLoop γ)} :=
    (isClosed_le continuous_const (continuous_peak.comp scalarLoop.continuous)).measurableSet
  exact hf.measureReal_preimage hm.nullMeasurableSet

end Polygon.Hinge.Tent.FourBridge
