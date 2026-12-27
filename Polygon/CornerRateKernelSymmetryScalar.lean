import Polygon.CornerRateBrownianConcrete

/-! Time reversal of increments on scalar Wiener space. -/

noncomputable section
namespace Polygon.CornerRate.Kernel.Reversal
open Set MeasureTheory Real ProbabilityTheory
open Construction
attribute [local instance] Construction.realSpace Construction.realBorel

def flipTime (t : T) : T := ⟨1 - t.val, sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩

@[simp] lemma flipTime_val (t : T) : (flipTime t).val = 1 - t.val := rfl

@[fun_prop] lemma flip_cont : Continuous flipTime := by
  unfold flipTime
  fun_prop

@[simp] lemma flip_twice (t : T) : flipTime (flipTime t) = t :=
  Subtype.ext (sub_sub_cancel 1 t.val)

/-- The terminal value is subtracted so that the reversed path starts at zero. -/
def reverseScalar : RPath →L[ℝ] RPath where
  toFun γ := ⟨fun t => γ (flipTime t) - γ endpoint,
    (γ.continuous.comp flip_cont).sub continuous_const⟩
  map_add' f g := by
    ext t
    change f (flipTime t) + g (flipTime t) - (f endpoint + g endpoint) =
      (f (flipTime t) - f endpoint) + (g (flipTime t) - g endpoint)
    ring
  map_smul' c f := by
    ext t
    change c * f (flipTime t) - c * f endpoint = c * (f (flipTime t) - f endpoint)
    ring
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : RPath × T => z.1 (flipTime z.2) - z.1 endpoint)
    fun_prop

lemma reverseScalar_apply (γ : RPath) (t : T) :
    reverseScalar γ t = γ (flipTime t) - γ endpoint := rfl

private lemma covariance_flip (t s : T) :
    (min (flipTime t) (flipTime s)).val - (min (flipTime t) endpoint).val -
      ((min endpoint (flipTime s)).val - (min endpoint endpoint).val) = (min t s).val := by
  have hle (x : T) : x ≤ endpoint := x.property.2
  rw [min_eq_left (hle (flipTime t)), min_eq_right (hle (flipTime s)), min_self]
  rcases le_total t s with h|h
  · have h' : flipTime s ≤ flipTime t := sub_le_sub_left (show t.val ≤ s.val from h) 1
    rw [min_eq_right h', min_eq_left h, flipTime_val, flipTime_val, show endpoint.val = 1 from rfl]
    ring
  · have h' : flipTime t ≤ flipTime s := sub_le_sub_left (show s.val ≤ t.val from h) 1
    rw [min_eq_left h', min_eq_right h, flipTime_val, flipTime_val, show endpoint.val = 1 from rfl]
    ring

theorem scalar_reversed {ν : Measure RPath} (D : Scalar ν) : Scalar (ν.map reverseScalar) := by
  haveI := D.gaussian
  have hg := IsGaussian.hasGaussianLaw_id (μ := ν)
  have hm (t : T) : MemLp (fun γ : RPath => γ t) 2 ν :=
    (hg.map (ContinuousMap.evalCLM ℝ t)).memLp_two
  have hi (t : T) : Integrable (fun γ : RPath => γ t) ν :=
    (hg.map (ContinuousMap.evalCLM ℝ t)).integrable
  have hp (s t : T) : Integrable (fun γ : RPath => γ s * γ t) ν :=
    (hm s).integrable_mul (hm t)
  have hd (s t u v : T) : Integrable (fun γ : RPath => γ s * γ t - γ u * γ v) ν :=
    (hp s t).sub (hp u v)
  refine ⟨(hg.map reverseScalar).isGaussian_map, ?_, ?_⟩
  · intro t
    rw [integral_map reverseScalar.measurable.aemeasurable
      (show Continuous (fun γ : RPath => γ t) by fun_prop).aestronglyMeasurable]
    simp only [reverseScalar_apply]
    rw [integral_sub (hi _) (hi _), D.centered, D.centered, sub_zero]
  · intro t s
    rw [integral_map reverseScalar.measurable.aemeasurable
      (show Continuous (fun γ : RPath => γ t * γ s) by fun_prop).aestronglyMeasurable]
    simp only [reverseScalar_apply, sub_mul]
    simp only [mul_sub]
    rw [integral_sub (hd _ _ _ _) (hd _ _ _ _),
      integral_sub (hp _ _) (hp _ _), integral_sub (hp _ _) (hp _ _),
      D.product, D.product, D.product, D.product]
    exact covariance_flip t s

theorem scalar_preserving : MeasurePreserving reverseScalar standardReal standardReal :=
  ⟨reverseScalar.measurable, (scalar_reversed standardReal_spec).unique standardReal_spec⟩

end Polygon.CornerRate.Kernel.Reversal
