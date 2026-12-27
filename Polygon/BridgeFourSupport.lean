import Polygon.BridgeFourUpper
import Polygon.Excursion

/-! # Support of the four-path law and the tent remainder -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

theorem gaussian_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ] (hm : (∫ x, id x ∂μ) = 0)
    {U : Set E} (hu : IsOpen U) (h₀ : (0 : E) ∈ U) : 0 < μ.real U := by
  obtain ⟨x,hx⟩ := (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).exists
  let R : E × E →L[ℝ] E × E := ContinuousLinearMap.rotation (-(π/4))
  have hr : MeasurePreserving R (μ.prod μ) (μ.prod μ) :=
    ⟨R.measurable,IsGaussian.map_rotation_eq_self hm _⟩
  have hp := (measurePreserving_fst (μ := μ) (ν := μ)).comp hr
  have hc : (x,x) ∈ (Prod.fst ∘ R) ⁻¹' U := by
    simpa [R,ContinuousLinearMap.rotation_apply,cos_neg,sin_neg,neg_smul,cos_pi_div_four,sin_pi_div_four] using h₀
  have hn := (hu.preimage (continuous_fst.comp R.continuous)).mem_nhds hc
  obtain ⟨S,hS,T,hT,hst⟩ := mem_nhds_prod_iff.mp hn
  have hpos := (Measure.mem_support_iff_forall _).mp hx
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [← hp.measure_preimage hu.measurableSet.nullMeasurableSet]
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono hst)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (hpos S hS).ne' (hpos T hT).ne'

theorem law_mean : (∫ p, id p ∂law) = 0 := by
  haveI := standardReal_spec.gaussian
  unfold law standard
  exact Tight.centered_prod (Tight.centered_prod standardReal_spec.mean_path)

lemma paths_continuous : Continuous paths :=
  (planar.continuous.comp continuous_fst).prodMk (planar.continuous.comp continuous_snd)

lemma b_continuous : Continuous b := (path_continuous horizontal).comp paths_continuous
lemma Z_continuous : Continuous Z := (path_continuous transverse).comp paths_continuous

lemma rem_continuous (a : ℝ) : Continuous (fun ω => residual a (b ω) (Z ω)) := by
  have hr : Continuous (fun ω => radius (Z ω)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Sample × Time => ‖Z z.1 z.2‖)
    have := Z_continuous
    fun_prop
  unfold residual left midValue
  have := b_continuous
  fun_prop

lemma zero_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Pair →L[ℝ] E) : path L (paths 0) = 0 := by
  have h : paths 0 = 0 := Prod.ext planar.map_zero planar.map_zero
  rw [h,← zero_smul ℝ (0 : Cameron.DoublePath),path_scale,zero_smul]

theorem small (a d : ℝ) (hd : 0 < d) :
    0 < law.real {ω | ‖residual a (b ω) (Z ω)‖ < d} := by
  apply gaussian_open law_mean (isOpen_lt (rem_continuous a).norm continuous_const)
  have hr : radius (0 : C(Time,Space)) = 0 := by ext t; simp [radius]
  change ‖residual a (path horizontal (paths 0)) (path transverse (paths 0))‖ < d
  rw [zero_path,zero_path]
  simpa [residual,midValue,left,hr] using hd

end Polygon.Hinge.Tent.FourBridge
