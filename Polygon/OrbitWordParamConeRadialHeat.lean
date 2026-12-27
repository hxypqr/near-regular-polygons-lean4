import Polygon.OrbitWordParamConeRadialWeight

/-! # The Gaussian transform of the continuum of planar distances -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}


def superpose (ω ψ r s t : ℝ) :=
  ∫ u in Ioi (0:ℝ), weight ω ψ u * geometricWave (length r s u) t

lemma wave_nonneg (D t : ℝ) : 0 ≤ geometricWave D t := by
  simp only [geometricWave,launch,indicator_apply,direct]
  split <;> positivity

lemma wave_meas (r s : ℝ) :
    Measurable (fun w : ℝ × ℝ => geometricWave (length r s w.1) w.2) := by
  have hD := (length_cont r s).measurable
  simp only [geometricWave,launch,indicator_apply,mem_Ioi,direct]
  exact Measurable.ite (measurableSet_lt (hD.comp measurable_fst) measurable_snd)
    (by fun_prop) measurable_const

lemma wave_heat_norm (ha : 0 < a) {D : ℝ} (hd : 0 ≤ D) :
    (∫ t in Ioi (0:ℝ), ‖testing a t * geometricWave D t‖) ≤ 1/(4*π*a) := by
  refine le_trans (le_of_eq ?_) (show exp (-(D^2/(4*a))) / (4*π*a) ≤ 1/(4*π*a) from
    div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (by positivity))
  rw [←geometricWave_heat ha hd]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  exact Real.norm_of_nonneg (mul_nonneg (by unfold testing; positivity) (wave_nonneg _ _))

lemma length_nonneg (r s u : ℝ) : 0 ≤ length r s u := sqrt_nonneg _

lemma superpose_heat (ha : 0 < a) (hω : ω ∈ Ioc (0:ℝ) π) (ψ r s : ℝ) :
    IntegrableOn (fun t => testing a t * superpose ω ψ r s t) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), testing a t * superpose ω ψ r s t) =
      ∫ u in Ioi (0:ℝ), weight ω ψ u * (exp (-(length r s u^2/(4*a))) / (4*π*a)) := by
  let F (u t : ℝ) := weight ω ψ u * (testing a t * geometricWave (length r s u) t)
  have ht : Continuous (testing a) := by unfold testing;fun_prop
  have hm : Measurable (Function.uncurry F) := ((weight_meas ω ψ).comp measurable_fst).mul
    ((ht.measurable.comp measurable_snd).mul (wave_meas r s))
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with u
      exact (geometricWave_integrable ha (length_nonneg r s u)).const_mul (weight ω ψ u)
    refine ((mass hω ψ).1.norm.mul_const (1/(4*π*a))).mono'
      (hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Function.uncurry_apply_pair,F,norm_mul,integral_const_mul]
    simp_rw [←norm_mul (testing a _)]
    exact mul_le_mul_of_nonneg_left (wave_heat_norm ha (length_nonneg r s u)) (norm_nonneg _)
  have he (t : ℝ) : testing a t * superpose ω ψ r s t = ∫ u, F u t ∂μ := by
    unfold superpose μ F
    rw [←integral_const_mul]
    simp only [mul_left_comm (testing a t)]
  simp_rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [←integral_integral_swap (f:=F) hi]
  apply integral_congr_ae
  filter_upwards with u
  unfold F μ
  rw [integral_const_mul,geometricWave_heat ha (length_nonneg r s u)]
end Polygon.CornerRate.Sector.Radial
