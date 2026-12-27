import Polygon.OrbitWordParamConeRadialUnique

/-! # The compact time test of the diffracted wave is an angular integral of plane tests -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}


variable (J : Test)

lemma test_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ D : ℝ, 0 ≤ D →
      (∫ t in J.span, ‖J.weight t * (geometricWave D t : ℂ)‖) ≤ M := by
  obtain ⟨C,hC,he⟩ := J.domination
  refine ⟨C * (1/(4*π*1)),by positivity,fun D hd => ?_⟩
  have hi := geometricWave_integrable zero_lt_one hd
  have hj := J.integrable_test hi
  refine (integral_mono_ae hj.norm (((hi.mono_set J.subset).norm).const_mul C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet J.span from measurableSet_Ioc)] with t ht
    change ‖J.weight t * (geometricWave D t : ℂ)‖ ≤ C * ‖testing 1 t * geometricWave D t‖
    rw [norm_mul,norm_mul,Complex.norm_real,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((he _ ht).trans
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hC)) (norm_nonneg _)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hC
  exact (setIntegral_mono_set hi.norm (ae_of_all _ fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => J.subset hx)).trans (wave_heat_norm zero_lt_one hd)

lemma action_superpose (hω : ω ∈ Ioc (0:ℝ) π) (ψ r s : ℝ) :
    J.action (superpose ω ψ r s) =
      ∫ u in Ioi (0:ℝ), (weight ω ψ u : ℂ) * J.action (geometricWave (length r s u)) := by
  obtain ⟨M,_,hm⟩ := test_bound J
  let K := fun u t => J.weight t * (geometricWave (length r s u) t : ℂ)
  have hk : Measurable (Function.uncurry K) :=
    (J.weight_cont.measurable.comp measurable_snd).mul
      (Complex.continuous_ofReal.measurable.comp (wave_meas r s))
  have hi := exchange (μ:=(volume : Measure ℝ).restrict (Ioi (0:ℝ)))
    (ν:=(volume : Measure ℝ).restrict J.span)
    (Complex.continuous_ofReal.measurable.comp (weight_meas ω ψ)) (mass hω ψ).1.ofReal hk
    (Eventually.of_forall fun u => J.integrable_test
      (geometricWave_integrable zero_lt_one (length_nonneg r s u)))
    (fun u => hm _ (length_nonneg r s u))
  refine Eq.trans ?_ hi.2.2
  apply integral_congr_ae
  filter_upwards with t
  unfold superpose K
  rw [←integral_complex_ofReal,←integral_const_mul]
  simp only [Function.comp_apply,Complex.ofReal_mul,mul_left_comm (J.weight t)]

theorem action_diffractive (hr : 0 < r) (hs : 0 < s) (hω : ω ∈ Ioc (0:ℝ) π) (ψ : ℝ) :
    J.action (diffractiveWave ω ψ r s) =
      ∫ u in Ioi (0:ℝ), (weight ω ψ u : ℂ) * J.action (geometricWave (length r s u)) := by
  rw [←action_superpose J hω]
  apply integral_congr_ae
  filter_upwards [(diffraction_eq hr hs hω ψ).filter_mono
    (ae_mono (Measure.restrict_mono J.subset le_rfl))] with t ht
  rw [ht]

end Polygon.CornerRate.Sector.Radial
