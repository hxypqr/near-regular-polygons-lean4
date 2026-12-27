import Polygon.OrbitWordParamConeUniversal
import Polygon.OrbitWordParamConePlanarWindow

/-! # Global plane-pulse estimates, including the zero-distance locus -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Angle.Sommerfeld
namespace Slab

lemma planar_meas (W : Slab) {Ω : Type} [MeasurableSpace Ω]
    {D q : Ω → ℝ} (hD : Measurable D) (hq : Measurable q) (h T : ℝ) :
    Measurable (fun z => W.planar (D z) h (q z) T) := by
  let G := fun z t => (W.test h (q z) T).weight t * (geometricWave (D z) t : ℂ)
  have hw : Measurable (fun w : Ω × ℝ => (W.test h (q w.1) T).weight w.2) :=
    (derivative_meas W.smooth ((hq.comp measurable_fst).div_const h) measurable_snd T).neg
  have hd : Measurable (fun w : Ω × ℝ => geometricWave (D w.1) w.2) := by
    simp only [geometricWave,launch,indicator_apply,mem_Ioi,direct]
    exact Measurable.ite (measurableSet_lt (hD.comp measurable_fst) measurable_snd)
      (by fun_prop) measurable_const
  have hm : Measurable (Function.uncurry G) :=
    hw.mul (Complex.continuous_ofReal.measurable.comp hd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc W.lo W.hi))).measurable

lemma planar_cost (W : Slab) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ D : ℝ, 0 ≤ D → ∀ (h p T : ℝ),
      ‖W.planar D h p T‖ ≤ M*(1+|p/h|) := by
  obtain ⟨C,hC,hc⟩ := W.weight_bound
  refine ⟨C*(1/(4*π)),by positivity,fun D hd h p T => ?_⟩
  let J := W.test h p T
  let F := fun t => testing 1 t * geometricWave D t
  have hf : IntegrableOn F (Ioi (0:ℝ)) := geometricWave_integrable zero_lt_one hd
  let B := C*(1+|p/h|)
  have hB : 0 ≤ B := by unfold B; positivity
  have hi : IntegrableOn (fun t => B * F t) (Ioi (0:ℝ)) := hf.const_mul B
  have hp (t : ℝ) : 0 ≤ geometricWave D t := by
    simp only [geometricWave,launch,indicator_apply,direct]
    split <;> positivity
  change ‖∫ t in J.span, J.weight t * (geometricWave D t : ℂ)‖ ≤ _
  refine le_trans (norm_integral_le_of_norm_le (hi.mono_set J.subset) ?_) ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet J.span from measurableSet_Ioc)] with t ht
    change ‖J.weight t * (geometricWave D t : ℂ)‖ ≤ B*F t
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp t)]
    unfold F
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc _ _ _ t ht) (hp t)
  have hpos : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ B * F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg hB (mul_nonneg (show 0 ≤ testing 1 t by unfold testing; positivity) (hp t))
  refine (setIntegral_mono_set hi hpos (Eventually.of_forall fun _ hx => J.subset hx)).trans ?_
  unfold F
  rw [integral_const_mul,geometricWave_heat zero_lt_one hd,mul_one,mul_one,mul_right_comm C (1/(4*π))]
  apply mul_le_mul_of_nonneg_left _ hB
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (by positivity)

end Slab


end Polygon.Transfer.NormalForm.Cone
