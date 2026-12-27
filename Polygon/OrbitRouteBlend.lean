import Polygon.OrbitRouteClear

/-! # Responses for translated time cutoffs with an arbitrary value at the front

These extend the gate identities to cutoffs without a unit plateau. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Hexagon.Packet Hexagon.Packet.Front
open scoped ContDiff

theorem translated_blend {d : ℝ} (hd : 0 < d) {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) {F : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (Set.Icc 0 1 ×ˢ Set.Icc 0 d)) (q : ℝ) :
    (IntegrableOn (fun v => Front.weight v • response (F v) d χ q) (Set.Ioc 0 1)) ∧
    response (blend F) d χ q =
      ∫ v in Set.Ioc (0:ℝ) 1, Front.weight v • response (F v) d χ q := by
  let f := fun x => χ x * phase (q*x)
  have hf : ContDiff ℝ ∞ f := by
    have h := hχ
    change ContDiff ℝ ∞ (fun x : ℝ => χ x * Complex.exp (Complex.ofRealCLM (q*x) * Complex.I))
    fun_prop
  let A (v t : ℝ) := -(F v t * deriv f t)
  have ha : ContinuousOn (Function.uncurry A) (Set.Icc 0 1 ×ˢ Set.Icc 0 d) :=
    (hc.mul ((hf.continuous_deriv (by simp)).comp continuous_snd).continuousOn).neg
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ha
  let G := fun v t => Front.weight v • A v t
  have hw : Integrable Front.weight (volume.restrict (Set.Ioc (0:ℝ) 1)) := Front.density.1
  have hiB : Integrable (fun _ => B) (volume.restrict (Set.Ioc 0 d)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod
      (volume.restrict (Set.Ioc 0 d))) := by
    refine (hw.mul_prod hiB).mono' ?_ ?_
    · rw [Measure.prod_restrict]
      have hm : Measurable (fun p : ℝ × ℝ => Front.weight p.1) := by unfold Front.weight; fun_prop
      exact hm.aestronglyMeasurable.smul ((ha.mono (Set.prod_mono Set.Ioc_subset_Icc_self
        Set.Ioc_subset_Icc_self)).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc))
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    have h₀ : 0 ≤ Front.weight z.1 := by unfold Front.weight; positivity
    change ‖Front.weight z.1 • A z.1 z.2‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (hB z ⟨Set.Ioc_subset_Icc_self hz.1,
      Set.Ioc_subset_Icc_self hz.2⟩) h₀
  have he (v : ℝ) : (∫ t in Set.Ioc 0 d, G v t) =
      Front.weight v • response (F v) d χ q := by
    unfold G A response
    rw [integral_smul,integral_neg,intervalIntegral.integral_of_le hd.le]
  constructor
  · simp_rw [←he]
    exact hi.integral_prod_left
  simp_rw [←he]
  rw [integral_integral_swap hi,response,intervalIntegral.integral_of_le hd.le,←integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [blend,←integral_mul_const,←integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  simp only [G,A,smul_neg,smul_mul_assoc,f]

theorem translated_bound {d : ℝ} (hd : 0 < d) {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) {F : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (Set.Icc 0 1 ×ˢ Set.Icc 0 d))
    {q M : ℝ} {c : ℂ} (he : ∀ v ∈ Set.Icc (0:ℝ) 1,
      ‖response (F v) d χ q - c‖ ≤ M) :
    ‖response (blend F) d χ q - π • c‖ ≤ π*M := by
  obtain ⟨hi,hh⟩ := translated_blend hd hχ hc q
  have hw : Integrable Front.weight (volume.restrict (Set.Ioc (0:ℝ) 1)) := Front.density.1
  rw [hh,←Front.density.2,←integral_smul_const,←integral_sub hi (hw.smul_const c),
    ←integral_mul_const]
  apply norm_integral_le_of_norm_le (hw.mul_const M)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hp : 0 ≤ Front.weight v := by unfold Front.weight; positivity
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (he _ (Set.Ioc_subset_Icc_self hv)) hp

variable {d : ℝ} {χ F A : ℝ → ℂ}

theorem translated_response (hd : 0 < d) (hF : ∀ t ∈ Icc 0 d, ContDiffAt ℝ ∞ F t)
    (hχ : ContDiff ℝ ∞ χ) (hr : χ d = 0) (q : ℝ) :
    response F d χ q = F 0 * χ 0 + tail (deriv F * χ) d q := by
  let g := fun x => χ x * phase (q*x)
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun x : ℝ => χ x * Complex.exp (Complex.ofRealCLM (q*x) * Complex.I))
    fun_prop
  have h1 (t : ℝ) (ht : t ∈ uIcc 0 d) : ContDiffAt ℝ ∞ F t :=
    hF t (by rwa [uIcc_of_le hd.le] at ht)
  have hdF : ContinuousOn (deriv F) (uIcc 0 d) :=
    fun t ht => (((h1 t ht).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y:=(1:ℝ)))).continuousWithinAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => ((h1 t ht).differentiableAt (by simp)).hasDerivAt)
    (fun t _ => (hg.differentiable (by simp) t).hasDerivAt)
    hdF.intervalIntegrable ((hg.continuous_deriv (by simp)).intervalIntegrable _ _)
  have h0 : g 0 = χ 0 := by simp [g,phase]
  have he : g d = 0 := by simp [g,hr]
  unfold response
  rw [h,he,h0,mul_zero,zero_sub,neg_sub,sub_neg_eq_add,add_comm]
  simp only [tail,Pi.mul_apply,mul_assoc,g]

end Polygon.Transfer.NormalForm.Cone.Slab
