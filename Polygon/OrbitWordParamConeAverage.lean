import Polygon.OrbitWordParamConeUniform

/-! # Commuting the angular integral with the weak front response -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

def blend (F : ℝ → ℝ → ℂ) (t : ℝ) := ∫ v in Set.Ioc (0:ℝ) 1, Front.weight v • F v t

theorem response_blend (g : Gate) {F : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (Set.Icc 0 1 ×ˢ Set.Icc 0 g.d)) (q : ℝ) :
    (IntegrableOn (fun v => Front.weight v • response (F v) g.d g.χ q) (Set.Ioc 0 1)) ∧
    response (blend F) g.d g.χ q =
      ∫ v in Set.Ioc (0:ℝ) 1, Front.weight v • response (F v) g.d g.χ q := by
  let f := fun x => g.χ x * phase (q*x)
  have hf : ContDiff ℝ ∞ f := by
    have h := g.smooth
    change ContDiff ℝ ∞ (fun x : ℝ => g.χ x * Complex.exp (Complex.ofRealCLM (q*x) * Complex.I))
    fun_prop
  let A (v t : ℝ) := -(F v t * deriv f t)
  have ha : ContinuousOn (Function.uncurry A) (Set.Icc 0 1 ×ˢ Set.Icc 0 g.d) :=
    (hc.mul ((hf.continuous_deriv (by simp)).comp continuous_snd).continuousOn).neg
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ha
  let G := fun v t => Front.weight v • A v t
  have hw : Integrable Front.weight (volume.restrict (Set.Ioc (0:ℝ) 1)) := Front.density.1
  have hd : Integrable (fun _ => B) (volume.restrict (Set.Ioc 0 g.d)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod
      (volume.restrict (Set.Ioc 0 g.d))) := by
    refine (hw.mul_prod hd).mono' ?_ ?_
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
  have he (v : ℝ) : (∫ t in Set.Ioc 0 g.d, G v t) =
      Front.weight v • response (F v) g.d g.χ q := by
    unfold G A response
    rw [integral_smul,integral_neg,intervalIntegral.integral_of_le g.pos.le]
  constructor
  · simp_rw [←he]
    exact hi.integral_prod_left
  simp_rw [←he]
  rw [integral_integral_swap hi,response,intervalIntegral.integral_of_le g.pos.le,←integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [blend,←integral_mul_const,←integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  simp only [G,A,smul_neg,smul_mul_assoc,f]

theorem blend_bound (g : Gate) {F : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (Set.Icc 0 1 ×ˢ Set.Icc 0 g.d))
    {q M : ℝ} {c : ℂ} (he : ∀ v ∈ Set.Icc (0:ℝ) 1,
      ‖response (F v) g.d g.χ q - c‖ ≤ M) :
    ‖response (blend F) g.d g.χ q - π • c‖ ≤ π*M := by
  obtain ⟨hi,hh⟩ := response_blend g hc q
  have hw : Integrable Front.weight (volume.restrict (Set.Ioc (0:ℝ) 1)) := Front.density.1
  rw [hh,←Front.density.2,←integral_smul_const,←integral_sub hi (hw.smul_const c),
    ←integral_mul_const]
  apply norm_integral_le_of_norm_le (hw.mul_const M)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hp : 0 ≤ Front.weight v := by unfold Front.weight; positivity
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (he _ (Set.Ioc_subset_Icc_self hv)) hp

end Cone

end Polygon.Transfer.NormalForm
