import Polygon.CapacityVertical

/-! Fubini's formula for a projected energy density on the physical
strip. The map e is the coordinate parametrization into the common
ambient space. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set MeasureTheory Filter
open scoped NNReal ENNReal

def region (f : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc a b ∧ p.2 ∈ Ioc 0 (f p.1)}

lemma region_meas {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    MeasurableSet (region f a b) := by
  let F := (Icc a b).piecewise f (fun _ => 0)
  have hm : Measurable F := hf.measurable_piecewise continuousOn_const measurableSet_Icc
  have he : region f a b = {p : ℝ × ℝ | p.1 ∈ Ioc a b} ∩
      ({p | 0 < p.2} ∩ {p | p.2 ≤ F p.1}) := by
    ext p
    by_cases hp : p.1 ∈ Ioc a b
    · simp [region,F,Ioc_subset_Icc_self hp]
    simp only [region,mem_setOf_eq,mem_inter_iff,hp,false_and]
  rw [he]
  exact (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hm.comp measurable_fst)))

def coeff (G : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ≥0 := (G p.1 p.2).toNNReal

variable {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
  {a b : ℝ} {e : ℝ × ℝ → Ω}

def panel (e : ℝ × ℝ → Ω) (G : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) : Measure Ω :=
  (((volume.prod volume).restrict (region f a b)).withDensity
    (fun p => (coeff G p : ℝ≥0∞))).map e

theorem panel_eval (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ x ∈ Icc a b, 0 ≤ f x) (hG : Continuous (Function.uncurry G))
    (hg : ∀ p ∈ region f a b, 0 ≤ G p.1 p.2) (he : Measurable e)
    {u : Ω → ℝ} {χ : ℝ → ℝ} (hi : Integrable (fun y => (u y)^2) (panel e G f a b))
    (hu : ∀ p ∈ region f a b, u (e p) = χ p.1) :
    (∫ y, (u y)^2 ∂panel e G f a b) =
      ∫ x in a..b, (χ x)^2 * ∫ y in (0:ℝ)..f x, G x y := by
  have hm : Measurable (coeff G) := hG.measurable.real_toNNReal
  have hs := region_meas hf
  unfold panel at *
  have hi' := (integrable_withDensity_iff_integrable_smul hm).mp
    ((integrable_map_measure hi.aestronglyMeasurable he.aemeasurable).mp hi)
  simp only [Function.comp_apply] at hi'
  rw [integral_map he.aemeasurable hi.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hm,
    ← integral_indicator hs, integral_prod _ ((integrable_indicator_iff hs).mpr hi'),
    intervalIntegral.integral_of_le hab,← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioc a b
  · rw [indicator_of_mem hx,intervalIntegral.integral_of_le (hn x (Ioc_subset_Icc_self hx)),
      ← integral_const_mul,← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ Ioc 0 (f x)
    · have hp : (x,y) ∈ region f a b := ⟨hx,hy⟩
      rw [indicator_of_mem hp,indicator_of_mem hy,hu _ hp,NNReal.smul_def,smul_eq_mul,
        coeff,Real.coe_toNNReal _ (hg _ hp),mul_comm]
    have hp : (x,y) ∉ region f a b := fun h => hy h.2
    rw [indicator_of_notMem hp,indicator_of_notMem hy]
  have hp (y) : (x,y) ∉ region f a b := fun h => hx h.1
  simp only [indicator_of_notMem (hp _),indicator_of_notMem hx,integral_zero]

end Polygon.Capacity.Side
