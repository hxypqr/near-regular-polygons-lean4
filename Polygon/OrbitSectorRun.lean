import Polygon.OrbitSectorContinuous

/-! # The semigroup acting on bounded measurable initial data -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

def run (δ t : ℝ) (f : Plane → ℝ) (x : Plane) := ∫ y, kernel δ t x y * f y

variable {δ s t B : ℝ} {f : Plane → ℝ}

lemma run_integrable (hd : δ ∈ Ioo 0 π) (ht : 0 < t)
    (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ B) (x : Plane) :
    Integrable (fun y => kernel δ t x y * f y) volume := by
  apply ((integrable hd ht x).mul_const B).mono'
    ((row hd t x).mul hf).aestronglyMeasurable
  filter_upwards with y
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (pos δ ht _ _)]
  exact mul_le_mul_of_nonneg_left (hb _) (pos δ ht _ _)

lemma run_bound (ht : 0 < t) (hb : ∀ y, ‖f y‖ ≤ B) (x : Plane) : ‖run δ t f x‖ ≤ B := by
  have h : (∫ y, Kernel.gauss t x y * B) = B := by
    rw [integral_mul_const,Kernel.gauss_mass ht,one_mul]
  apply le_trans _ h.le
  apply norm_integral_le_of_norm_le ((Kernel.gauss_int ht x).mul_const B)
  filter_upwards with y
  rw [norm_mul,Real.norm_of_nonneg (pos δ ht _ _)]
  exact mul_le_mul (upper δ ht _ _) (hb _) (norm_nonneg _) (Kernel.gauss_pos ht _ _)

lemma run_meas (hd : δ ∈ Ioo 0 π) (t : ℝ) (hf : Measurable f) :
    Measurable (run δ t f) :=
  ((measurable hd t).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma run_cone (δ t : ℝ) (f : Plane → ℝ) (x : Plane) :
    run δ t f x = ∫ y in cone δ, kernel δ t x y * f y := by
  rw [← integral_indicator (cone_open δ).measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ cone δ
  · rw [indicator_of_mem hy]
  rw [indicator_of_notMem hy,off δ t x y hy,zero_mul]

lemma run_off (hd : δ ∈ Ioo 0 π) (t : ℝ) (f : Plane → ℝ) {x : Plane} (hx : x ∉ cone δ) :
    run δ t f x = 0 := by
  simp_rw [run,symm hd t x,off δ t _ _ hx,zero_mul,integral_zero]

theorem run_add (hd : δ ∈ Ioo 0 π) (hs : 0 < s) (ht : 0 < t)
    (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ B) (x : Plane) :
    run δ (s+t) f x = run δ s (run δ t f) x := by
  let G : Plane × Plane → ℝ := fun p => kernel δ s x p.1 * (kernel δ t p.1 p.2 * f p.2)
  have hi : Integrable G (volume.prod volume) := by
    have hm : Measurable G := ((row hd _ x).comp measurable_fst).mul
      ((measurable hd _).mul (hf.comp measurable_snd))
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun y => (run_integrable hd ht hf hb y).const_mul (kernel δ s x y),?_⟩
    apply ((integrable hd hs x).mul_const B).mono'
      hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [G,norm_mul,Real.norm_of_nonneg (pos δ hs _ _),
      Real.norm_of_nonneg (pos δ ht _ _)]
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (pos δ hs x y)
    have h : (∫ z, Kernel.gauss t y z * B) = B := by
      rw [integral_mul_const,Kernel.gauss_mass ht,one_mul]
    apply le_trans _ h.le
    refine integral_mono (run_integrable hd ht hf.norm (fun z => by simpa using hb z) y)
      ((Kernel.gauss_int ht y).mul_const B) ?_
    intro z
    exact mul_le_mul (upper δ ht _ _) (hb _) (norm_nonneg _) (Kernel.gauss_pos ht _ _)
  calc
    _ = ∫ p, G p ∂(volume.prod volume) := by
      rw [integral_prod_symm _ hi]
      apply integral_congr_ae
      filter_upwards with z
      simp only [G,← mul_assoc,symm hd t z,← semigroup hd hs ht]
      rw [integral_mul_const]
    _ = _ := by
      rw [integral_prod _ hi]
      apply integral_congr_ae
      filter_upwards with y
      simp only [G,run,integral_const_mul]

end CornerRate.Sector
end Polygon
