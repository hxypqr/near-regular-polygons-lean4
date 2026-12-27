import Polygon.OrbitSectorRun

/-! # Comparison of bounded caloric functions on the cone

Use an interior first-order mean value identity for free Gaussian steps.
No regularity of the killed kernel across either wall is required.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Kernel

structure Envelope (F : ℝ → Plane → ℝ) : Prop where
  cont : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ContinuousAt (Function.uncurry F) (t,x)
  bound : ∃ B, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖F t x‖ ≤ B
 
structure Caloric (δ : ℝ) (F : ℝ → Plane → ℝ) : Prop extends Envelope F where
  wall : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier (cone δ), F t x = 0
  decay : ∀ (s : ℕ → ℝ) (x : ℕ → Plane), (∀ i, s i ∈ Icc (0:ℝ) 1) →
    Tendsto (fun i => ‖x i‖) atTop atTop → Tendsto (fun i => F (s i) (x i)) atTop (𝓝 0)
  step : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ cone δ, Tendsto
    (fun h => (Kernel.mean h (F (t-h)) x - F t x)/h) (𝓝[>] 0) (𝓝 0)

variable {δ B s t : ℝ} {F : ℝ → Plane → ℝ} {f : Plane → ℝ}

lemma Envelope.spatial (H : Envelope F) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (F t) := continuous_iff_continuousAt.mpr fun x =>
  (H.cont t ht x).comp (continuousAt_const.prodMk_nhds continuousAt_id)

lemma Envelope.abs (H : Envelope F) : Envelope (fun s y => ‖F s y‖) := by
  obtain ⟨B,hB⟩ := H.bound
  exact ⟨fun s hs y => (H.cont s hs y).norm, B,fun s hs y => by simpa using hB s hs y⟩

lemma Caloric.spatial (H : Caloric δ F) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (F t) := H.toEnvelope.spatial ht

lemma mass_le (hd : δ ∈ Ioo 0 π) (ht : 0 < t) (x : Plane) :
    (∫ y, kernel δ t x y) ≤ 1 := by
  rw [← gauss_mass ht x]
  exact integral_mono (integrable hd ht x) (gauss_int ht x) (upper δ ht x)

lemma free_int (ht : 0 < t) (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ B) (x : Plane) :
    Integrable (fun y => gauss t x y * f y) volume := by
  apply ((gauss_int ht x).mul_const B).mono'
    ((show Continuous (gauss t x) by unfold gauss; fun_prop).measurable.mul hf).aestronglyMeasurable
  filter_upwards with y
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (gauss_pos ht _ _)]
  exact mul_le_mul_of_nonneg_left (hb _) (gauss_pos ht _ _)

lemma free_error (hd : δ ∈ Ioo 0 π) (ht : 0 < t) (hf : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ B) (x : Plane) :
    ‖run δ t f x - Kernel.mean t f x‖ ≤ (1 - ∫ y, kernel δ t x y)*B := by
  rw [norm_sub_rev,run,Kernel.mean,← integral_sub (free_int ht hf hb x)
    (run_integrable hd ht hf hb x),← gauss_mass ht x,
    ← integral_sub (gauss_int ht x) (integrable hd ht x),← integral_mul_const]
  apply norm_integral_le_of_norm_le (((gauss_int ht x).sub (integrable hd ht x)).mul_const B)
  filter_upwards with y
  simp only [Pi.sub_apply,← sub_mul,norm_mul,Real.norm_of_nonneg
    (sub_nonneg.mpr (upper δ ht x y))]
  exact mul_le_mul_of_nonneg_left (hb _) (sub_nonneg.mpr (upper δ ht x y))

lemma run_free (δ : ℝ) (ht : 0 < t) (hf : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ B) (x : Plane) : ‖run δ t f x‖ ≤ Kernel.mean t (fun y => ‖f y‖) x := by
  apply norm_integral_le_of_norm_le (free_int ht hf.norm (fun y => by simpa using hb y) x)
  filter_upwards with y
  rw [norm_mul,Real.norm_of_nonneg (pos δ ht _ _)]
  exact mul_le_mul_of_nonneg_right (upper δ ht x y) (norm_nonneg _)

def gap (δ : ℝ) (F : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) :=
  ‖run δ t (F 0) x - F t x‖

lemma earlier (hd : δ ∈ Ioo 0 π) (H : Caloric δ F)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    {M : ℝ} (hm : ∀ r ∈ Ioc (0:ℝ) 1, ∀ y ∈ cone δ, gap δ F r y ≤ M*(1+r)) (x : Plane) :
    ‖run δ t (F 0) x - run δ s (F (t-s)) x‖ ≤
      (∫ y, kernel δ s x y) * (M*(1+(t-s))) := by
  have hu : t-s ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hz : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨B,hB⟩ := H.bound
  have hf := (H.spatial hz).measurable
  have hr := run_add hd hs hu.1 hf (hB _ hz) x
  rw [add_sub_cancel] at hr
  rw [hr,run,run,← integral_sub
    (run_integrable hd hs (run_meas hd _ hf) (run_bound hu.1 (hB _ hz)) x)
    (run_integrable hd hs (H.spatial (Ioc_subset_Icc_self hu)).measurable
      (hB _ (Ioc_subset_Icc_self hu)) x),← integral_mul_const]
  apply norm_integral_le_of_norm_le ((integrable hd hs x).mul_const _)
  filter_upwards with y
  by_cases hy : y ∈ cone δ
  · rw [← mul_sub,norm_mul,Real.norm_of_nonneg (pos δ hs _ _)]
    exact mul_le_mul_of_nonneg_left (hm _ hu y hy) (pos δ hs _ _)
  simp [off δ s x y hy]

end CornerRate.Sector
end Polygon
