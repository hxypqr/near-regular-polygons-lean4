import Polygon.OrbitRouteClear

/-! # The actual time cutoff in the delay coordinate

The two ends of a slab are flat. Extending the cutoff by zero on
both sides therefore works even when the physical front moves across
one end. No normalization at the front is used. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Metric CornerRate Hexagon.Packet
open scoped ContDiff
open CornerRate.Angle.Sommerfeld (emitted diffractiveWave launch)
variable (W : Slab) {t : ℝ}

def windowWeight (t : ℝ) : ℂ :=
  (Ioo W.lo W.hi).indicator W.χ t

theorem window_inside (ht : t ∈ Ioo W.lo W.hi) : W.windowWeight =ᶠ[𝓝 t] W.χ := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using indicator_of_mem hu _

theorem window_outside (ht : t ∉ Ioo W.lo W.hi) :
    W.windowWeight =ᶠ[𝓝 t] fun _ => 0 := by
  by_cases h : t ∈ Icc W.lo W.hi
  · have he : W.χ =ᶠ[𝓝 t] fun _ => 0 := by
      rcases h.1.eq_or_lt with he | he
      · rw [←he]; exact W.left
      rcases h.2.eq_or_lt with h' | h'
      · rw [h']; exact W.right
      exact (ht ⟨he,h'⟩).elim
    filter_upwards [he] with u hu
    by_cases hv : u ∈ Ioo W.lo W.hi
    · exact (indicator_of_mem hv W.χ).trans hu
    exact indicator_of_notMem hv _
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with u hu
  exact indicator_of_notMem (fun h' => hu (Ioo_subset_Icc_self h')) _

theorem window_smooth : ContDiff ℝ ∞ W.windowWeight := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ Ioo W.lo W.hi
  · exact W.smooth.contDiffAt.congr_of_eventuallyEq (W.window_inside ht)
  exact contDiffAt_const.congr_of_eventuallyEq (W.window_outside ht)

def translate (D x : ℝ) := W.windowWeight (D+x)

lemma translate_smooth (D : ℝ) : ContDiff ℝ ∞ (W.translate D) :=
  W.window_smooth.comp (show ContDiff ℝ ∞ (fun x => D+x) by fun_prop)

lemma translate_end {D : ℝ} (hd : 0 ≤ D) : W.translate D W.hi = 0 :=
  (W.window_outside (t:=D+W.hi) (fun ht => (not_lt.mpr (le_add_of_nonneg_left hd)) ht.2)).eq_of_nhds

def tested (h p T t : ℝ) := W.windowWeight t * phase (p/h*(t-T))

theorem tested_deriv (h p T t : ℝ) :
    -deriv (W.tested h p T) t =
      (Ioo W.lo W.hi).indicator (W.test h p T).weight t := by
  by_cases ht : t ∈ Ioo W.lo W.hi
  · have he : W.tested h p T =ᶠ[𝓝 t] (W.test h p T).φ := by
      filter_upwards [W.window_inside ht] with u hu
      exact congrArg (· * phase (p/h*(u-T))) hu
    rw [he.deriv_eq,indicator_of_mem ht]
    rfl
  have he : W.tested h p T =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [W.window_outside ht] with u hu
    rw [tested,hu,zero_mul]
  rw [he.deriv_eq,indicator_of_notMem ht,deriv_const,neg_zero]

lemma translated_weight (D h p T t : ℝ) :
    -deriv (W.tested h p T) (D+t) = -phase (p/h*(D-T)) *
      deriv (fun x => W.translate D x * phase (p/h*x)) t := by
  let f (x : ℝ) := W.translate D x * phase (p/h*x)
  have hf : ContDiff ℝ ∞ f := by
    have hc := W.translate_smooth D
    change ContDiff ℝ ∞ (fun x => W.translate D x *
      Complex.exp (Complex.ofRealCLM (p/h*x)*Complex.I))
    fun_prop
  have he : (fun x => W.tested h p T (D+x)) = fun x => phase (p/h*(D-T)) * f x := by
    funext x
    dsimp only [tested,f,translate]
    rw [show p/h*(D+x-T) = p/h*(D-T) + p/h*x by ring,phase_add]
    ring
  rw [←deriv_comp_const_add (W.tested h p T) D t,he,
    deriv_const_mul _ (hf.differentiable (by simp) t),neg_mul]

lemma delay_response (z : Rays) (hd : 0 ≤ z.2.1+z.2.2) (h p T : ℝ) :
    W.delay z h p T = phase (p/h*(z.2.1+z.2.2-T)) *
      Front.response (fun t => ↑(emitted z.1.1 z.1.2 z.2.1 z.2.2 t)) W.hi
        (W.translate (z.2.1+z.2.2)) (p/h) := by
  let D := z.2.1+z.2.2
  let f := fun t => -deriv (W.tested h p T) t *
    (emitted z.1.1 z.1.2 z.2.1 z.2.2 (t-D) : ℂ)
  have he : W.delay z h p T = ∫ t in Ioc D (D+W.hi), f t := by
    change (∫ t in Ioc W.lo W.hi, (W.test h p T).weight t *
      (diffractiveWave z.1.1 z.1.2 z.2.1 z.2.2 t : ℂ)) = _
    rw [integral_Ioc_eq_integral_Ioo,←integral_indicator measurableSet_Ioo,
      ←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioo W.lo W.hi
    · have hb : t ≤ D+W.hi := ht.2.le.trans (le_add_of_nonneg_left hd)
      by_cases h₀ : D < t
      · simp only [indicator_of_mem ht,indicator_of_mem (show t ∈ Ioc D (D+W.hi) from
          ⟨h₀,hb⟩),f,W.tested_deriv,diffractiveWave,launch,indicator_of_mem
            (show t ∈ Ioi (z.2.1+z.2.2) from h₀)]
        rfl
      simp only [indicator_of_mem ht,diffractiveWave,launch,indicator_of_notMem
        (show t ∉ Ioi (z.2.1+z.2.2) from h₀),indicator_of_notMem
        (show t ∉ Ioc D (D+W.hi) from fun h => h₀ h.1),Complex.ofReal_zero,mul_zero]
    by_cases hb : t ∈ Ioc D (D+W.hi)
    · simp only [indicator_of_notMem ht,indicator_of_mem hb,f,W.tested_deriv,zero_mul]
    rw [indicator_of_notMem ht,indicator_of_notMem hb]
  have hH := W.pos.trans_le W.ordered
  have hs := intervalIntegral.integral_comp_add_left (a:=0) (b:=W.hi) f D
  rw [add_zero] at hs
  rw [he,←intervalIntegral.integral_of_le (le_add_of_nonneg_right hH.le),←hs,
    Front.response,intervalIntegral.integral_of_le hH.le,intervalIntegral.integral_of_le hH.le,
    ←integral_neg,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [f]
  rw [W.translated_weight,add_sub_cancel_left]
  unfold D
  ring

end Polygon.Transfer.NormalForm.Cone.Slab
