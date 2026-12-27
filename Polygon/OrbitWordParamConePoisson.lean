import Polygon.OrbitHexWaveSommerfeldSeries

/-! # Concentration of the Sommerfeld angular Poisson kernel -/

noncomputable section
namespace Polygon.CornerRate.Angle.Geometric
open Real MeasureTheory Set Filter Topology Sommerfeld
variable {d k a : ℝ}

lemma kernel_cont (hd : 0 < d) : Continuous (Sommerfeld.poissonKernel d) :=
  continuous_const.div (by fun_prop) (fun x => (mul_pos (by norm_num) (den_pos hd x)).ne')

lemma kernel_pos (hd : 0 < d) (x : ℝ) : 0 < Sommerfeld.poissonKernel d x :=
  div_pos (sinh_pos_iff.mpr hd) (mul_pos (by norm_num) (den_pos hd x))

lemma mass (hd : 0 < d) : (∫ x in Ioc (-π) π, Sommerfeld.poissonKernel d x) = π := by
  have hp : (∫ x in (0:ℝ)..π, Sommerfeld.poissonKernel d x) = π/2 := by
    have he (x : ℝ) : Sommerfeld.poissonKernel d x = (sinh d / 2) * (1 / (cosh d - cos x)) := by
      have h := (den_pos hd x).ne'
      unfold Sommerfeld.poissonKernel
      field_simp
    rw [intervalIntegral.integral_of_le pi_pos.le]
    simp_rw [he]
    rw [integral_const_mul,Sommerfeld.poisson hd]
    have hs := (sinh_pos_iff.mpr hd).ne'
    field_simp

  have he := intervalIntegral.integral_comp_neg (a:=0) (b:=π) (Sommerfeld.poissonKernel d)
  have hs (x : ℝ) : Sommerfeld.poissonKernel d (-x) = Sommerfeld.poissonKernel d x := by
    rw [Sommerfeld.poissonKernel,Sommerfeld.poissonKernel,cos_neg]
  simp only [hs,neg_zero] at he
  have hc := kernel_cont hd
  rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π),← he,hp]
  ring

lemma tail {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) (hd : 0 < d) {x : ℝ}
    (hx : |x| ≤ π) (hx' : r ≤ |x|) :
    Sommerfeld.poissonKernel d x ≤ sinh d / (2*(1 - cos r)) := by
  have h : cos r < 1 := by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hr' hr
  have hs := cos_le_cos_of_nonneg_of_le_pi hr.le hx hx'
  rw [cos_abs] at hs
  exact div_le_div_of_nonneg_left (sinh_pos_iff.mpr hd).le (by linarith)
    (by linarith [one_le_cosh d])

lemma estimate {f : ℝ → ℝ} {B r ε : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hr : 0 < r) (hr' : r ≤ π) (hε : 0 < ε)
    (h : ∀ x, |x| < r → |f x - f 0| ≤ ε) (hd : 0 < d) :
    ‖(∫ x in Ioc (-π) π, Sommerfeld.poissonKernel d x * f x) - π * f 0‖ ≤
      π * ε + (π-(-π))*(sinh d / (2*(1 - cos r)) * (2*B)) := by
  have h₀ : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hp : IntegrableOn (Sommerfeld.poissonKernel d) (Ioc (-π) π) :=
    ((kernel_cont hd).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi : IntegrableOn (fun x => Sommerfeld.poissonKernel d x * f x) (Ioc (-π) π) := by
    refine (hp.mul_const B).mono' (((kernel_cont hd).measurable.mul hf).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (kernel_pos hd _)]
    exact mul_le_mul_of_nonneg_left (hb _) (kernel_pos hd _).le
  let A := sinh d / (2*(1 - cos r)) * (2*B)
  have ha : 0 ≤ A := mul_nonneg (div_nonneg (sinh_pos_iff.mpr hd).le
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _)))) (by positivity)
  have hm : (∫ x in Ioc (-π) π, Sommerfeld.poissonKernel d x * ε + A) = π * ε + (π-(-π))*A := by
    rw [integral_add (hp.mul_const ε) (integrable_const _),integral_mul_const,mass hd,
      setIntegral_const,volume_real_Ioc_of_le (neg_le_self pi_pos.le),smul_eq_mul]
  have h₁ : π * f 0 = ∫ x in Ioc (-π) π, Sommerfeld.poissonKernel d x * f 0 := by
    rw [integral_mul_const,mass hd]
  rw [← hm,h₁,← integral_sub hi (hp.mul_const _)]
  apply norm_integral_le_of_norm_le ((hp.mul_const ε).add (integrable_const A))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  change ‖Sommerfeld.poissonKernel d x * f x - Sommerfeld.poissonKernel d x * f 0‖ ≤ Sommerfeld.poissonKernel d x * ε + A
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (kernel_pos hd _)]
  by_cases hx' : |x| < r
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (h _ hx') (kernel_pos hd _).le) ha
  have hu := tail hr hr' hd (abs_le.mpr ⟨hx.1.le,hx.2⟩) (le_of_not_gt hx')
  exact le_add_of_nonneg_of_le (mul_nonneg (kernel_pos hd _).le hε.le)
    (mul_le_mul hu ((abs_sub _ _).trans (by linarith [hb x,hb 0])) (abs_nonneg _)
      ((kernel_pos hd _).le.trans hu))

theorem approximate {f : ℝ → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hc : ContinuousAt f 0) :
    Tendsto (fun d => ∫ x in Ioc (-π) π, Sommerfeld.poissonKernel d x * f x)
      (𝓝[>] (0:ℝ)) (𝓝 (π * f 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/(2*π) := by positivity
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc _ hε'
  let δ := min r π
  have hδ : 0 < δ := lt_min hr pi_pos
  have hδ' : δ ≤ π := min_le_right _ _
  have hu (x : ℝ) (hx : |x| < δ) : |f x - f 0| ≤ ε/(2*π) := by
    have h₀ := h (x := x) (by simpa only [Real.dist_eq,sub_zero] using (hx.trans_le (min_le_left _ _)))
    rw [Real.dist_eq] at h₀
    exact h₀.le
  let F (d : ℝ) := (π-(-π))*(sinh d / (2*(1 - cos δ)) * (2*B))
  have hF : Continuous F := by unfold F; fun_prop
  have hz : F 0 < ε/2 := by simp [F,half_pos hε]
  filter_upwards [self_mem_nhdsWithin,
    (hF.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (eventually_lt_nhds hz)] with d hd he
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (estimate hf hb hδ hδ' hε' hu hd)
  change π * (ε/(2*π)) + F d < ε
  rw [show π * (ε/(2*π)) = ε/2 by field_simp]
  linarith

end Polygon.CornerRate.Angle.Geometric
