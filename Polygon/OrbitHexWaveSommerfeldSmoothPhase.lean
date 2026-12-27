import Polygon.OrbitHexWaveSommerfeldSmoothDecay
import Polygon.OrbitHexWaveSommerfeldDecay

/-! Uniform frequency decay of the rescaled smooth slab test. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Set MeasureTheory Transfer NormalForm.Cone

variable {C : Cutoff} (W : Slab) (hc : Away C)

def single (h t ξ : ℝ) : ℂ :=
  ∫ τ, envelope W hc h t τ * phase (-(t + 2*π*h*τ) * ξ)

lemma smooth_ibp :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t h : ℝ), 0 < h → h ≤ 1 →
      ∀ (q : ℝ → ℂ) (w : ℂ), (∀ x, ‖q x‖ = 1) → (∀ x, HasDerivAt q (q x * w) x) →
      ‖∫ x, envelope W hc h t x * q x‖ * ‖w‖ ≤ M := by
  obtain ⟨F,hF,hp,hb⟩ := slope_control W hc
  refine ⟨∫ x, F x,integral_nonneg hp,fun t h hh hu q w hq hw => ?_⟩
  let a := 2*π*h
  have ha : 0 < a := by unfold a; positivity
  let l := (W.lo-t)/a
  let u := (W.hi-t)/a
  have hl : t+a*l = W.lo := by unfold l; rw [mul_div_cancel₀ _ ha.ne']; ring
  have hr : t+a*u = W.hi := by unfold u; rw [mul_div_cancel₀ _ ha.ne']; ring
  have hlu : l ≤ u := div_le_div_of_nonneg_right (show W.lo-t ≤ W.hi-t by linarith [W.ordered]) ha.le
  have hm (x : ℝ) : t+a*x ∈ Ioc W.lo W.hi ↔ x ∈ Ioc l u := by
    rw [mem_Ioc,mem_Ioc]
    unfold l u
    rw [div_lt_iff₀ ha,le_div_iff₀ ha,mul_comm x a]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hi : (∫ x, envelope W hc h t x * q x) =
      ∫ x in l..u, weight W hc h t x * q x := by
    rw [intervalIntegral.integral_of_le hlu,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ioc l u
    · rw [indicator_of_mem hx,envelope,gate,indicator_of_mem ((hm x).mpr hx)]
      rfl
    · rw [indicator_of_notMem hx,envelope,gate,indicator_of_notMem (mt (hm x).mp hx),
        mul_zero,zero_mul]
  have hq' : Continuous q := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have hf : Continuous (weight W hc h t) :=
    continuous_iff_continuousAt.mpr fun x => (weight_deriv W hc h t x).continuousAt
  have hs := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=l) (b:=u) (u':=slope W hc h t) (v':=fun x => q x * w)
    hf.continuousOn hq'.continuousOn (fun x _ => weight_deriv W hc h t x)
    (fun x _ => hw x) ((slope_cont W hc h t).intervalIntegrable _ _)
    ((hq'.mul continuous_const).intervalIntegrable _ _)
  have h₀ : weight W hc h t l = 0 := by rw [weight,hl,W.left.eq_of_nhds,mul_zero]
  have h₁ : weight W hc h t u = 0 := by rw [weight,hr,W.right.eq_of_nhds,mul_zero]
  simp_rw [← mul_assoc] at hs
  rw [intervalIntegral.integral_mul_const,h₀,h₁,zero_mul,zero_mul,sub_zero,zero_sub] at hs
  rw [hi,← norm_mul,hs,norm_neg,intervalIntegral.integral_of_le hlu]
  refine (norm_integral_le_of_norm_le hF.integrableOn ?_).trans
    (setIntegral_le_integral hF (Eventually.of_forall hp))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul,hq,mul_one]
  exact hb h t x hh hu (Ioc_subset_Icc_self ((hm x).mpr hx))

lemma single_decay :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s h ξ : ℝ, 0 < h → h ≤ 1 →
      ‖single W hc h s ξ‖ * (h * |ξ|) ≤ M := by
  obtain ⟨M,hM,hm⟩ := smooth_ibp W hc
  refine ⟨M,hM,fun s h ξ hh hu => ?_⟩
  let w := (↑(-(2*π*h)*ξ) : ℂ) * Complex.I
  have hw : h * |ξ| ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_mul,norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*h),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hh.le (by linarith [pi_gt_three]))
      (abs_nonneg _)
  rw [single]
  refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
    (hm s h hh hu (fun τ => phase (-(s + 2*π*h*τ) * ξ)) w
      (fun _ => norm_phase _) ?_)
  intro τ
  have hp := (((((hasDerivAt_id' τ).const_mul (2*π*h)).const_add s).neg).mul_const ξ)
  simpa only [mul_one,phase,w] using! (hp.ofReal_comp.mul_const Complex.I).cexp

end Polygon.Hexagon.Packet.Spectral.Window

