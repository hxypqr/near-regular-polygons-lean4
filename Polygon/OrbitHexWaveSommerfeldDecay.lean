import Polygon.OrbitHexWaveCosineRoll

/-! Absolute decay of each mode of a sharply time-truncated window.
The two endpoints cost exactly one integration by parts. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real MeasureTheory Transfer Set
open scoped SchwartzMap

namespace Window

theorem oscillatory (f : 𝓢(ℝ,ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a b : ℝ), a ≤ b → ∀ (q : ℝ → ℂ) (w : ℂ),
      (∀ x, ‖q x‖ = 1) → (∀ x, HasDerivAt q (q x * w) x) →
      ‖∫ x in Ioo a b, f x * q x‖ * ‖w‖ ≤ M := by
  let g := SchwartzMap.derivCLM ℝ ℂ f
  let B := SchwartzMap.seminorm ℝ 0 0 f
  have hB (x : ℝ) : ‖f x‖ ≤ B := f.norm_le_seminorm ℝ x
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hi : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨B+B+(∫ x, ‖g x‖),by positivity,fun a b hab q w hq hw => ?_⟩
  have hc : Continuous q := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=a) (b:=b) (u':=g) (v':=fun x => q x * w) f.continuous.continuousOn hc.continuousOn
    (fun x _ => f.hasDerivAt x) (fun x _ => hw x)
    (g.continuous.intervalIntegrable _ _) ((hc.mul continuous_const).intervalIntegrable _ _)
  simp_rw [← mul_assoc] at he
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo] at he
  rw [← norm_mul,he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_mul,hq,hq,mul_one,mul_one]
    exact add_le_add (hB b) (hB a)
  · refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_mul,hq,mul_one]
    exact setIntegral_le_integral g.integrable.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)

def term {C : Cutoff} (hc : Away C) (s h δ ξ : ℝ) : ℂ :=
  ∫ τ in near h δ, signal hc τ * phase (-(s + 2*π*h*τ) * ξ)

theorem term_decay {C : Cutoff} (hc : Away C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s h δ ξ : ℝ, 0 < h → 0 < δ →
      ‖term hc s h δ ξ‖ * (h * |ξ|) ≤ M := by
  obtain ⟨M,hM,hm⟩ := oscillatory (signal hc)
  refine ⟨M,hM,fun s h δ ξ hh hd => ?_⟩
  let b := δ/(2*π*h)
  have hb : 0 < b := by unfold b; positivity
  have hn : near h δ = Ioo (-b) b := by
    ext τ
    change |2*π*h*τ| < δ ↔ -b < τ ∧ τ < b
    rw [← abs_lt,abs_mul,abs_of_pos (by positivity : 0 < 2*π*h)]
    unfold b
    rw [lt_div_iff₀ (by positivity),mul_comm |τ|]
  let w := (↑(-(2*π*h)*ξ) : ℂ) * Complex.I
  have hw : h * |ξ| ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_mul,norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*h),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hh.le (by linarith [pi_gt_three]))
      (abs_nonneg _)
  rw [term,hn]
  refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
    (hm (-b) b (by linarith) (fun τ => phase (-(s + 2*π*h*τ) * ξ)) w
      (fun _ => norm_phase _) ?_)
  intro τ
  have hp := (((((hasDerivAt_id' τ).const_mul (2*π*h)).const_add s).neg).mul_const ξ)
  simpa only [mul_one,phase,w] using! (hp.ofReal_comp.mul_const Complex.I).cexp

end Window
end Polygon.Hexagon.Packet.Spectral

