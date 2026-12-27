import Polygon.OrbitHexWaveCosineTail

/-! # Spectral localization on every disk at least a fixed multiple of the packet scale -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter MeasureTheory Transfer Tail

variable {C : Cutoff} {δ : ℝ}

theorem shrinking_cosine (hc : Away C) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, ∀ s h : ℝ, 0 < h → ∀ r : ℝ, δ*√h ≤ r →
      ‖U K s * band K C h - localCos K hc s h r‖ ≤ M * h^k := by
  let a := 2*π/δ
  have ha : 0 < a := by unfold a; positivity
  let F (τ : ℝ) := ‖τ‖^(2*k) * ‖signal hc τ‖
  have hi : Integrable F := (signal hc).integrable_pow_mul volume (2*k)
  have hn (τ : ℝ) : 0 ≤ F τ := by unfold F; positivity
  have hw : 0 ≤ ∫ τ, F τ := integral_nonneg hn
  refine ⟨a^(2*k) * (∫ τ, F τ) * 2,by positivity,fun K s h hh r hr => ?_⟩
  rw [local_error K hc s r hh]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [superposition_apply]
  let c := a^(2*k) * h^k * (2 * ‖v‖)
  have hcp : 0 ≤ c := by unfold c; positivity
  have he : ∀ᵐ τ ∂volume.restrict (near h r)ᶜ, ‖density K hc s h v τ‖ ≤ F τ * c := by
    filter_upwards [ae_restrict_mem (near_measurable h r).compl] with τ ht
    have hp : 1 ≤ a*√h*‖τ‖ := by
      change ¬ |2*π*h*τ| < r at ht
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π*h)] at ht
      have hu := hr.trans (le_of_not_gt ht)
      apply le_of_mul_le_mul_right _ (show 0 < δ*√h by positivity)
      rw [one_mul]
      refine hu.trans (le_of_eq ?_)
      unfold a
      rw [show 2*π/δ*√h*‖τ‖*(δ*√h) = 2*π*(√h)^2*|τ| by
        rw [Real.norm_eq_abs]; field_simp]
      rw [sq_sqrt hh.le]
    refine (density_norm K hc s h v τ).trans ?_
    calc
      _ ≤ (a*√h*‖τ‖)^(2*k) * (‖signal hc τ‖ * (2*‖v‖)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp)
      _ = F τ * c := by unfold F c;rw [mul_pow,mul_pow,pow_mul (√h),sq_sqrt hh.le];ring
  refine (norm_integral_le_of_norm_le (hi.integrableOn.mul_const c) he).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right
    (setIntegral_le_integral hi (Eventually.of_forall hn)) hcp).trans (le_of_eq (by unfold c;ring))

end Polygon.Hexagon.Packet.Spectral
