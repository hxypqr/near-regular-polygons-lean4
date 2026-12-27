import Polygon.OrbitHexWaveCosineIdentity

/-! Rapid operator norm decay away from the chosen travel time.
The bound is uniform in the body and the time center. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter MeasureTheory Transfer Tail

variable {C : Cutoff}

def near (h δ : ℝ) := {τ : ℝ | |2*π*h*τ| < δ}

lemma near_measurable (h δ : ℝ) : MeasurableSet (near h δ) :=
  measurableSet_lt (by fun_prop) measurable_const

lemma cosine_tail (hc : Away C) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, ∀ s h : ℝ, 0 < h →
      ‖superposition K hc s h (near h δ)ᶜ‖ ≤ M * h^k := by
  let a := 2*π/δ
  have ha : 0 < a := by unfold a; positivity
  let F (τ : ℝ) := ‖τ‖^k * ‖signal hc τ‖
  have hi : Integrable F := (signal hc).integrable_pow_mul volume k
  have hn (τ : ℝ) : 0 ≤ F τ := by unfold F; positivity
  have hw : 0 ≤ ∫ τ, F τ := integral_nonneg hn
  refine ⟨a^k * (∫ τ, F τ) * 2,by positivity,fun K s h hh => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [superposition_apply]
  let c := a^k * h^k * (2 * ‖v‖)
  have hcp : 0 ≤ c := by unfold c; positivity
  have he : ∀ᵐ τ ∂volume.restrict (near h δ)ᶜ, ‖density K hc s h v τ‖ ≤ F τ * c := by
    filter_upwards [ae_restrict_mem (near_measurable h δ).compl] with τ ht
    have hp : 1 ≤ a*h*‖τ‖ := by
      change ¬ |2*π*h*τ| < δ at ht
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π*h)] at ht
      unfold a
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_le_div hd,Real.norm_eq_abs]
      exact le_of_not_gt ht
    refine (density_norm K hc s h v τ).trans ?_
    calc
      _ ≤ (a*h*‖τ‖)^k * (‖signal hc τ‖ * (2*‖v‖)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp)
      _ = F τ * c := by unfold F c;rw [mul_pow,mul_pow];ring
  refine (norm_integral_le_of_norm_le (hi.integrableOn.mul_const c) he).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right
    (setIntegral_le_integral hi (Eventually.of_forall hn)) hcp).trans (le_of_eq (by unfold c;ring))

def localCos (K : Body) (hc : Away C) (s h δ : ℝ) :=
  superposition K hc s h (near h δ)

lemma local_error (K : Body) (hc : Away C) (s δ : ℝ) {h : ℝ} (hh : 0 < h) :
    U K s * band K C h - localCos K hc s h δ = superposition K hc s h (near h δ)ᶜ := by
  rw [← cosine_inversion K hc s hh]
  apply sub_eq_iff_eq_add'.mpr
  ext1 v
  simp only [_root_.add_apply,localCos,superposition_apply,setIntegral_univ]
  exact (integral_add_compl (near_measurable h δ) (density_integrable K hc s h v)).symm

theorem rapid_local (hc : Away C) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, ∀ s h : ℝ, 0 < h →
      ‖U K s * band K C h - localCos K hc s h δ‖ ≤ M * h^k := by
  obtain ⟨M,hM,h⟩ := cosine_tail hc hd k
  refine ⟨M,hM,fun K s t ht => ?_⟩
  rw [local_error K hc s δ ht]
  exact h _ _ _ ht

end Polygon.Hexagon.Packet.Spectral
