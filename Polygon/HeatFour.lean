import Polygon.HeatFourProjection
import Polygon.HeatFourJet

/-! # Uniform obstruction at four additional heat times

At the original sampling times, projection gives control of the limiting
polygon direction by the relative cost of the cut. This cost must be
positive under normalization. The uniform jet bound and the third
divided difference then contradict even one-sided contact at the first
of the four smaller times. -/

noncomputable section
namespace Polygon.HeatSample
open OrbitFactor Filter Topology Real
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} [NeZero n]

theorem four_obstruction (A : Invariants n ι) (a : ℝ → Row ι) (t : κ → ℝ)
    (ht : ∀ i, 0 < t i) (hd : Detects A (a ∘ t))
    (htiny : ∀ v, Four.Expansion (fun s => a s v))
    (L : ℝ → ℝ) {e : ℝ} (he : 0 < e) (he' : e < 1/2) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ (v : ι → ℝ) (β : ℝ) (g : ℝ → ℝ),
      0 ≤ β → β + ‖v‖ = 1 → (v ≠ 0 → LimitDirection (imageBall A) (‖v‖⁻¹ • v)) →
      (∀ t, 0 < t → |g t| ≤ L t) →
      (β = 0 ∨ Four.bracket e (fun x => g (x^2*T)) ≤ -exp (-0.28/T)) →
      (∀ i, a (t i) v = β * g (t i)) →
      Four.Contact e β (fun x => a (x^2*T) v) (fun x => g (x^2*T)) → False := by
  obtain ⟨M,hM,hm⟩ := projection (imageBall A) (a ∘ t) hd
  obtain ⟨p,q,r,C,hC,h⟩ := uniform_jet a htiny
  let B := M * ‖L ∘ t‖
  have hB : 0 ≤ B := mul_nonneg hM.le (norm_nonneg _)
  filter_upwards [Four.uniform he he' (mul_nonneg hC hB),
    (Four.scaled_time he).eventually h,
    (Four.scaled_time (by norm_num : (0:ℝ) < 1/2)).eventually h,
    (Four.scaled_time (by norm_num : (0:ℝ) < 3/4)).eventually h,
    (Four.scaled_time zero_lt_one).eventually h] with T hu h₁ h₂ h₃ h₄
  intro v β g hβ hn hv hg hb heq hc
  have hsize : ‖v‖ ≤ B*β := by
    refine (hm v hv).trans ?_
    unfold B
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM.le
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hβ)).mpr
    intro i
    rw [Real.norm_eq_abs,Function.comp_apply,heq,abs_mul,abs_of_nonneg hβ,mul_comm β]
    refine mul_le_mul_of_nonneg_right ((hg _ (ht i)).trans ?_) hβ
    apply (le_abs_self _).trans
    simpa only [Function.comp_apply,Real.norm_eq_abs] using norm_le_pi_norm (L ∘ t) i
  have hp : 0 < β := by
    by_contra! hz
    linarith only [hn,hsize,hz,mul_nonpos_of_nonneg_of_nonpos hB hz]
  have hsmall : C*‖v‖ ≤ C*B*β := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hsize hC
  refine hu β (p v) (q v) (r v) (fun x => a (x^2*T) v) (fun x => g (x^2*T)) hp
    ?_ (hb.resolve_left hp.ne') hc
  exact ⟨(h₁ v).trans (mul_le_mul_of_nonneg_right hsmall (exp_pos _).le),
    (h₂ v).trans (mul_le_mul_of_nonneg_right hsmall (exp_pos _).le),
    (h₃ v).trans (mul_le_mul_of_nonneg_right hsmall (exp_pos _).le),
    (h₄ v).trans (mul_le_mul_of_nonneg_right hsmall (exp_pos _).le)⟩

end Polygon.HeatSample
