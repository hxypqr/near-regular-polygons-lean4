import Polygon.WaveMirror

/-! # Linearizing the phase in the stationary-phase formula

After localization one sees (length(hZ)-L)/h in each profile. A
quadratic remainder in the lengths suffices for the required error on
every fixed marked ray. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Wave MeasureTheory Finset
open scoped ContDiff

lemma small_add {f g : ℝ → ℝ → ℝ} (hf : Wave.Small f) (hg : Wave.Small g) :
    Wave.Small (fun h s => f h s + g h s) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with h ha hb s hs
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha s hs) (hb s hs))

lemma small_sum {Γ : Type} (S : Finset Γ) (f : Γ → ℝ → ℝ → ℝ) (hf : ∀ i, Wave.Small (f i)) :
    Wave.Small (fun h s => ∑ i ∈ S, f i h s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,Eventually.of_forall fun h s _ => by simp⟩
  | @insert i S hi ih =>
    simpa only [sum_insert hi] using small_add (hf i) ih

lemma profile_lip (b : Band) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖b.profile d 0 x - b.profile d 0 y‖ ≤ C * ‖x - y‖ := by
  let C := ∫ ρ, ‖b.weight ρ * ρ‖
  have hi : Integrable (fun ρ => b.weight ρ * ρ) :=
    (b.continuous.mul continuous_id).integrable_of_hasCompactSupport
      (b.compact.mul_right (f' := id))
  refine ⟨C,integral_nonneg fun _ => norm_nonneg _,fun x y => ?_⟩
  apply Convex.norm_image_sub_le_of_norm_deriv_le (f := b.profile d 0)
    (fun t _ => (b.profile_derivative d 0 t).differentiableAt) _ (convex_univ)
    (Set.mem_univ _) (Set.mem_univ _)
  intro t _
  rw [(b.profile_derivative d 0 t).deriv]
  apply norm_integral_le_of_norm_le hi.norm
  apply Eventually.of_forall
  intro ρ
  rw [Band.kernel,norm_mul,pow_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

variable {E Γ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Γ]
    (b : Band) (d : ℕ) (w : Γ → ℝ) (ξ : Γ → Dual ℝ E)
    (length : Γ → E → ℝ) (L : ℝ)

def travelling (x : E) (h s : ℝ) :=
  ∑ i, w i * b.profile d 0 ((length i (h • s • x) - L) / h)

theorem linearize (x : E)
    (hL : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖length i (h • s • x) - L - h * ξ i (s • x)‖ ≤ C * h^2) :
    Wave.Small (fun h => travelling b d w length L x h - modelLine w ξ b d x) := by
  let term (i : Γ) (h s : ℝ) := w i * b.profile d 0 ((length i (h • s • x) - L) / h)
    - w i * b.profile d 0 (ξ i (s • x))
  have he : (fun h => travelling b d w length L x h - modelLine w ξ b d x) =
      fun h s => ∑ i, term i h s := by
    funext h s
    simp only [term,sum_sub_distrib,Pi.sub_apply,travelling,modelLine,model]
  rw [he]
  apply small_sum
  intro i
  obtain ⟨C,hC,hc⟩ := hL i
  obtain ⟨B,hB,hb⟩ := profile_lip b d
  refine ⟨‖w i‖ * B * C,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin,
    (show ∀ᶠ h in 𝓝[>] (0:ℝ), h < 1 from
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)] with h ht hp hu s hs
  change 0 < h at hp
  have hdiv : ‖(length i (h • s • x) - L)/h - ξ i (s • x)‖ ≤ C * h := by
    rw [show (length i (h • s • x) - L)/h - ξ i (s • x) =
      (length i (h • s • x) - L - h * ξ i (s • x))/h by field_simp,
      norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
    simpa only [sq,mul_assoc] using ht s hs
  have hpow := Real.rpow_le_rpow_of_exponent_ge hp hu.le (by norm_num : (1:ℝ)/4 ≤ 1)
  rw [Real.rpow_one] at hpow
  unfold term
  rw [← mul_sub,norm_mul,show ‖w i‖ * B * C * h^((1:ℝ)/4) =
    ‖w i‖ * (B * (C * h^((1:ℝ)/4))) by ring]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hb _ _).trans (mul_le_mul_of_nonneg_left
    (hdiv.trans (mul_le_mul_of_nonneg_left hpow hC)) hB)


theorem from_length {B : ℝ → E → ℝ} {p : ℝ}
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiffAt ℝ ∞ (B h) 0)
    (hL : ∀ (x : E) i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖length i (h • s • x) - L - h * ξ i (s • x)‖ ≤ C * h^2)
    (hr : ∀ x, Wave.Small (fun h => B h ∘ line x - travelling b d w length L x h))
    (hd : ∀ x, Wave.Loss p (fun h => B h ∘ line x - modelLine w ξ b d x)) :
    Wave.Estimates B w ξ b d p where
  smooth := hs
  approximation x := by
    have ht := small_add (hr x) (linearize b d w ξ length L x (hL x))
    obtain ⟨C,hC⟩ := ht
    refine ⟨C,?_⟩
    filter_upwards [hC] with h hh s hs'
    simpa only [Pi.sub_apply,sub_add_sub_cancel] using hh s hs'
  derivatives := hd

end Transfer
end Polygon
