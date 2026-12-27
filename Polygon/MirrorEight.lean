import Polygon.MirrorGrid

/-! The exceptional four-angle grid for octagons. Adjacent depths combine to give
a single fourth harmonic, making the exceptional set explicit. -/
noncomputable section
namespace Polygon.Mirror
open Real Finset

/-- Constancy on a grid, with all denominators defined. -/
def OnGrid (n : ℕ) (θ S a b τ : ℝ) : Prop :=
  (∀ m : ℤ, sin (θ + shift n τ m) ≠ 0) ∧
  (∀ m : ℤ, pair θ S a b (shift n τ m) = pair θ S a b τ)

variable {θ S a b τ : ℝ}

private lemma opposite : pair θ S a b (τ+π) = -pair θ S a b τ := by
  rw [pair, pair, radius, radius, ← add_assoc, sin_add_pi, cos_add_pi, sin_add_pi, div_neg_eq_neg_div]
  ring

lemma quarter (h : OnGrid 8 θ S a b τ) :
    (sin (θ+τ) ≠ 0 ∧ cos (θ+τ) ≠ 0) ∧
    pair θ S a b τ = 0 ∧ pair θ S a b (τ+π/2) = 0 := by
  have h₁ : shift 8 τ (-1) = τ+π/2 := by norm_num [shift]; ring
  have h₂ : shift 8 τ (-2) = τ+π := by norm_num [shift]; ring
  have ho := h.2 (-2)
  rw [h₂, opposite] at ho
  have he : pair θ S a b τ = 0 := by linarith
  refine ⟨⟨?_,?_⟩,he,?_⟩
  · simpa [shift] using h.1 0
  · simpa only [h₁, ← add_assoc, sin_add_pi_div_two] using h.1 (-1)
  · rw [← h₁, h.2, he]

lemma quarter_zero (h : OnGrid 8 θ 0 a b τ) : a = 0 ∧ b = 0 := by
  obtain ⟨_, h₀, h₁⟩ := quarter h
  simp only [pair, sin_add_pi_div_two, cos_add_pi_div_two, mul_zero,
    zero_mul, add_zero] at h₀ h₁
  constructor
  · linear_combination cos τ * h₀ - sin τ * h₁ - a * sin_sq_add_cos_sq τ
  · linear_combination sin τ * h₀ + cos τ * h₁ - b * sin_sq_add_cos_sq τ

/-- The first harmonic at one depth after clearing both quarter-turn denominators. -/
lemma quarter_eq (h : OnGrid 8 θ S a b τ) :
    a * sin (2*(θ+τ)) + 4*S*sin θ*cos (2*(θ+τ) - θ) = 0 := by
  obtain ⟨⟨hs,hc⟩, h₀, h₁⟩ := quarter h
  simp only [pair, radius, ← add_assoc, sin_add_pi_div_two, cos_add_pi_div_two] at h₀ h₁
  field_simp at h₀ h₁
  rw [sin_two_mul, show 2*(θ+τ)-θ = τ+(θ+τ) by ring, cos_add τ (θ+τ)]
  linear_combination 2 * cos τ * cos (θ+τ) * h₀ - 2 * sin τ * sin (θ+τ) * h₁ -
    2 * a * sin (θ+τ) * cos (θ+τ) * sin_sq_add_cos_sq τ

lemma adjacent_eq {a' b' : ℝ} (h : OnGrid 8 θ S a b τ)
    (h' : OnGrid 8 θ S a' b' (τ+π/4)) :
    (a+a') * sin (4*(θ+τ)) + 8*S*sin θ*cos (4*(θ+τ)-θ) = 0 := by
  have h₁ := quarter_eq h'
  rw [show 2*(θ+(τ+π/4)) = 2*(θ+τ)+π/2 by ring, sin_add_pi_div_two,
    show 2*(θ+τ)+π/2-θ = (2*(θ+τ)-θ)+π/2 by ring, cos_add_pi_div_two] at h₁
  rw [show 4*(θ+τ)-θ = (2*(θ+τ)-θ)+2*(θ+τ) by ring, cos_add,
    show 4*(θ+τ) = 2*(2*(θ+τ)) by ring, sin_two_mul]
  linear_combination 2 * cos (2*(θ+τ)) * quarter_eq h + 2 * sin (2*(θ+τ)) * h₁

/-- On the octagonal grid constancy for all depths forces the mean length variation
to vanish, away from the explicit exceptional phase. -/
theorem octagon_zero {A B : ZMod 8 → ℝ} (ha : ∑ j, A j = 0)
    (hθ : sin θ ≠ 0) (hg : cos (4*(θ+τ)-θ) ≠ 0)
    (h : ∀ j : ℕ, OnGrid 8 θ S (A j+A (-↑j)) (B j+B (-↑j)) (τ+π*j/4)) : S = 0 := by
  let D (j : ZMod 8) := A j + A (-j)
  have hd : ∑ j, D j = 0 := by
    have hn : ∑ j, A (-j) = 0 := Equiv.sum_comp (Equiv.neg (ZMod 8)) A |>.trans ha
    simp [D, sum_add_distrib, ha, hn]
  have he (i : ZMod 8) :
      (D i+D (i+1)) * sin (4*(θ+τ)) + 8*S*sin θ*cos (4*(θ+τ)-θ) = 0 := by
    have h' := h (i.val+1)
    rw [show τ+π*((↑(i.val+1 : ℕ)):ℝ)/4 = (τ+π*i.val/4)+π/4 by push_cast; ring] at h'
    have hi := adjacent_eq (h i.val) h'
    rw [show 4*(θ+(τ+π*(i.val:ℝ)/4))-θ = (4*(θ+τ)-θ)+i.val*π by ring,
      cos_add_nat_mul_pi, show 4*(θ+(τ+π*(i.val:ℝ)/4)) = 4*(θ+τ)+i.val*π by ring,
      sin_add_nat_mul_pi, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hi
    apply mul_left_cancel₀ (pow_ne_zero i.val (by norm_num : (-1:ℝ) ≠ 0))
    unfold D
    linear_combination hi
  have ht : ∑ i, D (i+1) = 0 := Equiv.sum_comp (Equiv.addRight (1 : ZMod 8)) D |>.trans hd
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_add_distrib, ← sum_mul, sum_add_distrib, ht, hd] at hs
  simpa [ZMod.card, hθ, hg] using hs

end Polygon.Mirror

