import Polygon.OrbitTriangleShape

/-! Closed formulas for the external normal gaps along the isosceles arc. -/

noncomputable section
namespace Polygon.Triangle.Shape
open OrbitMark Real Tail.Fan CornerRate Tangential

def tau (s : ℝ) := arctan (√3 * s / (2+s))

lemma tilt0 (s : ℝ) : tilt (s • shear) 0 = tau s := by
  have hn : normal (0 : Fin 3) = π/3 := by norm_num [normal]
  have hf : face (π/3) (chord (s • shear) 0) = -(√3*s) / 2 := by
    simp [chord0, face, cos_pi_div_three, sin_pi_div_three]
    ring
  have ht : tangent (π/3) (chord (s • shear) 0) = (2+s) / 2 := by
    simp [chord0, tangent, face, cos_add_pi_div_two, sin_add_pi_div_two,
      cos_pi_div_three, sin_pi_div_three]
    linear_combination ((1+s) / 4) * sqrt3_sq
  rw [tilt, hn, hf, ht, ← neg_div, neg_neg, div_div_div_cancel_right₀ (by norm_num), tau]

lemma tilt1 (s : ℝ) : tilt (s • shear) 1 = 0 := by
  have hn : normal (1 : Fin 3) = π := by norm_num [normal, turn]; ring
  simp [tilt, hn, chord1, face]

lemma tilt2 (s : ℝ) : tilt (s • shear) 2 = -tau s := by
  have hn : normal (2 : Fin 3) = 2*π - π/3 := by norm_num [normal, turn]; ring
  have hf : face (2*π-π/3) (chord (s • shear) 2) = √3*s / 2 := by
    simp [chord2, face, cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_three, sin_pi_div_three]
    ring
  have ht : tangent (2*π-π/3) (chord (s • shear) 2) = (2+s) / 2 := by
    simp [chord2, tangent, face, cos_add_pi_div_two, sin_add_pi_div_two,
      cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_three, sin_pi_div_three]
    linear_combination ((1+s) / 4) * sqrt3_sq
  rw [tilt, hn, hf, ht, neg_div, div_div_div_cancel_right₀ (by norm_num), arctan_neg, tau]

lemma delta0 (s : ℝ) : delta (s • shear) 0 = 2*π/3 - tau s := by
  rw [delta, show (0 : Fin 3) + 1 = 1 by decide, tilt1, tilt0, add_zero]
  norm_num [turn]

lemma delta1 (s : ℝ) : delta (s • shear) 1 = 2*π/3 - tau s := by
  rw [delta, show (1 : Fin 3) + 1 = 2 by decide, tilt2, tilt1, sub_zero]
  norm_num [turn, sub_eq_add_neg]

lemma delta2 (s : ℝ) : delta (s • shear) 2 = 2*π/3 + 2*tau s := by
  rw [delta, show (2 : Fin 3) + 1 = 0 by decide, tilt0, tilt2]
  norm_num [turn]
  ring

end Polygon.Triangle.Shape
