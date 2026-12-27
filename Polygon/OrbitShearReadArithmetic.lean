import Polygon.Twist

/-! # Time arithmetic inside a linearly bounded vertical strip -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
variable {A B d u v w x y s : ℝ}

def radius (A B d : ℝ) := (1-d)*A+d*B

lemma interpolate (hs : s = 1 ∨ s = -1) (hd : d < 1)
    (hu : s*u < radius A B d) (hv : B < s*v)
    (he : v = u + (1-d)*w*y) :
    ∃ r : ℝ, d < r ∧ r < 1 ∧ u+(r-d)*w*y = s*radius A B r := by
  let a := radius A B d - s*u
  let b := s*v-B
  have ha : 0 < a := sub_pos.mpr hu
  have hb : 0 < b := sub_pos.mpr hv
  let t := a/(a+b)
  have ht : t*(a+b) = a := div_mul_cancel₀ _ (add_pos ha hb).ne'
  have h₀ : 0 < t := div_pos ha (add_pos ha hb)
  have h₁ : t < 1 := (div_lt_one (add_pos ha hb)).mpr (lt_add_of_pos_right _ hb)
  refine ⟨d+t*(1-d),by nlinarith,by nlinarith,?_⟩
  dsimp only [a,b,radius] at ht
  rw [he] at ht
  unfold radius
  rcases hs with rfl|rfl
  · linear_combination ht
  · linear_combination -ht

lemma offset (s : ℝ) (A B r : ℝ) :
    s*radius A B r - (-s*radius B A r) = s*(A+B) := by
  unfold radius
  ring

lemma duration (hx : 0 < x) (d w : ℝ) : (1-d)*(w/x)*x = (1-d)*w := by
  field_simp

end Polygon.Transfer.Shear.Axis.Strips.Scan

