import Polygon.OrbitShearAxisSector

/-! In the basis e and Re, the rotated inverse twist is undone by
a single positive block whose entries are elementary chord lengths. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
variable {n j : ℕ}

private lemma zero_chord (hn : 5 ≤ n) : u n 0 = 0 := by
  apply Subtype.ext
  rw [u_val hn]
  simp [Unfolding.chord]

lemma elementary (hn : 5 ≤ n) (hj : j ≤ n-2) :
    ∃ b : Block n, b.matrix 0 0 = u n (j+1) ∧ b.matrix 0 1 = u n (j+2) ∧
      b.matrix 1 0 = u n j ∧ b.matrix 1 1 = u n (j+1) := by
  by_cases hj₀ : j = 0
  · subst j
    exact ⟨.shear 0 0, by simp [Block.matrix, u_one hn, zero_chord hn]⟩
  by_cases hj₁ : j = n-2
  · subst j
    have h₁ : u n (n-2+1) = 1 := by
      rw [show n-2+1=n-1 by omega,Compression.reflect hn (by omega),u_one hn]
    have h₂ : u n (n-2+2) = 0 := by
      rw [show n-2+2=n-0 by omega,Compression.reflect hn (by omega),zero_chord hn]
    exact ⟨.shear 1 0, by simp [Block.matrix,h₁,h₂,Compression.reflect hn (j:=2) (by omega)]⟩
  exact ⟨.middle j (by omega) (by omega), by simp [Block.matrix]⟩

lemma undo (hn : 5 ≤ n) (j : ℕ) (x y a b : ℝ)
    (hx : rotX n j x (y - Twist.c n*x) = sin (π/n)*b)
    (hy : rotY n j x (y - Twist.c n*x) = a + cos (π/n)*b) :
    x = sin (π/n) * ((u n j).val * a + (u n (j+1)).val * b) ∧
    y = ((u n (j+1)).val * a + (u n (j+2)).val * b) +
      cos (π/n)*((u n j).val * a + (u n (j+1)).val * b) := by
  let θ := π/n
  let φ := j*θ
  have hθ : sin θ ≠ 0 := (Unfolding.sin_pos (by omega)).ne'
  have hc : sin θ * Twist.c n = 2*cos θ := by
    rw [Twist.c, Twist.angle, cot_eq_cos_div_sin]
    change sin θ * (2 * (cos θ / sin θ)) = _
    field_simp
  have hu (k : ℕ) : sin θ*(u n k).val = sin (k*θ) := by
    rw [u_val hn]
    exact mul_div_cancel₀ _ hθ
  have h₁ : x = cos φ*(sin θ*b)+sin φ*(a+cos θ*b) := by
    rw [← hx, ← hy]
    unfold rotX rotY
    change x = cos φ*(cos φ*x-sin φ*(y-Twist.c n*x)) +
      sin φ*(sin φ*x+cos φ*(y-Twist.c n*x))
    linear_combination -x * sin_sq_add_cos_sq φ
  have h₂ : y-Twist.c n*x = -sin φ*(sin θ*b)+cos φ*(a+cos θ*b) := by
    rw [← hx, ← hy]
    unfold rotX rotY
    change y-Twist.c n*x = -sin φ*(cos φ*x-sin φ*(y-Twist.c n*x)) +
      cos φ*(sin φ*x+cos φ*(y-Twist.c n*x))
    linear_combination -(y-Twist.c n*x) * sin_sq_add_cos_sq φ
  have hu₁ : sin θ*(u n (j+1)).val = sin φ*cos θ+cos φ*sin θ := by
    rw [hu,Nat.cast_add,Nat.cast_one,add_mul,one_mul,sin_add]
  have hu₂ : sin θ*(u n (j+2)).val =
      (sin φ*cos θ+cos φ*sin θ)*cos θ + (cos φ*cos θ-sin φ*sin θ)*sin θ := by
    rw [show j+2=j+1+1 by rfl,hu]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [sin_add,sin_add,cos_add]
    unfold φ
    ring
  have hu₀ : sin θ*(u n j).val = sin φ := hu j
  have he : x = sin θ*((u n j).val*a+(u n (j+1)).val*b) := by
    linear_combination h₁ - a*hu₀ - b*hu₁
  refine ⟨he, mul_left_cancel₀ hθ ?_⟩
  change sin θ*y = sin θ*(((u n (j+1)).val*a+(u n (j+2)).val*b)+cos θ*_)
  linear_combination sin θ*h₂ + x*hc + cos θ*h₁ + cos θ*he - a*hu₁ - b*hu₂

end Polygon.Transfer.Shear.Axis
