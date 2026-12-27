import Polygon.OrbitShearOrbitGrowth

/-! # Coordinates, rotations, and reflections of neighboring sector rays -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Fan
open Real
variable {n i : ℕ} {a b x y : ℝ}

def X (n i : ℕ) (a b : ℝ) := sin (i*(π/n))*a + sin ((i+1)*(π/n))*b
def Y (n i : ℕ) (a b : ℝ) := cos (i*(π/n))*a + cos ((i+1)*(π/n))*b

lemma sector_zero (n : ℕ) (a b : ℝ) :
    X n 0 a b = sin (π/n)*b ∧ Y n 0 a b = a + cos (π/n)*b := by simp [X,Y]

lemma ray_flip (hn : 5 ≤ n) (hi : i ≤ n) :
    sin ((n-i:ℕ)*(π/n)) = sin (i*(π/n)) ∧
    cos ((n-i:ℕ)*(π/n)) = -cos (i*(π/n)) := by
  rw [Nat.cast_sub hi,sub_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact ⟨sin_pi_sub _,cos_pi_sub _⟩

lemma sector_flip (hn : 5 ≤ n) (hi : i < n) (a b : ℝ) :
    X n (n-(i+1)) b a = X n i a b ∧ Y n (n-(i+1)) b a = -Y n i a b := by
  unfold X Y
  rw [← Nat.cast_succ,← Nat.cast_succ,show (n-(i+1)).succ = n-i by omega,
    (ray_flip hn (by omega : i+1 ≤ n)).1,(ray_flip hn (by omega : i ≤ n)).1,
    (ray_flip hn (by omega : i+1 ≤ n)).2,(ray_flip hn (by omega : i ≤ n)).2]
  constructor <;> ring

lemma sector_last (hn : 5 ≤ n) (a b : ℝ) :
    X n (n-1) a b = sin (π/n)*a ∧ Y n (n-1) a b = -(b + cos (π/n)*a) := by
  have e := sector_flip hn (by omega : 0 < n) b a
  rwa [(sector_zero n b a).1,(sector_zero n b a).2] at e

lemma sector_rotate (n i : ℕ) (a b : ℝ) :
    rotX n 1 (X n (i+1) a b) (Y n (i+1) a b) = X n i a b ∧
    rotY n 1 (X n (i+1) a b) (Y n (i+1) a b) = Y n i a b := by
  have e (j : ℝ) :
      cos (π/n)*sin ((j+1)*(π/n))-sin (π/n)*cos ((j+1)*(π/n)) = sin (j*(π/n)) ∧
      sin (π/n)*sin ((j+1)*(π/n))+cos (π/n)*cos ((j+1)*(π/n)) = cos (j*(π/n)) := by
    simp only [add_mul,one_mul,sin_add,cos_add]
    constructor
    · linear_combination sin (j*(π/n))*sin_sq_add_cos_sq (π/n)
    · linear_combination cos (j*(π/n))*sin_sq_add_cos_sq (π/n)
  simp only [rotX,rotY,X,Y,Nat.cast_add,Nat.cast_one,one_mul]
  constructor
  · linear_combination a*(e i).1 + b*(e (i+1)).1
  · linear_combination a*(e i).2 + b*(e (i+1)).2

lemma sector_norm (n i : ℕ) (a b : ℝ) :
    X n i a b ^ 2 + Y n i a b ^ 2 = a^2 + 2*cos (π/n)*a*b + b^2 := by
  induction i with
  | zero =>
    rw [(sector_zero n a b).1,(sector_zero n a b).2]
    linear_combination b^2*sin_sq_add_cos_sq (π/n)
  | succ i ih =>
    rw [← rotation_norm n 1,(sector_rotate n i a b).1,(sector_rotate n i a b).2,ih]

/-- Use the upper bound `i<n` and the global sign to avoid wrapping
indices when checking the shear action. -/
def Has (n : ℕ) (x y : ℝ) :=
  ∃ i < n, ∃ a b, Pair n a b ∧
    ((x = X n i a b ∧ y = Y n i a b) ∨ (x = -X n i a b ∧ y = -Y n i a b))

theorem has_sector (hi : i < n) (h : Pair n a b) : Has n (X n i a b) (Y n i a b) :=
  ⟨i,hi,a,b,h,.inl ⟨rfl,rfl⟩⟩

lemma Has.neg (h : Has n x y) : Has n (-x) (-y) := by
  obtain ⟨i,hi,a,b,hp,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨i,hi,a,b,hp,.inr ⟨rfl,rfl⟩⟩
  · rw [neg_neg,neg_neg]
    exact has_sector hi hp

lemma Has.reflect (hn : 5 ≤ n) (h : Has n x y) : Has n (-x) y := by
  obtain ⟨i,hi,a,b,hp,hxy⟩ := h
  have he := has_sector (by omega : n-(i+1) < n) (hp.swap hn)
  rw [(sector_flip hn hi a b).1,(sector_flip hn hi a b).2] at he
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa using he.neg
  · simpa using he

end Polygon.Transfer.Shear.Axis.Fan

