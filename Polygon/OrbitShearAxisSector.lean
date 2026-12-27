import Polygon.OrbitShearAxisMatrix

/-! Euclidean descent by one inverse twist. A sector index is
selected by testing signs on the n boundary rays. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real
variable {n : ℕ}

def cone (n : ℕ) (x y : ℝ) := 0 ≤ x ∧ cos (π/n)*x < sin (π/n)*y

def rotX (n j : ℕ) (x y : ℝ) :=
  cos (j*(π/n))*x - sin (j*(π/n))*y

def rotY (n j : ℕ) (x y : ℝ) :=
  sin (j*(π/n))*x + cos (j*(π/n))*y

lemma ray_succ (n j : ℕ) (x y : ℝ) :
    rotX n (j+1) x y = cos (π/n)*rotX n j x y - sin (π/n)*rotY n j x y := by
  unfold rotX rotY
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sin_add, cos_add]
  ring

lemma ray_last (hn : 5 ≤ n) {x y : ℝ} (h : cone n x y) :
    rotX n (n-1) x (y-Twist.c n*x) < 0 := by
  have hs : sin (π/n) ≠ 0 := (Unfolding.sin_pos (by omega)).ne'
  have hs' : sin (π/n)*Twist.c n = 2*cos (π/n) := by
    rw [Twist.c,Twist.angle,cot_eq_cos_div_sin]
    field_simp
  rw [rotX,Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),cos_pi_sub,sin_pi_sub,
    mul_sub, ← mul_assoc _ (Twist.c n),hs']
  linarith [h.2]

lemma sector (hn : 5 ≤ n) {x y : ℝ} (h : cone n x y) :
    ∃ j : ℕ, j ≤ n-2 ∧
      cone n (rotX n j x (y-Twist.c n*x)) (rotY n j x (y-Twist.c n*x)) := by
  let s := (Finset.range n).filter fun i => 0 ≤ rotX n i x (y-Twist.c n*x)
  have hz : 0 ∈ s := by simp [s,rotX,h.1,show 0 < n by omega]
  let j := s.max' ⟨0,hz⟩
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp (s.max'_mem ⟨0,hz⟩)
  have hjn := Finset.mem_range.mp hj
  have ne : j ≠ n-1 := by
    intro e
    change 0 ≤ rotX n j x _ at hj'
    rw [e] at hj'
    exact (ray_last hn h).not_ge hj'
  change j < n at hjn
  have hle : j ≤ n-2 := by omega
  refine ⟨j, hle, hj', ?_⟩
  by_contra! hneg
  have hin : j+1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    rw [ray_succ]
    exact sub_nonneg.mpr hneg⟩
  exact (Nat.not_succ_le_self j) (s.le_max' (j+1) hin)

lemma shorter (hn : 5 ≤ n) {x y : ℝ} (h : cone n x y) (hx : 0 < x) (j : ℕ) :
    (rotX n j x (y-Twist.c n*x))^2 + (rotY n j x (y-Twist.c n*x))^2 < x^2+y^2 := by
  have hc : 0 < Twist.c n := (Twist.trig_pos hn).2.2.2
  have hh : Twist.c n*x < 2*y := by
    rw [Twist.c, Twist.angle, cot_eq_cos_div_sin]
    have hs := Unfolding.sin_pos (n := n) (by omega)
    field_simp
    linarith [h.2]
  have hr (z : ℝ) : (rotX n j x z)^2+(rotY n j x z)^2=x^2+z^2 := by
    unfold rotX rotY
    linear_combination (x^2+z^2) * sin_sq_add_cos_sq (j*(π/n))
  rw [hr]
  nlinarith [mul_pos (mul_pos hc hx) (sub_pos.mpr hh)]

end Polygon.Transfer.Shear.Axis
