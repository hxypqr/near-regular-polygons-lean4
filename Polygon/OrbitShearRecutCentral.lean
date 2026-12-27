import Polygon.OrbitShearRecutPrimitive

/-! # A central-slope crossing requires at most one change of tile

This is an integer bound on the cylinder lift. The strict inequality
at an intermediate chord rules out the endpoint ambiguity. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real
variable {n : ℕ}

lemma height_nonneg (hn : 5 ≤ n) {i : ℕ} (hi : i ≤ n) : 0 ≤ height n i := by
  have hp : (i:ℝ) * (π/n) ≤ π := by
    have h := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ n by exact_mod_cast hi)
      (show 0 ≤ π/n by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at h
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) hp) (Twist.trig_pos hn).1.le

lemma small_integer {P d a : ℝ} (k : ℤ) (hP : 0 < P)
    (hd : |d| < P/2) (ha : |a| ≤ P/2) (hk : a = d + k*P) : k = 0 := by
  obtain ⟨h₀,h₁⟩ := abs_lt.mp hd
  obtain ⟨h₂,h₃⟩ := abs_le.mp ha
  have hu : (k:ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith : k*P < (1:ℝ)*P) hP.le
  have hl : (-1:ℝ) < k := lt_of_mul_lt_mul_right (by linarith : (-1:ℝ)*P < k*P) hP.le
  have : k < 1 := by exact_mod_cast hu
  have : -1 < k := by exact_mod_cast hl
  omega

lemma half_integer {P d a : ℝ} (k : ℤ) (hP : 0 < P)
    (hd : |d| < P) (ha : |a| ≤ P/2) (hk : a = d + P/2 + k*P) :
    a = d + P/2 ∨ a = d - P/2 := by
  obtain ⟨h₀,h₁⟩ := abs_lt.mp hd
  obtain ⟨h₂,h₃⟩ := abs_le.mp ha
  have hu : (k:ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith : k*P < (1:ℝ)*P) hP.le
  have hl : (-2:ℝ) < k := lt_of_mul_lt_mul_right (by linarith : (-2:ℝ)*P < k*P) hP.le
  have : k < 1 := by exact_mod_cast hu
  have : -2 < k := by exact_mod_cast hl
  rcases show k = 0 ∨ k = -1 by omega with rfl|rfl
  · exact .inl (by simpa using hk)
  · right
    push_cast at hk
    linarith

namespace Cell
variable {C D : Cell n} {x y : ℝ}

def simple (C : Cell n) (m : ℝ) : Prop :=
  let d := C.v - C.u
  let H := circumference n C.j / 2
  let z := m * width n C.j
  if C.left = C.right then z = d else z = d + H ∨ z = d - H

lemma interior_bound (hn : 5 ≤ n) (hi : ¬C.begins ∨ ¬C.ends) :
    |C.v-C.u| < if C.left = C.right then circumference n C.j / 2 else circumference n C.j := by
  have h₀ : |C.u| ≤ height n C.start / 2 := C.lower
  have h₁ : |C.v| ≤ height n C.stop / 2 := C.upper
  have hsum : |C.v-C.u| < height n C.stop / 2 + height n C.start / 2 := by
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rcases hi with hi|hi
    · exact add_lt_add_of_le_of_lt h₁ (h₀.lt_of_ne hi)
    · exact add_lt_add_of_lt_of_le (h₁.lt_of_ne hi) h₀
  apply hsum.trans_le
  have ha := height_nonneg hn C.valid
  have hb := height_nonneg hn (show C.j ≤ n by have := C.valid;omega)
  change height n C.stop / 2 + height n C.start / 2 ≤
    if C.left = C.right then (height n C.j+height n (C.j+2))/2 else height n C.j+height n (C.j+2)
  cases hl : C.left <;> cases hr : C.right <;> simp [stop,start,hl,hr] <;> linarith

theorem crosses.central (hn : 5 ≤ n) (hx : 0 < x) (hy : |y| ≤ Twist.c n*x/2)
    (h : C.crosses x y) (hi : ¬C.begins ∨ ¬C.ends) : C.simple (y/x) := by
  obtain ⟨k,hk⟩ := h
  have he : y/x * width n C.j = C.dest - C.origin + k*circumference n C.j := by
    rw [div_mul_eq_mul_div,hk,mul_div_cancel_left₀ _ hx.ne']
  have hp : 0 < circumference n C.j := by
    rw [cylinder]
    exact mul_pos (Twist.trig_pos hn).2.2.2 C.width_pos
  have hu : |y/x * width n C.j| ≤ circumference n C.j/2 := by
    rw [abs_mul,abs_div,abs_of_pos hx,abs_of_pos C.width_pos,cylinder]
    have h₀ : |y|/x ≤ Twist.c n/2 := (div_le_iff₀ hx).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_right h₀ C.width_pos.le]
  have hd := interior_bound hn hi
  unfold simple
  dsimp only
  split_ifs with hbit
  · rw [if_pos hbit] at hd
    have ho : C.dest - C.origin = C.v - C.u := by rw [dest,origin,hbit];ring
    rw [ho] at he
    rw [small_integer k hp hd hu he] at he
    simpa using he
  rw [if_neg hbit] at hd
  unfold dest origin at he
  cases hl : C.left <;> cases hr : C.right <;> simp [hl,hr] at hbit he
  · apply half_integer k hp hd hu
    linarith
  · apply half_integer (k-1) hp hd hu
    push_cast
    linarith

end Cell
end Polygon.Transfer.Shear.Axis.Strips

