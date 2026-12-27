import Polygon.OrbitCylinderAngular

/-! # First variation of the directions in a developed strip -/
noncomputable section
namespace Polygon.Mirror.Cylinder
open Finset

variable {n : ℕ} [NeZero n] (η : ZMod n → ℝ) (j : ZMod n)

/-- Angle variation of the s-th edge after the first s mirror reflections. -/
def turned (s : ℕ) :=
  2 * ∑ k ∈ range s, (-1 : ℝ)^k * η (j+k) + (-1 : ℝ)^s * η (j+s)

lemma residual_shift (s : ℕ) :
    residual η (j+s) = (-1:ℝ)^s * residual η j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, ← add_assoc, alternating_residual η, ih, pow_succ]
    ring

lemma turned_formula (s : ℕ) :
    turned η j s = η j - angular η j + (-1:ℝ)^s * angular η (j+s) + s * residual η j := by
  induction s with
  | zero => simp [turned]
  | succ s ih =>
    have h : (-1:ℝ)^s * residual η (j+s) = residual η j := by
      rw [residual_shift, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    conv_lhs at h => unfold residual
    unfold turned at ih ⊢
    rw [sum_range_succ, pow_succ, Nat.cast_succ, Nat.cast_succ, ← add_assoc j]
    linear_combination ih + h

lemma turn_sum (l : ℕ) (hl : n ∣ l) (i : ZMod n) :
    (∑ m ∈ range l, angular η (i + 2*(m:ZMod n))) = 0 := by
  obtain ⟨W,hW⟩ := angular_second η
  let f (k : ℕ) := W (i + 2*(k:ZMod n))
  have ht (m : ℕ) : angular η (i+2*(m:ZMod n)) = f (m+1) - f m := by
    unfold f
    rw [hW, Nat.cast_succ, show i + 2*(m:ZMod n)+1+1 = i + 2*((m:ZMod n)+1) by ring]
  simp_rw [ht]
  rw [sum_range_sub f]
  obtain ⟨k,rfl⟩ := hl
  simp [f]

def spin (l : ℕ) := η j - angular η j + l * residual η j

private lemma sum_linear (a b : ℝ) (l : ℕ) :
    ∑ k ∈ range l, (a + (2*(k:ℝ)) * b) = (l:ℝ) * (a + (l-1:ℝ)*b) := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

lemma even_turns (l : ℕ) (hl : n ∣ l) :
    ∑ m ∈ range (l+1), turned η j (2*m) =
      ((l:ℝ)+1) * spin η j l + angular η j := by
  have h (m : ℕ) : turned η j (2*m) =
      (η j - angular η j + (2*(m:ℝ)) * residual η j) + angular η (j + 2*(m:ZMod n)) := by
    rw [turned_formula, pow_mul]
    push_cast
    norm_num
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_linear, sum_range_succ, turn_sum η l hl]
  obtain ⟨k,rfl⟩ := hl
  simp [spin]

lemma odd_turns (l : ℕ) (hl : n ∣ l) :
    ∑ m ∈ range l, turned η j (2*m+1) = (l:ℝ) * spin η j l := by
  have h (m : ℕ) : turned η j (2*m+1) =
      (η j - angular η j + residual η j + (2*(m:ℝ)) * residual η j) -
        angular η (j+1 + 2*(m:ZMod n)) := by
    rw [turned_formula, pow_succ, pow_mul]
    push_cast
    rw [show j + (2*(m:ZMod n)+1) = j+1 + 2*(m:ZMod n) by ring]
    norm_num
    ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_linear, turn_sum η l hl, spin]
  ring

end Polygon.Mirror.Cylinder

