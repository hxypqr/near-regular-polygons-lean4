import Polygon.OrbitInnerTwist
import Polygon.OrbitBandFinalAvoid

/-! # The side specialization with zero outer exponent -/
noncomputable section
namespace Polygon.Transfer.Shear.Label
open Real OrbitMark OrbitMark.Closing Order
variable {n : ℕ} [NeZero n] {u t : ℝ}

omit [NeZero n] in
lemma special_eq (n : ℕ) (ht : sin t ≠ 0) :
    special n t = -4*n*cos (π/n)*sin (π/n+t) / sin t := by
  simp only [special,sx,sy,turns,Nat.cast_one,mul_one,Twist.angle,
    sin_two_mul,cos_two_mul,sin_add,cot_eq_cos_div_sin]
  field_simp
  ring

omit [NeZero n] in
theorem specialization (hn : 5 ≤ n) (ht : sin t ≠ 0) (hs : sin (π/n+t) ≠ 0) :
    special n t ≠ 0 ∧
    2*n*(special n t)⁻¹ = -sin t / (2*cos (π/n)*sin (π/n+t)) := by
  have hc := (cos_half_pos (show 3 ≤ n by omega)).ne'
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [special_eq n ht]
  constructor
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn') hc) hs) ht
  · field_simp
    ring

theorem special_ne (hn : 5 ≤ n) (hu : Mirror.Generic u) (j : ℕ)
    (h : Lift n (units n t) (u+j)) : special n t ≠ 0 := by
  have hs := lift_regular h hu (j := 8*(j:ℤ)) (by push_cast;ring)
  apply (specialization hn hs _).1
  have he : units n (π/n+t) = units n t + 1/2 := by
    unfold units
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have ht : Lift n (units n (π/n+t)) (u+j+1/2) := by rw [he]; exact h.add _
  exact lift_regular ht hu (j := 8*(j:ℤ)+4) (by push_cast;ring)

end Polygon.Transfer.Shear.Label
