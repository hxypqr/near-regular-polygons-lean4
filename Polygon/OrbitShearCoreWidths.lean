import Polygon.OrbitShearTransport

/-! Width balances for the nested crossings. A span-two chord meets
the first and third strips. The wider inner core, in turn, has
multiplicities one, two and one in the outer strips. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark
variable {n : ℕ}

lemma width_zero (n : ℕ) : width n 0 = sin (Twist.angle n) := by
  simp [width,Twist.angle]

lemma width_one (n : ℕ) : width n 1 = sin (2*Twist.angle n) := by
  norm_num [width,Twist.angle]

lemma circ_zero (hn : 5 ≤ n) : circumference n 0 = 2*cos (Twist.angle n) := by
  have hp : sin (Twist.angle n) ≠ 0 := (Twist.trig_pos hn).1.ne'
  rw [cylinder,width_zero,Twist.c,cot_eq_cos_div_sin]
  field_simp

lemma chord_strips (n : ℕ) :
    2*cos (Twist.angle n)*sin (2*Twist.angle n) = width n 0 + width n 2 := by
  have h : width n 2 = sin (2*Twist.angle n+Twist.angle n) := by
    simp [width,Twist.angle,add_mul]
  rw [width_zero,h,sin_add,cos_two_mul,sin_two_mul]
  ring

lemma circ_two (hn : 5 ≤ n) :
    circumference n 2 * sin (2*Twist.angle n) =
      width n 0 + width n 2 + width n 2 + width n 4 := by
  have hp : sin (Twist.angle n) ≠ 0 := (Twist.trig_pos hn).1.ne'
  have h : circumference n 2 * sin (2*Twist.angle n) =
      4*cos (Twist.angle n)^2 * width n 2 := by
    rw [cylinder,Twist.c,cot_eq_cos_div_sin,sin_two_mul]
    field_simp
    ring
  let u := (↑(2:ℕ)+1)*(π/n)
  have h₁ : width n 0 = sin (u-2*Twist.angle n) := by
    rw [width_zero];congr 1; unfold u Twist.angle;push_cast;ring
  have h₂ : width n 4 = sin (u+2*Twist.angle n) := by
    rw [width];congr 1;unfold u Twist.angle;push_cast;ring
  rw [h,h₁,h₂,sin_sub,sin_add,cos_two_mul]
  change 4*cos (Twist.angle n)^2 * sin u = _
  unfold u width
  ring

lemma last_degenerate (h : n = 5) : width n 4 = 0 := by
  have he : ((↑(4:ℕ):ℝ)+1)*(π/n) = π := by rw [h];push_cast;ring
  rw [width,he,sin_pi]

lemma transverse_core [NeZero n] (hn : 5 ≤ n) (chord : Bool) (i : Fin n) (k : ℕ) :
    transverse (axis chord i) ((n * circumference n k) • innerAxis chord i) =
      n * (-(circumference n k * sin (tilt n chord))) := by
  have he := (turn_transverse (tilt n chord) (axis_unit hn chord i)).1
  unfold transverse at he ⊢
  rw [real_inner_smul_right,innerAxis,he]
  ring

end Polygon.Transfer.Shear.Core
