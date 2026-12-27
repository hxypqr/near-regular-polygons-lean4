import Polygon.OrbitShearCoreLoop

/-! The loop displacement is the sum of the two bounding chords.
Its direction is the bisector of the two crossed edge directions. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

lemma chord_step {θ : ℝ} (hs : sin θ ≠ 0) (m : ℕ) (p : Plane) :
    Unfolding.chord θ (m+1) • turn ((m+1:ℕ)*θ) p =
      Unfolding.chord θ m • turn (m*θ) p + turn ((2*m+1)*θ) p := by
  let φ := m*θ
  have hc : Unfolding.chord θ (m+1)*cos ((m+1:ℕ)*θ) =
      Unfolding.chord θ m*cos (m*θ)+cos ((2*m+1)*θ) := by
    simp only [Unfolding.chord,Nat.cast_succ,add_mul,one_mul,mul_assoc]
    change sin (φ+θ)/sin θ * cos (φ+θ) = sin φ/sin θ * cos φ + cos (2*φ+θ)
    rw [sin_add,cos_add,cos_add,cos_two_mul,sin_two_mul]
    field_simp
    linear_combination -(cos θ * sin θ) * sin_sq_add_cos_sq φ +
      sin φ * cos φ * sin_sq_add_cos_sq θ
  have hd : Unfolding.chord θ (m+1)*sin ((m+1:ℕ)*θ) =
      Unfolding.chord θ m*sin (m*θ)+sin ((2*m+1)*θ) := by
    simp only [Unfolding.chord,Nat.cast_succ,add_mul,one_mul,mul_assoc]
    change sin (φ+θ)/sin θ * sin (φ+θ) = sin φ/sin θ * sin φ + sin (2*φ+θ)
    rw [sin_add,sin_add,sin_two_mul,cos_two_mul]
    field_simp
    linear_combination -sin θ^2 * sin_sq_add_cos_sq φ +
      sin φ^2 * sin_sq_add_cos_sq θ
  simp only [turn,rot_apply,smul_add,smul_smul,hc,hd]
  module

lemma side_n (hn : 5 ≤ n) (i : Fin n) (m : ℕ) :
    side (i+(m:Fin n)) = turn (2*m*Twist.angle n) (side i) := by
  induction m with
  | zero => simp [turn,rot_apply]
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc, side_next hn,ih,turn_comp]
    push_cast
    congr 1
    ring

lemma normal_one (hn : 5 ≤ n) (i : Fin n) :
    normal (i+1)-normal i =
        (2*cos (Twist.angle n)) • turn (Twist.angle n) (side i) := by
  have ht := endpoints hn true i
  change vertex n (i+1+1) - vertex n i = _ at ht
  rw [normal,normal, add_comm (vertex n i),add_sub_add_left_eq_sub]
  exact ht

lemma span (hn : 5 ≤ n) (i : Fin n) (m : ℕ) :
    normal (i+(m:Fin n))-normal i =
      (2*cos (Twist.angle n)*Unfolding.chord (Twist.angle n) m) •
        turn (m*Twist.angle n) (side i) := by
  induction m with
  | zero => simp [Unfolding.chord]
  | succ m ih =>
    rw [show i+((m+1:ℕ):Fin n)=i+(m:Fin n)+1 by rw [Nat.cast_succ,add_assoc],
      ← sub_add_sub_cancel _ (normal (i+(m:Fin n))) (normal i),
      normal_one hn,ih,side_n hn i m,turn_comp,
      mul_smul _ (Unfolding.chord _ m),mul_smul _ (Unfolding.chord _ (m+1)),
      chord_step (Twist.trig_pos hn).1.ne',
      show Twist.angle n+2*m*Twist.angle n=(2*m+1)*Twist.angle n by ring]
    module

end Polygon.Transfer.Shear.Core
