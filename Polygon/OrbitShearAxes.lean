import Polygon.OrbitShearWinding

/-! The actual side and span-two chord frames. The vertical coordinate
is along the chord and the horizontal coordinate is along −Je. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark OrbitMark.Closing
variable {n : ℕ}

def initial (n : ℕ) (chord : Bool) := if chord then Twist.angle n else 0
def tilt (n : ℕ) (chord : Bool) := if chord then 2*Twist.angle n else -Twist.angle n
def q (n : ℕ) (chord : Bool) := if chord then 2*cos (Twist.angle n) else 1
def turn (t : ℝ) := rot (cos t) (sin t)

lemma turn_norm (t : ℝ) (v : Plane) : ‖turn t v‖ = ‖v‖ :=
  rot_norm (cos_sq_add_sin_sq _) _

lemma turn_comp (t s : ℝ) (v : Plane) : turn t (turn s v) = turn (t+s) v := by
  simp only [turn,rot_apply,map_add,map_smul,J_sq,cos_add,sin_add]
  module

lemma turn_dot (s t : ℝ) {v : Plane} (hv : ‖v‖ = 1) :
    inner ℝ (turn s v) (turn t v) = cos (s-t) := by
  have h : inner ℝ v (J v) = 0 := by rw [real_inner_comm,J_inner_self]
  simp only [turn,rot_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,h,J_norm,hv,J_inner_self,cos_sub]
  ring

lemma turn_transverse (t : ℝ) {v : Plane} (hv : ‖v‖ = 1) :
    transverse v (turn t v) = -sin t ∧ transverse (turn t v) v = sin t := by
  simp [transverse,turn,rot_apply,map_add,map_smul,J_sq,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,J_inner_self,J_norm,hv]

lemma shear_xy (hn : 5 ≤ n) (chord : Bool) (b : ℕ) :
    X n chord b = q n chord * (Closing.scale n*b*sin (tilt n chord)^2) ∧
    Y n chord b = q n chord * (1-Closing.scale n*b*sin (tilt n chord)*cos (tilt n chord)) := by
  cases chord with
  | true => exact ⟨rfl,rfl⟩
  | false =>
    have hs : 0 < sin (π/n) := (Twist.trig_pos hn).1
    simp only [X,Y,sx,sy,turns,tilt,q,Closing.scale,Twist.angle,sin_neg,cos_neg,
      cot_eq_cos_div_sin,sin_two_mul,cos_two_mul,Bool.false_eq_true,if_false]
    constructor <;> field_simp
    ring

variable [NeZero n]

def stop (chord : Bool) (j : Fin n) := if chord then j+1+1 else j+1
def axis (chord : Bool) (j : Fin n) := turn (initial n chord) (side j)
def innerAxis (chord : Bool) (j : Fin n) := turn (tilt n chord) (axis chord j)

lemma axis_unit (hn : 5 ≤ n) (chord : Bool) (j : Fin n) :
    ‖axis chord j‖ = 1 := by
  rw [axis,turn_norm,side_unit (by omega)]

lemma side_next (hn : 5 ≤ n) (j : Fin n) :
    side (j+1) = turn (2*Twist.angle n) (side j) := by
  rw [add_comm,← shifted_side,shift,OrbitMark.rotation_apply,turn_angle (by omega)]
  rfl

lemma endpoints (hn : 5 ≤ n) (chord : Bool) (j : Fin n) :
    vertex n (stop chord j) - vertex n j = q n chord • axis chord j := by
  cases chord with
  | false => simp [stop,q,axis,initial,turn,rot_apply,side]
  | true =>
    have hh : vertex n (j+1+1) - vertex n j = side j + side (j+1) := by
      unfold side
      abel
    simp only [stop,if_true,hh,side_next hn j,q,axis,initial,turn,rot_apply,
      cos_two_mul,sin_two_mul]
    module

lemma end_side (hn : 5 ≤ n) (chord : Bool) (j : Fin n) :
    side (stop chord j) = turn (2*Twist.angle n + initial n chord) (axis chord j) := by
  rw [axis,turn_comp]
  cases chord with
  | false => simp [stop,initial,side_next hn j]
  | true =>
    simp only [stop,if_true,initial,side_next hn (j+1),side_next hn j,turn_comp]
    rw [show 2*Twist.angle n + Twist.angle n + Twist.angle n =
      2*Twist.angle n + 2*Twist.angle n by ring]

end Polygon.Transfer.Shear
