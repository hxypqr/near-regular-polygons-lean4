import Polygon.OrbitShearMoving

/-! A pair of consecutive flights, first through a positive tile
and then a negative tile, changes the edge offset by twice the
difference of the two crossed edge labels. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark
variable {n : ℕ} [NeZero n]

def normal (i : Fin n) := vertex n i + vertex n (i+1)
def flip (i : Fin n) : Plane ≃ₗᵢ[ℝ] Plane := reflection.trans (shift (i+i+1))

lemma flip_vertex (i j : Fin n) :
    flip i (vertex n j) = vertex n (i+i+1-j) := by
  rw [flip,LinearIsometryEquiv.trans_apply,reflected_vertex,shift_vertex,sub_eq_add_neg]

lemma flip_side (i : Fin n) : flip i (side i) = -side i := by
  rw [side,map_sub,flip_vertex,flip_vertex,show i+i+1-(i+1)=i by abel,
    show i+i+1-i=i+1 by abel,neg_sub]

lemma flip_J (i : Fin n) (p : Plane) : flip i (J p) = - J (flip i p) := by
  simp only [flip,LinearIsometryEquiv.trans_apply,reflection_J,map_neg,shift_J]

lemma axis_reflection (hn : 5 ≤ n) (i : Fin n) (p : Plane) :
    flip i p = p - (2*inner ℝ (side i) p) • side i := by
  have he := resolve_frame (side i) p
  rw [side_unit (by omega),one_pow,one_smul] at he
  have ha := congrArg (flip i) he
  rw [map_add,map_smul,map_smul,flip_side,flip_J,flip_side,map_neg,neg_neg] at ha
  rw [← ha]
  linear_combination (norm := module) he

lemma mirror_eq (hn : 5 ≤ n) (i : Fin n) (p : Plane) :
    reflectSide i 0 p = normal i - flip i p := by
  rw [mirror (by omega),point_zero]
  have h := axis_reflection hn i (p - vertex n i)
  rw [map_sub,flip_vertex,show i+i+1-i=i+1 by abel] at h
  unfold normal
  rw [show flip i p = _ from sub_eq_iff_eq_add.mp h]
  abel

lemma flip_normal (i j : Fin n) : flip i (normal j) = normal (i+i-j) := by
  rw [normal,map_add,flip_vertex,flip_vertex,show i+i+1-(j+1)=i+i-j by abel,
    show i+i+1-j=i+i-j+1 by abel,normal,add_comm]

lemma flip_flip (i j : Fin n) (z : Plane) :
    flip i (flip j z) = shift (i+i-j-j) z := by
  change shift (i+i+1) (reflection (shift (j+j+1) (reflection z))) = _
  rw [reflected_shift (j+j+1),reflection_twice,shift_add,
    show i+i+1 + -(j+j+1) = i+i-j-j by abel]

lemma shift_normal (a i : Fin n) : shift a (normal i) = normal (a+i) := by
  rw [normal,map_add,shift_vertex,shift_vertex,← add_assoc,normal]

def step (i j : Fin n) := i+i-j-j

lemma pair (hn : 5 ≤ n) (i j a : Fin n) (p : Plane) :
    reflectSide (a+i) 0 (reflectSide (a+i+i-j) 0 p) =
      shift a (normal i - normal j) + shift (-step i j) p := by
  rw [mirror_eq hn,mirror_eq hn,map_sub,flip_normal,flip_flip,
    show a+i+(a+i)-(a+i+i-j)=a+j by abel,
    show a+j-(a+i+i-j) = -step i j by unfold step;abel,
    map_sub,shift_normal,shift_normal]
  abel

end Polygon.Transfer.Shear.Core
