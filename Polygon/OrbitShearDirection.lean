import Polygon.OrbitShearCopy

/-! Oriented endpoint rays for each reflection and reversal. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark OrbitMark.Closing DihedralGroup

variable {n a b : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module ℝ V]
variable {chord : Bool} {j : Fin n} {W : Word V} {p q : Leg n}

lemma turn_pi (x : Plane) : turn π x = -x := by simp [turn,rot_apply]

lemma side_back (hn : 5 ≤ n) (i : Fin n) :
    turn (wedge n) (side i) = -side (i-1) := by
  have ht := side_next hn (i-1)
  rw [sub_add_cancel] at ht
  rw [ht,turn_comp,show wedge n + 2*Twist.angle n = π by unfold wedge Twist.angle; ring,turn_pi]

lemma reflected_direction (hn : 5 ≤ n) (g : DihedralGroup n) (i : Fin n) (t : ℝ) :
    ortho g (turn t (side i)) =
      turn (if mirrorFlag g then wedge n-t else t) (side (perm g i)) := by
  cases g with
  | r k =>
    simp only [turn,rot_apply,map_add,map_smul,ortho,shift_J,shifted_side,perm,
      Equiv.coe_addLeft,mirrorFlag,Bool.false_eq_true,if_false]
  | sr k =>
    let g := sr k
    have hm : ortho g (side i) = turn (wedge n) (side (perm g i)) := by
      have ht : perm g (i+1) = perm g i - 1 := by simp [g,perm]; abel
      rw [side_back hn,side,side,map_sub,ortho_vertex,ortho_vertex,ht,sub_add_cancel,neg_sub]
    have hh : ortho g (J (side i)) = -J (ortho g (side i)) := by
      simp [g,ortho,shift_J,reflection_J]
    change ortho g (turn t (side i)) = turn (wedge n-t) (side (perm g i))
    rw [sub_eq_neg_add,← turn_comp,← hm,turn,rot_apply,map_add,map_smul,map_smul,hh,
      turn,rot_apply,cos_neg,sin_neg,neg_smul,smul_neg]

lemma flip_turn {x : Plane} (hx : ‖x‖ = 1) (t L : ℝ) :
    (2*inner ℝ x (L • turn t x)) • x - L • turn t x = L • turn (-t) x := by
  have h : inner ℝ x (J x) = 0 := by rw [real_inner_comm,J_inner_self]
  rw [turn,turn,rot_apply,rot_apply,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,h,real_inner_self_eq_norm_sq,hx,cos_neg,sin_neg]
  module

lemma Fits.rays (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) (hw : Wind chord j W)
    (h : Fits chord j W a b p) :
    outgoing p = p.length 0 • turn (departure n chord (shiftAngle n chord a b)) (side p.start) ∧
    incoming p = p.length 0 • turn (arrival n chord (shiftAngle n chord a b)) (side p.finish) := by
  constructor
  · rw [h.out hn hw,h.rotated hn ha hb hw,h.start,axis,turn_comp]
    cases chord with
    | true =>
      simp [fold,departure,initial,Twist.angle,add_comm]
    | false =>
      simp only [fold,Bool.false_eq_true,if_false,initial,add_zero,departure,
        mirror (by omega : 3 ≤ n),point_zero,add_sub_cancel_right]
      rw [← flip_turn (side_unit (by omega) j)]
      abel
  rw [h.back hn hw,h.rotated hn ha hb hw,h.finish,end_side hn,turn_comp,
    show arrival n chord (shiftAngle n chord a b) + (2*Twist.angle n + initial n chord) =
      π + shiftAngle n chord a b by unfold arrival wedge Twist.angle; ring,← turn_comp,
    turn_pi,smul_neg]

lemma turn_angle_eq (hn : 5 ≤ n) (i : Fin n) {t L : ℝ} (ht : t ∈ Set.Ioo 0 (wedge n))
    (hl : 0 < L) :
    InnerProductGeometry.angle (side i) (L • turn t (side i)) = t := by
  have hs := side_unit (by omega : 3 ≤ n) i
  have hm : ‖L • turn t (side i)‖ = L := by
    rw [norm_smul,turn_norm,hs,Real.norm_of_nonneg hl.le,mul_one]
  apply physical_angle hn i _ ht _ (hm.symm ▸ hl)
  rw [hm,real_inner_smul_right]
  congr 1
  nth_rw 1 [← show turn 0 (side i) = side i by simp [turn,rot_apply]]
  rw [turn_dot _ _ hs,zero_sub,cos_neg]

end Polygon.Transfer.Shear
