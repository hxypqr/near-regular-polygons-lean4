import Polygon.OrbitCylinderChords
import Polygon.OrbitCylinderAdmissible

/-! # The two launch bearings of a short chord, including the side limit -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark Axis DihedralGroup
variable {n : ℕ} [NeZero n]

lemma backward_vector (hn : 5 ≤ n) (i : Fin n) (c : Bool) :
    vertex n (i+i-stop c i) - vertex n i =
      q n c • turn (wedge n - initial n c) (side i) := by
  let g := sr (ZMod.finEquiv n (-(i+i)))
  have hg (j : Fin n) : perm g j = i+i-j := by
    simp only [g,perm,Equiv.trans_apply,Equiv.coe_addLeft,Equiv.neg_apply,posIdx,
      RingEquiv.symm_apply_apply]
    abel
  have hi : perm g i = i := by rw [hg];abel
  have hh := congrArg (ortho g) (endpoints hn c i)
  rw [map_sub,ortho_vertex,ortho_vertex,map_smul,axis,reflected_direction hn,hi,
    hg (stop c i),if_pos (show mirrorFlag g = true by rfl)] at hh
  exact hh

lemma launch_value (hn : 5 ≤ n) (i : Fin n) {t r : ℝ} (hr : 0 < r)
    (ht : t ∈ Set.Icc (0:ℝ) π) :
    InnerProductGeometry.angle (side i) (r • turn t (side i)) = t := by
  have hu := side_unit (show 3 ≤ n by omega) i
  have hz : inner ℝ (side i) (J (side i)) = 0 := by rw [real_inner_comm,J_inner_self]
  have he := InnerProductGeometry.cos_angle_mul_norm_mul_norm (side i) (r • turn t (side i))
  rw [hu,norm_smul,turn_norm,hu,one_mul,mul_one,Real.norm_eq_abs,abs_of_pos hr,
    real_inner_smul_right] at he
  have hm : inner ℝ (side i) (turn t (side i)) = cos t := by
    simp [turn,rot_apply,inner_add_right,real_inner_smul_right,hz,hu]
  rw [hm,mul_comm r] at he
  exact (arccos_cos (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _)).symm.trans
    ((congrArg arccos (mul_right_cancel₀ hr.ne' he)).trans (arccos_cos ht.1 ht.2))

theorem short_bearing (hn : 5 ≤ n) {K : Body} (hK : Regular n K) {L : Leg n}
    (ht : Trajectory K L 0) (c : Bool) (hl : L.length 0 = q n c) :
    bearing L = initial n c ∨ bearing L = wedge n - initial n c := by
  obtain ⟨hw,hs⟩ := short_step hn hK ht c hl
  have hm : (π/n) * 5 ≤ π := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<n)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) pi_pos.le
  have hp : 0 < π/n := by positivity
  have hr := (Axis.short hn c).1
  simp only [bearing,outgoing,hw,unfolded,point,map_zero,add_zero]
  rcases hs with h|h
  · left
    rw [h,endpoints hn,axis]
    apply launch_value hn _ hr
    cases c <;> simp only [initial,Twist.angle,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith
  · right
    rw [h,backward_vector hn]
    apply launch_value hn _ hr
    cases c <;> simp only [initial,Twist.angle,wedge,mul_div_assoc,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith

end Polygon.Transfer.Shear.Billiard

