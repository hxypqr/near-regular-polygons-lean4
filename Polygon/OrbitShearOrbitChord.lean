import Polygon.OrbitShearOrbitChain

/-! # Every direct chord gives a seed of the canonical atlas -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open OrbitMark Real
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma chord_rot (t : ℝ) (v : Plane) :
    turn (2*t) v - v = (2*sin t) • turn t (J v) := by
  rw [turn,rot_apply,turn,rot_apply,cos_two_mul',sin_two_mul,J_sq]
  rw [show cos t ^ 2 = 1 - sin t ^ 2 by linarith [sin_sq_add_cos_sq t]]
  module

omit [NeZero n] in
lemma vertex_step (i k : Fin n) :
    vertex n (i+k) - vertex n i =
      (2*sin (k.val*(π/n))) • turn (k.val*(π/n)) (J (vertex n i)) := by
  rw [← chord_rot,add_comm i k,← shift_vertex]
  change turn (angle k) (vertex n i) - _ = _
  rw [show angle k = 2*(k.val*(π/n)) by unfold angle;ring]

theorem direct_vector (hn : 5 ≤ n) (i k : Fin n) :
    vertex n (i+k) - vertex n i =
      Fan.C n k.val • turn (k.val*(π/n)-π/n) (side i) := by
  have hs : side i = (2*sin (π/n)) • turn (π/n) (J (vertex n i)) := by
    simpa only [side,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),Nat.cast_one,one_mul]
      using vertex_step i 1
  rw [vertex_step,hs,map_smul,turn_comp,sub_add_cancel,smul_smul]
  have he : Fan.C n k.val * (2*sin (π/n)) = 2*sin (k.val*(π/n)) := by
    have hp : sin (π/n) ≠ 0 := (Unfolding.sin_pos (by omega)).ne'
    unfold Fan.C Unfolding.chord
    field_simp
  rw [he]

theorem direct_along (hn : 5 ≤ n) (i k : Fin n) (hk : k ≠ 0) :
    (canonical hn).along
      (InnerProductGeometry.angle (side i) (vertex n (i+k) - vertex n i))
      ‖vertex n (i+k) - vertex n i‖ := by
  have hp : 0 < k.val := by
    by_contra! hp
    exact hk (Fin.ext (by rw [Fin.val_zero];omega))
  have hq : 0 < Fan.C n k.val := zero_lt_one.trans_le (Fan.C_ge hn hp k.isLt)
  let t := k.val*(π/n)-π/n
  have h₀ : (canonical hn).along 0 (Fan.C n k.val) := by
    simp only [Atlas.along,dx,dy,sin_zero,cos_zero,mul_zero,mul_one]
    exact canonical_chord hn hp k.isLt
  have h₁ : (canonical hn).along t (Fan.C n k.val) := by
    convert h₀.shift_int (canonical_reflects hn) ((k.val:ℤ)-1) using 1
    unfold t
    push_cast
    ring
  have hu := side_unit (show 3 ≤ n by omega) i
  rw [direct_vector hn,norm_smul,turn_norm,hu,mul_one,Real.norm_eq_abs,abs_of_pos hq]
  apply h₁.of_cos (canonical_reflects hn)
  apply mul_left_cancel₀ hq.ne'
  have he := Atlas.angle_proj hn i (Fan.C n k.val • turn t (side i))
  rw [norm_smul,turn_norm,hu,mul_one,Real.norm_eq_abs,abs_of_pos hq,
    real_inner_smul_right,turn,rot_apply,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hu,real_inner_comm,J_inner_self] at he
  simpa [turn,rot_apply,t] using he

theorem direct_available (hn : 5 ≤ n) {p : Leg n} (h : p.word = []) :
    (canonical hn).available (Piece.single p) := by
  have ne : p.finish-p.start ≠ 0 := by
    intro e
    have he := p.nonzero
    rw [h,unfolded,sub_eq_zero.mp e] at he
    exact he rfl
  rw [Atlas.single,bearing,outgoing,Leg.length,h,unfolded,point_zero,point_zero]
  have he := direct_along hn p.start (p.finish-p.start) ne
  rwa [show p.start+(p.finish-p.start) = p.finish by abel] at he

end Polygon.Transfer.Shear.Axis

