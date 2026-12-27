import Polygon.OrbitCylinderShort
import Polygon.OrbitShearOrbitChord

/-! The initial ray of a billiard leg is strictly between the adjacent
sides. Its unoriented bearing therefore gives its actual velocity. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark Transfer.Ray Axis
variable {n : ℕ} [NeZero n] {K : Body} {L : Leg n}

lemma launch_vector (hn : 5 ≤ n) (hK : Regular n K) (h : Trajectory K L 0) :
    outgoing L = L.length 0 • turn (bearing L) (side L.start) := by
  have hi := inward hn hK h
  have hs : 0 ≤ sin (bearing L) := sin_nonneg_of_nonneg_of_le_pi
    (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
  obtain ⟨t,ht,hx,hy⟩ := Atlas.angle_resolve hn L.start (outgoing L)
  have he : t = bearing L := by
    rcases ht with ht|ht
    · exact ht
    change t = -bearing L at ht
    rw [ht,sin_neg,mul_neg] at hy
    linarith [mul_nonneg (norm_nonneg (outgoing L)) hs]
  have hv := resolve_frame (side L.start) (outgoing L)
  rw [hx,hy,he,side_unit (by omega),one_pow,one_smul] at hv
  rw [turn,rot_apply]
  change outgoing L = ‖outgoing L‖ • _
  rw [smul_add,smul_smul,smul_smul]
  exact hv.symm

lemma inward_prev (hn : 5 ≤ n) (hK : Regular n K) (h : Trajectory K L 0) :
    0 < inner ℝ (J (side (L.start-1))) (outgoing L) := by
  let i := L.start-1
  have H := regular (show 3 ≤ n by omega) hK
  obtain ⟨s,hs,hp⟩ := Trip.enters h
  have hh := (H.strict _).mp hp i
  have he : face 0 i (point L.start 0) = 1 := by simpa [i] using (H.ends i).2
  change face 0 i (line (point L.start 0) (outgoing L) s) < 1 at hh
  rw [line,map_add,map_smul,smul_eq_mul,he] at hh
  have hl : face 0 i (outgoing L) < 0 := by
    by_contra! hh'
    linarith [mul_nonneg hs.le hh']
  have ho : 0 < Polygon.Selection.wedge (point i 0) (point (i+1) 0) :=
    H.oriented.orientation i
  rw [orientation 0 (point i 0),div_lt_iff₀ ho,zero_mul,sub_self] at hl
  change 0 < inner ℝ (Polygon.Selection.turn (side i)) (outgoing L)
  rw [Polygon.Selection.inner_turn,side]
  rw [point_zero,point_zero] at hl
  simp [Polygon.Selection.wedge] at hl ⊢
  linarith

lemma bearing_upper (hn : 5 ≤ n) (hK : Regular n K) (h : Trajectory K L 0) :
    bearing L + 2*(π/n) < π := by
  let i := L.start-1
  have hi : side L.start = turn (2*(π/n)) (side i) := by
    simpa [i,Twist.angle] using side_next hn i
  have hh := inward_prev hn hK h
  rw [launch_vector hn hK h,hi,turn_comp,real_inner_smul_right] at hh
  have hs : 0 < sin (bearing L + 2*(π/n)) := by
    have hm := pos_of_mul_pos_right hh (show 0 ≤ L.length 0 from norm_nonneg _)
    simpa [turn,rot_apply,i,inner_add_right,real_inner_smul_right,J_inner_self,
      real_inner_self_eq_norm_sq,J_norm,side_unit (show 3 ≤ n by omega)] using hm
  have ht : 2*(π/n) ≤ π := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 2 ≤ n)) pi_pos.le
  by_contra! he
  have ha : bearing L ≤ π := InnerProductGeometry.angle_le_pi _ _
  have hz := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr he)
    (show bearing L + 2*(π/n) - π ≤ π by linarith)
  rw [sin_sub_pi] at hz
  linarith

end Polygon.Transfer.Shear.Billiard

