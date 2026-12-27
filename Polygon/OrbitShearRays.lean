import Polygon.OrbitShearFit
import Polygon.OrbitShearSlope

/-! Angle parameters of the physical rays obtained from a lifted
winding. Only the coordinate rotation in the original tile enters
the comparison of arccos branches. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark OrbitMark.Closing
variable {n a b : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module ℝ V]
variable {chord : Bool} {j : Fin n} {W : Word V} {p : Leg n}

def departure (n : ℕ) (chord : Bool) (t : ℝ) := if chord then π/n+t else -t
def arrival (n : ℕ) (chord : Bool) (t : ℝ) := wedge n - initial n chord + t

omit [NeZero n] in
lemma fit_range (hn : 5 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo (-(π/n)) 0) (chord : Bool) :
    departure n chord t ∈ Set.Ioo 0 (wedge n) ∧ arrival n chord t ∈ Set.Ioo 0 (wedge n) := by
  have hx : (3:ℝ) * (π/n) ≤ π - 2*π/n := by
    have h : (5:ℝ) ≤ n := by exact_mod_cast hn
    field_simp
    linarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  obtain ⟨h₁,h₂⟩ := ht
  cases chord <;> simp [departure,arrival,wedge,initial,Twist.angle,Set.mem_Ioo] <;>
    constructor <;> constructor <;> linarith

lemma physical_angle (hn : 5 ≤ n) (i : Fin n) (v : Plane) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (wedge n)) (h : inner ℝ (side i) v = ‖v‖*cos t) (hv : 0 < ‖v‖) :
    InnerProductGeometry.angle (side i) v = t := by
  have h₀ := InnerProductGeometry.angle_nonneg (side i) v
  have h₁ := InnerProductGeometry.angle_le_pi (side i) v
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm (side i) v
  rw [side_unit (by omega),one_mul,h,mul_comm ‖v‖] at hc
  have hu : t ≤ π := ht.2.le.trans (sub_le_self _ (by positivity))
  exact (arccos_cos h₀ h₁).symm.trans ((congrArg arccos (mul_right_cancel₀ hv.ne' hc)).trans
    (arccos_cos ht.1.le hu))

lemma Fits.rotated (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) (hw : Wind chord j W)
    (h : Fits chord j W a b p) :
    vector chord j a b = p.length 0 • turn (shiftAngle n chord a b) (axis chord j) := by
  have hp : 0 < p.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr p.nonzero)
  obtain ⟨hx,hy⟩ := signed_coords hn ha hb hp (h.square hn hw)
  rw [vector,hx,hy,turn,rot_apply]
  module

theorem Fits.angles (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) (hw : Wind chord j W)
    (h : Fits chord j W a b p) :
    InnerProductGeometry.angle (side p.start) (outgoing p) =
      departure n chord (shiftAngle n chord a b) ∧
    InnerProductGeometry.angle (side p.finish) (incoming p) =
      arrival n chord (shiftAngle n chord a b) := by
  have hp : 0 < p.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr p.nonzero)
  obtain ⟨hd,ht⟩ := fit_range hn (shiftAngle_range hn ha hb chord) chord
  have hs : ‖side j‖ = 1 := side_unit (by omega) _
  have hz : turn 0 (side j) = side j := by simp [turn,rot_apply]
  constructor
  · apply physical_angle hn _ (outgoing p) hd _ hp
    rw [h.dot hn hw,h.rotated hn ha hb hw,axis,turn_comp,real_inner_smul_right]
    change _ = p.length 0 * _
    congr 1
    nth_rw 1 [← hz]
    rw [turn_dot _ _ hs,zero_sub,cos_neg]
    cases chord <;> simp [departure,initial,Twist.angle,add_comm]
  have hm := incoming_norm (by omega : 3 ≤ n) p
  apply physical_angle hn _ (incoming p) ht _ (by rwa [hm])
  rw [hm,h.back hn hw,h.rotated hn ha hb hw,h.finish,end_side hn,inner_neg_right,
    real_inner_smul_right,turn_dot _ _ (axis_unit hn chord j)]
  rw [arrival,wedge,← mul_neg,show π - 2*π/n - initial n chord + shiftAngle n chord a b =
    π - (2*Twist.angle n + initial n chord - shiftAngle n chord a b) by unfold Twist.angle;ring,
    cos_pi_sub]

theorem Fits.interior (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) (hw : Wind chord j W)
    (h : Fits chord j W a b p) : InteriorEnds p := by
  obtain ⟨hd,ht⟩ := h.angles hn ha hb hw
  rw [InteriorEnds,hd,ht]
  exact fit_range hn (shiftAngle_range hn ha hb chord) chord

end Polygon.Transfer.Shear
