import Polygon.OrbitShearOrbitBearing
import Polygon.OrbitShearRayUnique

/-! # Transporting availability from one side frame to another -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Atlas
open OrbitMark Real
variable {n : ℕ} [NeZero n] {D : Atlas n} {t L : ℝ}

lemma angle_proj (hn : 5 ≤ n) (i : Fin n) (v : Plane) :
    inner ℝ (side i) v = ‖v‖ * cos (InnerProductGeometry.angle (side i) v) := by
  rw [mul_comm,← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    side_unit (by omega),one_mul]

lemma angle_resolve (hn : 5 ≤ n) (i : Fin n) (v : Plane) :
    ∃ t, (t = InnerProductGeometry.angle (side i) v ∨ t = -InnerProductGeometry.angle (side i) v) ∧
      inner ℝ (side i) v = ‖v‖*cos t ∧ inner ℝ (J (side i)) v = ‖v‖*sin t := by
  let t := InnerProductGeometry.angle (side i) v
  have h := Billiard.split_norm (side i) v (side_unit (by omega) i)
  have hx := angle_proj hn i v
  have hy : (inner ℝ (J (side i)) v)^2 = (‖v‖*sin t)^2 := by
    rw [hx] at h
    change (‖v‖*cos t)^2 + _ = _ at h
    linear_combination h - ‖v‖^2 * sin_sq_add_cos_sq t
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hy|hy
  · exact ⟨t,.inl rfl,hx,hy⟩
  · exact ⟨-t,.inr rfl,by rw [cos_neg];exact hx,by rw [sin_neg,mul_neg,hy]⟩

lemma along.frame (hn : 5 ≤ n) (hr : D.Reflects) {i : Fin n} (j : Fin n)
    {v : Plane} (hv : v ≠ 0) (h : D.along (InnerProductGeometry.angle (side i) v) L) :
    D.along (InnerProductGeometry.angle (side j) v) L := by
  obtain ⟨t,ht,hx,hy⟩ := angle_resolve hn i v
  have he : D.along t L := by
    rcases ht with rfl|rfl
    · exact h
    · exact h.neg hr
  let k := j-i
  have hm : D.along (t - angle k) L := by
    convert he.shift_int hr (-(2*(k.val:ℤ))) using 1
    simp only [angle,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    ring
  apply hm.of_cos hr
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hv)
  rw [← angle_proj hn]
  have e : side j = cos (angle k) • side i + sin (angle k) • J (side i) := by
    change side j = OrbitMark.shift k (side i)
    rw [shifted_side,sub_add_cancel]
  rw [e,inner_add_left,real_inner_smul_left,real_inner_smul_left,hx,hy,cos_sub]
  ring

lemma along.reverse (hn : 5 ≤ n) (hr : D.Reflects) {i : Fin n} {v : Plane}
    (hv : v ≠ 0) (h : D.along (InnerProductGeometry.angle (side i) v) L) :
    D.along (InnerProductGeometry.angle (side i) (-v)) L := by
  have he := (h.neg hr).shift_nat n
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at he
  apply he.of_cos hr
  rw [cos_add_pi,cos_neg]
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hv)
  rw [mul_neg,← angle_proj hn,← norm_neg v,← angle_proj hn,inner_neg_right]

lemma along.mirror (hn : 5 ≤ n) {i : Fin n} {x y : Plane}
    (h : D.along (InnerProductGeometry.angle (side i) (x-y)) L) :
    D.along (InnerProductGeometry.angle (side i) (reflectSide i 0 x-reflectSide i 0 y)) L := by
  have hm : 3 ≤ n := by omega
  have he : inner ℝ (side i) (reflectSide i 0 x-reflectSide i 0 y) = inner ℝ (side i) (x-y) := by
    rw [Shear.mirror hm,Shear.mirror hm]
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      side_unit hm]
    ring
  rwa [InnerProductGeometry.angle,he,← dist_eq_norm_sub,mirror_dist hm,dist_eq_norm,
    ← InnerProductGeometry.angle]

end Polygon.Transfer.Shear.Axis.Atlas

