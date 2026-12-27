import Polygon.OrbitHexWaveSommerfeldDiffraction
import Polygon.OrbitHexWaveConeFront

/-! Change from hyperbolic distance to the physical diffraction
parameter. The square root in the cone-front density is exactly the
Jacobian of this change of coordinates. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory Hexagon.Packet.Front

def height (y : ℝ) := cosh y - 1

lemma height_image : height '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
  ext q
  constructor
  · rintro ⟨y,(hy : 0 < y),rfl⟩
    exact sub_pos.mpr (one_lt_cosh.mpr hy.ne')
  intro hq
  have h : 1 < 1 + q := lt_add_of_pos_right _ hq
  exact ⟨arcosh (1+q),arcosh_pos h,by rw [height,cosh_arcosh h.le,add_sub_cancel_left]⟩

lemma height_inj : InjOn height (Ioi (0:ℝ)) := by
  intro x hx y hy h
  unfold height at h
  exact cosh_strictMonoOn.injOn (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) (sub_left_injective h)

lemma height_deriv (y : ℝ) (_hy : y ∈ Ioi (0:ℝ)) :
    HasDerivWithinAt height (sinh y) (Ioi (0:ℝ)) y :=
  ((hasDerivAt_cosh y).sub_const 1).hasDerivWithinAt

lemma height_root {y : ℝ} (hy : 0 < y) :
    √(height y) * √(2+height y) = sinh y := by
  have h : 0 < height y := sub_pos.mpr (one_lt_cosh.mpr hy.ne')
  rw [← sqrt_mul h.le,show height y * (2+height y) = sinh y ^ 2 by
    unfold height;linarith [cosh_sq_sub_sinh_sq y],sqrt_sq (sinh_pos_iff.mpr hy).le]

lemma front_value (k A B : ℝ) {y : ℝ} (hy : 0 < y) :
    angularFactor A B k⁻¹ (height y) = 4 * angular (k*y) A B / √(2+height y) := by
  have h : 1 + height y = cosh y := by unfold height;ring
  rw [angularFactor,h,arcosh_cosh hy.le,div_inv_eq_mul,mul_comm y k]
  unfold angular sine
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def frontDensity (k u A B q : ℝ) :=
  exp (-(u*q)) * angularFactor A B k⁻¹ q / √q

lemma transport (k u A B : ℝ) {y : ℝ} (hy : 0 < y) :
    |sinh y| • frontDensity k u A B (height y) =
      4 * exp u * (exp (u*(-cosh y)) * angular (0+k*y) A B) := by
  have h : 0 < height y := sub_pos.mpr (one_lt_cosh.mpr hy.ne')
  have h₁ := (sqrt_pos_of_pos h).ne'
  have h₂ := (sqrt_pos_of_pos (show 0 < 2+height y by positivity)).ne'
  rw [smul_eq_mul,abs_of_pos (sinh_pos_iff.mpr hy),← height_root hy,frontDensity,
    front_value _ _ _ hy,zero_add,show -(u*height y) = u + u*(-cosh y) by unfold height;ring,
    exp_add]
  field_simp

lemma diffraction_front (k u A B : ℝ) :
    (∫ q in Ioi (0:ℝ), frontDensity k u A B q) =
      4 * exp u * diffraction k u A B 0 := by
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    height_deriv height_inj (frontDensity k u A B)
  rw [height_image] at he
  rw [he,diffraction,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => transport k u A B hy)

end Polygon.CornerRate.Angle.Sommerfeld
