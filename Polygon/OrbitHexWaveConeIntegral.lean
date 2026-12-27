import Polygon.OrbitWordAngle

/-! The cone-front integral after the substitution cosh(s)=1+uv.
The singular weight is integrable at both endpoints. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real MeasureTheory Set

def weight (v : ℝ) := 1 / √(v*(1-v))

lemma density : IntegrableOn weight (Ioc 0 1) ∧ (∫ v in Ioc 0 1, weight v) = π := by
  let f := fun v : ℝ => arcsin (2*v-1)
  have hc : Continuous f := continuous_arcsin.comp (by fun_prop)
  have hd (v) (hv : v ∈ Ioo (0:ℝ) 1) : HasDerivAt f (weight v) v := by
    obtain ⟨h₁,h₂⟩ := hv
    have hu := (hasDerivAt_arcsin (x:=2*v-1) (by linarith) (by linarith)).comp v
      (((hasDerivAt_id' v).const_mul 2).sub_const 1)
    have he : 1 - (2*v-1)^2 = 2^2 * (v*(1-v)) := by ring
    rw [he,sqrt_mul (by norm_num : 0 ≤ (2:ℝ)^2),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at hu
    convert hu using 1 <;> first | rfl | (unfold weight; ring)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc.continuousOn hd
    (by intro v _; unfold weight; positivity)
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi)]
  norm_num [f]

lemma denominator (A B : ℝ) :
    (1 - cos (A+B))*(1 - cos (A-B)) = (cos A - cos B)^2 := by
  rw [cos_add,cos_sub]
  linear_combination -(sin B)^2 * sin_sq_add_cos_sq A -
    (1 - cos A ^ 2) * sin_sq_add_cos_sq B

lemma angular (A B : ℝ) (h : cos A ≠ cos B) :
    sin (A+B)/(1-cos (A+B)) + sin (A-B)/(1-cos (A-B)) =
      -2 * sin A / (cos A - cos B) := by
  have hd := denominator A B
  have hp : (1 - cos (A+B))*(1 - cos (A-B)) ≠ 0 :=
    hd.symm ▸ pow_ne_zero _ (sub_ne_zero.mpr h)
  have he : sin (A+B)*(1-cos (A-B)) + sin (A-B)*(1-cos (A+B)) =
      -2 * sin A * (cos A - cos B) := by
    rw [sin_add,sin_sub,cos_add,cos_sub]
    linear_combination -2 * sin A * cos A * sin_sq_add_cos_sq B
  apply mul_left_cancel₀ hp
  have h₁ := left_ne_zero_of_mul hp
  have h₂ := right_ne_zero_of_mul hp
  calc
    _ = sin (A+B)*(1-cos (A-B)) + sin (A-B)*(1-cos (A+B)) := by field_simp
    _ = _ := by rw [he,hd]; field_simp [sub_ne_zero.mpr h]

end Polygon.Hexagon.Packet.Front
