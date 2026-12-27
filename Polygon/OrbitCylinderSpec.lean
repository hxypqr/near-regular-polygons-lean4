import Polygon.OrbitCylinderProjection
import Polygon.OrbitInnerSpecial

/-! # Specialization of the projected strip at a prescribed angle -/
noncomputable section
namespace Polygon.Mirror.Cylinder
open Real Module

variable {θ t l : ℝ}
theorem spec_coordinates (hc : cos θ ≠ 0) (hr : sin (θ+t) ≠ 0)
    (hl : l = -sin t / (2*cos θ*sin (θ+t))) :
    1 + l*(1+cos (2*θ)) = radius θ t * cos t ∧
    -l*sin (2*θ) = radius θ t * sin t ∧
    l*(1-cos (2*θ)) = -radius θ t * sin t * tan θ := by
  rw [hl, radius, cos_two_mul', sin_two_mul, tan_eq_sin_div_cos]
  refine ⟨?_,?_,?_⟩
  · field_simp
    rw [sin_add]
    linear_combination sin t * (sin_sq_add_cos_sq θ)
  · field_simp
  · field_simp
    linear_combination sin t * (sin_sq_add_cos_sq θ)

lemma scale_coefficient {R : ℝ} (hx : 1+l*(1+cos (2*θ)) = R * cos t)
    (hy : -l*sin (2*θ) = R * sin t) :
    l*(1+cos (2*θ))*(1+2*l) = R^2-R*cos t := by
  have hu : (1+l*(1+cos (2*θ)))^2 + (-l*sin (2*θ))^2 = R^2 := by
    rw [hx, hy, mul_pow, mul_pow, ← mul_add, add_comm (cos t ^ 2), sin_sq_add_cos_sq,
        mul_one]
  linear_combination hu - hx - l^2 * (sin_sq_add_cos_sq (2*θ))

theorem quadratic_side {n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Edges n E) (x : E) (j : ZMod n)
    (hc : cos (π/n) ≠ 0) (hr : sin (π/n+t) ≠ 0)
    (hl : l = -sin t / (2*cos (π/n)*sin (π/n+t))) :
    quadratic D x j (π/n) l = radius (π/n) t *
      side (π/n) (D.mean x) (fun i => D.centered i x) (fun i => D.adjusted i x) j t := by
  obtain ⟨hx,hy,ha⟩ := spec_coordinates hc hr hl
  have hs := scale_coefficient hx hy
  rw [quadratic, hs, hx, ha, sub_eq_add_neg, ← neg_mul, ← neg_mul, hy]
  simp only [side, Edges.centered, Edges.adjusted, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

end Polygon.Mirror.Cylinder

