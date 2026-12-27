import Polygon.TailAffine
import Polygon.OrbitMarkRotation

/-! # Actual affine maps of the triangles -/
noncomputable section
namespace Polygon.Tail.Fan
open OrbitMark Real
variable {n : ℕ} [NeZero n]

lemma radial_formula (i : Fin n) :
    radial i = (radius n)^2 * sin (OrbitMark.angle (1 : Fin n)) := by
  unfold radial
  rw [vertex_coords,vertex_coords]
  simp [(angle_add i 1).1,(angle_add i 1).2, sin_add,cos_add]
  linear_combination ((radius n)^2 * sin (OrbitMark.angle (1 : Fin n))) * sin_sq_add_cos_sq (OrbitMark.angle i)

lemma radial_pos (hn : 3 ≤ n) (i : Fin n) : 0 < radial i := by
  rw [radial_formula]
  apply mul_pos (pow_pos (radius_pos hn) 2)
  have he : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [OrbitMark.angle,he,Nat.cast_one,mul_one]
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ))]
  have h : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n by omega)
  nlinarith [pi_pos]

def forward (p : space n) (i : Fin n) : Plane →ₗ[ℝ] Plane :=
  { toFun := fun x => x + WithLp.toLp 2 (fun r =>
      component i r 0 p * x 0 + component i r 1 p * x 1)
    map_add' := by intro x y; ext r; simp; ring
    map_smul' := by intro a x; ext r; simp; ring }

lemma left_ray (hn : 3 ≤ n) (p : space n) (i : Fin n) :
    forward p i (vertex n i) = vertex n i + read i p := by
  ext r
  simp [forward,component,row]
  have h := (radial_pos hn i).ne'
  field_simp
  unfold radial
  ring

lemma right_ray (hn : 3 ≤ n) (p : space n) (i : Fin n) :
    forward p i (vertex n (i+1)) = vertex n (i+1) + read (i+1) p := by
  ext r
  simp [forward,component,row]
  have h := (radial_pos hn i).ne'
  field_simp
  unfold radial
  ring

end Polygon.Tail.Fan
