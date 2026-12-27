import Polygon.OrbitMark
import Polygon.Inradius

/-! # Rotations, the reference centroid and the rotation coordinate -/

noncomputable section
namespace Polygon
namespace OrbitMark
open Set Real Filter Topology Selection

variable {n : ℕ}

def J : Plane →ₗ[ℝ] Plane where
  toFun := turn
  map_add' x y := by ext i;fin_cases i <;> simp [turn];ring
  map_smul' r x := by ext i;fin_cases i <;> simp [turn]

theorem J_norm (x : Plane) : ‖J x‖ = ‖x‖ := turn_norm x

theorem J_sq (x : Plane) : J (J x) = -x := by
  change turn (turn x) = -x
  ext i
  fin_cases i <;> simp [turn]

theorem J_inner_self (x : Plane) : inner ℝ (J x) x = 0 := by
  rw [show J x = turn x from rfl,inner_turn,wedge]
  ring

theorem J_inner (x y : Plane) : inner ℝ (J x) (J y) = inner ℝ x y := by
  simp only [show J x = turn x from rfl,show J y = turn y from rfl]
  simp [turn,PiLp.inner_apply,Fin.sum_univ_two,add_comm]

def rot (a b : ℝ) : Plane →ₗ[ℝ] Plane :=
  a • LinearMap.id + b • J

theorem rot_apply (a b : ℝ) (x : Plane) : rot a b x = a • x + b • J x := rfl

theorem rot_norm {a b : ℝ} (h : a^2+b^2 = 1) (x : Plane) : ‖rot a b x‖ = ‖x‖ := by
  have he : ‖rot a b x‖^2 = ‖x‖^2 := by
    rw [rot_apply,norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm,J_inner_self,J_norm]
    simp only [Real.norm_eq_abs,mul_pow,sq_abs,mul_zero,add_zero]
    linear_combination ‖x‖^2 * h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def rotation (a b : ℝ) (h : a^2+b^2 = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  let T : Plane →ₗᵢ[ℝ] Plane := ⟨rot a b,rot_norm h⟩
  LinearIsometryEquiv.ofSurjective T
    (LinearMap.surjective_of_injective (f := T.toLinearMap) T.injective)

theorem rotation_apply (a b : ℝ) (h : a^2+b^2 = 1) (x : Plane) :
    rotation a b h x = rot a b x := rfl

def angle (i : Fin n) := 2 * π * (i.val : ℝ) / n

def shift (i : Fin n) : Plane ≃ₗᵢ[ℝ] Plane :=
  rotation (cos (angle i)) (sin (angle i)) (cos_sq_add_sin_sq _)

theorem vertex_coords (i : Fin n) :
    vertex n i = !₂[radius n*cos (angle i), radius n*sin (angle i)] := rfl

theorem angle_add (i j : Fin n) :
    cos (angle (i+j)) = cos (angle i + angle j) ∧
      sin (angle (i+j)) = sin (angle i + angle j) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
  unfold angle
  rw [Fin.val_add_eq_ite]
  split
  next h =>
    rw [Nat.cast_sub h,Nat.cast_add,show 2*π*((i.val:ℝ)+j.val-n)/n =
      2*π*i.val/n+2*π*j.val/n-2*π by field_simp,cos_sub_two_pi,sin_sub_two_pi]
    exact ⟨rfl,rfl⟩
  next =>
    rw [Nat.cast_add,mul_add,add_div]
    exact ⟨rfl,rfl⟩

theorem shift_vertex (i j : Fin n) : shift i (vertex n j) = vertex n (i+j) := by
  rw [shift,rotation_apply,rot_apply,vertex_coords,vertex_coords,
    (angle_add i j).1,(angle_add i j).2,cos_add,sin_add]
  ext k
  fin_cases k <;> simp [J,turn] <;> ring

theorem shift_J (i : Fin n) (x : Plane) : shift i (J x) = J (shift i x) := by
  simp only [shift,rotation_apply,rot_apply,map_add,map_smul]

theorem vertex_sum (hn : 3 ≤ n) : ∑ i : Fin n, vertex n i = 0 := by
  letI : NeZero n := ⟨by omega⟩
  let S := ∑ i : Fin n, vertex n i
  have h : shift (1:Fin n) S = S := by
    unfold S
    rw [map_sum]
    simp only [shift_vertex]
    exact Equiv.sum_comp (Equiv.addLeft (1:Fin n)) (vertex n)
  have hp : 0 < sin (angle (1:Fin n)) := by
    rw [angle,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),Nat.cast_one,mul_one]
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    exact (mul_lt_mul_of_pos_right (by exact_mod_cast (show 2 < n by omega)) pi_pos).trans_eq
      (mul_comm _ _)
  have ht := congrArg (fun x => inner ℝ (J S) x) h
  simp only [shift,rotation_apply,rot_apply,inner_add_right,inner_smul_right,J_inner_self,
    real_inner_self_eq_norm_sq,J_norm,mul_zero,zero_add] at ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hp.ne'))

end OrbitMark
end Polygon
