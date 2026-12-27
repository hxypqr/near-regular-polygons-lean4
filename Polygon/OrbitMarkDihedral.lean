import Polygon.OrbitMarkRotation

/-! # The dihedral action on the reference vertices -/

noncomputable section
namespace Polygon
namespace OrbitMark
open Real DihedralGroup

variable {n : ℕ} [NeZero n]

def reflectMap : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[x 0,-x 1]
  map_add' x y := by ext i;fin_cases i <;> simp;ring
  map_smul' r x := by ext i;fin_cases i <;> simp

def reflection : Plane ≃ₗᵢ[ℝ] Plane :=
  let T : Plane →ₗᵢ[ℝ] Plane := ⟨reflectMap,fun x => by
    have h : ‖reflectMap x‖^2 = ‖x‖^2 := by
      simp [EuclideanSpace.norm_sq_eq,reflectMap,Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
  LinearIsometryEquiv.ofSurjective T
    (LinearMap.surjective_of_injective (f := T.toLinearMap) T.injective)

theorem reflection_apply (x : Plane) : reflection x = !₂[x 0,-x 1] := rfl

theorem reflection_J (x : Plane) : reflection (J x) = - J (reflection x) := by
  rw [reflection_apply,reflection_apply]
  ext i
  fin_cases i <;> simp [J,Selection.turn]

theorem reflection_twice (x : Plane) : reflection (reflection x) = x := by
  rw [reflection_apply,reflection_apply]
  ext i
  fin_cases i <;> simp

theorem angle_neg (i : Fin n) :
    cos (angle (-i)) = cos (angle i) ∧ sin (angle (-i)) = -sin (angle i) := by
  by_cases hi : i = 0
  · simp [hi,angle]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have he : angle (-i) = 2*π - angle i := by
    rw [angle,angle,Fin.val_neg,if_neg hi,Nat.cast_sub i.isLt.le]
    field_simp
  rw [he,cos_two_pi_sub,sin_two_pi_sub]
  exact ⟨rfl,rfl⟩

theorem reflected_vertex (i : Fin n) : reflection (vertex n i) = vertex n (-i) := by
  rw [reflection_apply,vertex_coords,vertex_coords,(angle_neg i).1,(angle_neg i).2]
  ext j
  fin_cases j <;> simp

theorem reflected_shift (i : Fin n) (x : Plane) :
    shift i (reflection x) = reflection (shift (-i) x) := by
  simp only [shift,rotation_apply,rot_apply,map_add,map_smul,map_neg,reflection_J,
    (angle_neg i).1,(angle_neg i).2,neg_smul,smul_neg,neg_neg]

omit [NeZero n] in
theorem shift_add (i j : Fin n) (x : Plane) :
    shift i (shift j x) = shift (i+j) x := by
  simp only [shift,rotation_apply,rot_apply,map_add,map_smul,J_sq,
    (angle_add i j).1,(angle_add i j).2,sin_add,cos_add]
  module

def posIdx (i : ZMod n) := (ZMod.finEquiv n).symm i

def perm : DihedralGroup n → Equiv.Perm (Fin n)
  | r i => Equiv.addLeft (posIdx i)
  | sr i => (Equiv.addLeft (posIdx i)).trans (Equiv.neg _)

def ortho : DihedralGroup n → Plane ≃ₗᵢ[ℝ] Plane
  | r i => shift (posIdx i)
  | sr i => (shift (posIdx i)).trans reflection

theorem perm_one (i : Fin n) : perm 1 i = i := by
  rw [one_def]
  change posIdx 0 + i = _
  simp [posIdx]

theorem perm_mul (g h : DihedralGroup n) (i : Fin n) :
    perm (g*h) i = perm g (perm h i) := by
  cases g <;> cases h <;> simp [perm,posIdx] <;> abel

theorem ortho_one (x : Plane) : ortho (1 : DihedralGroup n) x = x := by
  change shift (posIdx (0 : ZMod n)) x = _
  simp [posIdx,shift,rotation_apply,rot_apply,angle]

theorem ortho_mul (g h : DihedralGroup n) (x : Plane) :
    ortho (g*h) x = ortho g (ortho h x) := by
  cases g <;> cases h <;>
    simp [ortho,posIdx,reflected_shift,reflection_twice,shift_add,sub_eq_neg_add]

theorem ortho_vertex (g : DihedralGroup n) (i : Fin n) :
    ortho g (vertex n i) = vertex n (perm g i) := by
  cases g <;> simp [ortho,perm,shift_vertex,reflected_vertex]

theorem ortho_J (g : DihedralGroup n) :
    (∀ x : Plane, ortho g (J x) = J (ortho g x)) ∨
      (∀ x : Plane, ortho g (J x) = -J (ortho g x)) := by
  cases g with
  | r i => exact Or.inl (shift_J _)
  | sr i =>
    right
    intro x
    simp only [ortho,LinearIsometryEquiv.trans_apply,shift_J,reflection_J]

end OrbitMark
end Polygon
