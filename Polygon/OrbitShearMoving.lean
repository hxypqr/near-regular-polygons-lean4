import Polygon.OrbitShearCopy

/-! The relabelling law holds on the whole marked chart, including
for reversed words. In particular it acts on the first variation
by composition with the inverse symmetry. -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark

def bounce (v u z : Plane) :=
   v + (2*inner ℝ u (z-v)/‖u‖^2) • u - (z-v)

lemma bounce_other (v u z : Plane) : bounce v u z = bounce (v+u) (-u) z := by
  by_cases hu : u = 0
  · simp [hu]
  have h := norm_ne_zero_iff.mpr hu
  have he : 2*inner ℝ (-u) (z-(v+u))/‖-u‖^2 = 2-2*inner ℝ u (z-v)/‖u‖^2 := by
    rw [norm_neg,inner_neg_left,inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq,
      inner_sub_right]
    field_simp
    ring
  rw [bounce,bounce,he]
  module

lemma bounce_ortho (g : Plane ≃ₗᵢ[ℝ] Plane) (v u z : Plane) :
    g (bounce v u z) = bounce (g v) (g u) (g z) := by
  rw [bounce,bounce,map_sub,map_add,map_smul,map_sub,← map_sub,g.inner_map_map,g.norm_map,map_sub]

lemma bounce_twice (v u z : Plane) : bounce v u (bounce v u z) = z := by
  by_cases hu : u = 0
  · simp [hu,bounce]
  have h := norm_ne_zero_iff.mpr hu
  have he : inner ℝ u (bounce v u z - v) = inner ℝ u (z-v) := by
    rw [bounce,inner_sub_right,inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  rw [bounce,he,bounce]
  module

lemma bounce_dist (v u z w : Plane) : dist (bounce v u z) (bounce v u w) = dist z w := by
  have he : bounce v u z - bounce v u w =
      (2*inner ℝ u (z-w)/‖u‖^2) • u - (z-w) := by
    rw [bounce,bounce,inner_sub_right,inner_sub_right,inner_sub_right]
    module
  rw [dist_eq_norm,dist_eq_norm,he]
  by_cases hu : u = 0
  · simp [hu,norm_sub_rev z w]
  have h := norm_ne_zero_iff.mpr hu
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  ring

variable {n : ℕ} [NeZero n] {p q : Leg n} {g : DihedralGroup n} {rev : Bool}

lemma bounce_reflect (i : Fin n) (x : space n) (z : Plane) :
    reflectSide i x z = bounce (point i x) (point (i+1) x - point i x) z := rfl

lemma moved_equivariant (g : DihedralGroup n) (i : Fin n) (x : space n) (z : Plane) :
    reflectSide (edge g i) (action n g x) (ortho g z) = ortho g (reflectSide i x z) := by
  have hp (j) : ortho g (point j x) = point (perm g j) (action n g x) := symmetry g j x
  rw [bounce_reflect,bounce_reflect,bounce_ortho,map_sub,hp,hp]
  rcases edge_vertices g i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₂,h₁]
  rw [h₂,h₁,bounce_other,add_sub_cancel,neg_sub]

lemma moved_unfold (g : DihedralGroup n) (i : Fin n) (w : List (Fin n)) (x : space n) :
    unfolded (perm g i) (w.map (edge g)) (action n g x) = ortho g (unfolded i w x) := by
  induction w with
  | nil => exact (symmetry g i x).symm
  | cons j w ih => simp only [List.map_cons,unfolded,ih,moved_equivariant]

def move (x : space n) : List (Fin n) → Plane → Plane
  | [] => id
  | i :: w => reflectSide i x ∘ move x w

lemma moved_endpoint (x : space n) (j : Fin n) (w : List (Fin n)) :
    unfolded j w x = move x w (point j x) := by
  induction w <;> simp [move,unfolded, *]

lemma moved_dist (x : space n) (w : List (Fin n)) (p q : Plane) :
    dist (move x w p) q = dist p (move x w.reverse q) := by
  have ht (v : List (Fin n)) (i : Fin n) (z : Plane) :
      move x (v ++ [i]) z = move x v (reflectSide i x z) := by
    induction v <;> simp [move, *]
  induction w generalizing q with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,ht,← ih]
    change dist (reflectSide i x (move x w p)) q = _
    rw [bounce_reflect,bounce_reflect,← bounce_dist (point i x) (point (i+1) x-point i x)
      (move x w p) (bounce _ _ _),bounce_twice]

lemma Copy.move_length (h : Copy p q g rev) (x : space n) :
    q.length (action n g x) = p.length x := by
  rw [Leg.length,h.start,h.finish,h.word,moved_unfold]
  have hp (j) : point (perm g j) (action n g x) = ortho g (point j x) := (symmetry g j x).symm
  rw [hp,← map_sub,LinearIsometryEquiv.norm_map]
  cases rev with
  | false => rfl
  | true =>
    simp only [if_true,Leg.length,moved_endpoint,← dist_eq_norm]
    rw [moved_dist,List.reverse_reverse,dist_comm]

lemma Copy.pull (h : Copy p q g rev) (x : space n) : q.length x = p.length (action n g⁻¹ x) := by
  have he := h.move_length (action n g⁻¹ x)
  change q.length ((action n g * action n g⁻¹) x) = _ at he
  rw [← map_mul,mul_inv_cancel,map_one] at he
  exact he

end Polygon.Transfer.Shear
