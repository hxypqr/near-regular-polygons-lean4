import Polygon.OrbitShearSectorWall

/-! # Reflection in an incident edge acts on the physical angle -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real OrbitMark Billiard RegularTiles
variable {n j : ℕ} [NeZero n] {i k : Fin n} {a : Bool} {F G : Room} {t u : ℝ}

lemma incident.reflect_formula (hn : 5 ≤ n) (h : incident i k t) (v : Plane) :
    reflect 0 k v = (2*inner ℝ (turn t (side i)) v) • turn t (side i) - v := by
  have he : movedSide k 0 = side k := by simp [movedSide_eq]
  rw [reflect,he,side_unit (by omega),one_pow,div_one]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [turn,rot_apply]
  rw [upper_side hn]
  simp

lemma incident.reflect_turn (hn : 5 ≤ n) (h : incident i k t) (u l : ℝ) :
    reflect 0 k (l • turn u (side i)) = l • turn (2*t-u) (side i) := by
  rw [h.reflect_formula hn,real_inner_smul_right,turn_dot _ _ (side_unit (by omega) _)]
  have h₁ : 2*cos (t-u)*cos t - cos u = cos (2*t-u) := by
    rw [cos_sub,cos_sub,cos_two_mul,sin_two_mul]
    ring
  have h₂ : 2*cos (t-u)*sin t - sin u = sin (2*t-u) := by
    rw [cos_sub,sin_sub,cos_two_mul',sin_two_mul]
    linear_combination sin u * sin_sq_add_cos_sq t
  rw [turn,turn,turn,rot_apply,rot_apply,rot_apply,← h₁,← h₂]
  module

lemma incident.forward (hn : 5 ≤ n) (h : incident i k t) (hf : Forward i F.X t)
    (he : ∀ p q, reflect 0 k (F.speed p q) = G.speed p q) :
    Forward i G.X t := by
  have he' := he 1 0
  simp only [Room.speed,one_smul,zero_smul,add_zero] at he'
  rw [Forward,← he',h.reflect_formula hn,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,turn_norm,side_unit (by omega),one_pow,real_inner_comm (turn _ _)]
  unfold Forward at hf
  rw [real_inner_comm] at hf
  linarith

end Polygon.Transfer.Shear.Axis.Strips.Sector

