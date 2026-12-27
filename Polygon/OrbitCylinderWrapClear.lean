import Polygon.OrbitShearRecutTiling

/-! # Strict clearance on every flight between opposite sloping walls -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real OrbitMark Billiard RegularTiles
variable {n j : ℕ} {s r t : ℝ} {a : Bool}

lemma switch.opposite (h : switch s) : switch (-s) := by
  rcases h with rfl|rfl <;> simp [switch]

lemma switch.minus (h : switch s) (v : ℝ) : s * (-s * v) = -v := by
  rcases h with rfl|rfl <;> ring

lemma switch.bound (h : switch s) {x : ℝ} (hx : 0 ≤ x) : |-s*x| ≤ x := by
  rw [abs_mul,abs_neg,h.abs,one_mul,abs_of_nonneg hx]

variable [NeZero n] {K : Body} {F : Room}

theorem opposite_clear (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (h : Has n j a F) (hs : switch s) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    clear (0 : space n) (F.wall n j a (-s) r) (F.wall n j a s t) := by
  intro i
  by_cases hc : face 0 i (F.wall n j a s t) < 1
  · exact Or.inr hc
  left
  have h₁ := half_ge_zero hn h.1 a
  have h₂ := half_ge_zero hn h.1 (!a)
  have h₃ : 0 < half n j a + half n j (!a) := by
    rw [half_sum,cylinder]
    exact half_pos (mul_pos (Twist.trig_pos hn).2.2.2 h.positive)
  obtain ⟨hl,hu⟩ := h.wall_test hn H hs ht.1 ht.2 (le_of_not_gt hc)
  have hp := (H.inside _).mp (h.left_mem hn H (hs.bound h₁)) i
  have hq := (H.inside _).mp (h.right_mem hn H (hs.bound h₂)) i
  rw [Room.wall_endpoints,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases h₀ : 0 < half n j a
  · have hp' := hl _ (hs.bound h₁) (by rw [hs.minus]; linarith)
    linarith [mul_lt_mul_of_pos_left hp' (sub_pos.mpr hr.2),mul_le_mul_of_nonneg_left hq hr.1.le]
  · have hq' := hu _ (hs.bound h₂) (by rw [hs.minus]; linarith)
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hr.2.le),mul_lt_mul_of_pos_left hq' hr.1]

end Polygon.Transfer.Shear.Axis.Strips
