import Polygon.OrbitCylinderCutTable
import Polygon.OrbitShearRecutDescent

/-! # Changing the vertex frame after projecting a lifted angle -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Axis Billiard OrbitMark
variable {n : ℕ} [NeZero n] {K : Body} {u v r : ℝ}

omit [NeZero n] in
/-- Both folding and winding preserve the angular grid. -/
theorem SameProng.grid (hn : 5 ≤ n) (h : SameProng (wedge n) u v) :
    ∃ i : ℤ, u = i*(π/n) + v ∨ u = i*(π/n) - v := by
  have hm : ((n:ℝ)-2)*(π/n) = wedge n := by
    rw [wedge]
    field_simp
  have hw : 0 < wedge n := by
    rw [← hm]
    have : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    exact mul_pos (by linarith) (by positivity)
  obtain ⟨k,hk⟩ := Real.cos_eq_cos_iff.mp (Eq.symm h)
  refine ⟨2*k*((n:ℤ)-2),?_⟩
  have he : ((2*k*((n:ℤ)-2):ℤ):ℝ)*(π/n) = 2*k*wedge n := by
    push_cast
    rw [mul_assoc _ ((n:ℝ)-2),hm]
  rw [he]
  rcases hk with hh|hh
  · left
    field_simp at hh
    linarith
  · right
    field_simp at hh
    linarith

theorem side_zero (hn : 5 ≤ n) :
    ∃ M : Leg n, M.word = [] ∧ M.length 0 = 1 ∧ bearing M = 0 := by
  let i : Fin n := 0
  have hu : ‖side i‖ = 1 := side_unit (by omega) i
  have hz : side i ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hne : unfolded (i+1) [] 0 ≠ point i 0 := by
    simpa [unfolded,point,side,sub_ne_zero] using hz
  let M : Leg n := ⟨i,i+1,[],hne⟩
  have he : outgoing M = side i := by simp [outgoing,M,unfolded,point,side]
  refine ⟨M,rfl,?_,?_⟩
  · change ‖outgoing M‖ = 1
    rw [he,hu]
  · rw [bearing,he]
    exact InnerProductGeometry.angle_self hz

lemma Projected.frame (hn : 5 ≤ n) (h : Projected n K u r) :
    ∃ M : Leg n, (M.word = [] ∨ Trajectory K M 0) ∧ M.length 0 = r ∧
      ∃ i : ℤ, u = i*(π/n) + bearing M ∨ u = i*(π/n) - bearing M := by
  rcases h with ⟨rfl,h⟩|⟨M,hm,hl,hr⟩
  · obtain ⟨M,hm,hl,hb⟩ := side_zero hn
    refine ⟨M,.inl hm,hl,?_⟩
    rw [hb]
    rcases h with h|h
    · exact h.grid hn
    · have hw : (((n:ℤ)-2:ℤ):ℝ)*(π/n) = wedge n := by
        push_cast
        rw [wedge]
        field_simp
      obtain ⟨k,hk⟩ := h.grid hn
      rw [← hw] at hk
      rcases hk with h'|h'
      · exact ⟨k+((n:ℤ)-2),.inl (by rw [Int.cast_add,add_mul,add_zero];exact h')⟩
      · exact ⟨k-((n:ℤ)-2),.inl (by rw [Int.cast_sub,sub_mul,add_zero];exact h')⟩
  · exact ⟨M,.inr hm,hl,hr.grid hn⟩

end Polygon.Transfer.Shear
