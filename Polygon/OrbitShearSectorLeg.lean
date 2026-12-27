import Polygon.OrbitShearSectorWall
import Polygon.OrbitCylinderLaunch

/-! # A physical leg or a boundary seam represents its bearing on the double -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real OrbitMark Billiard
variable {n : ℕ} [NeZero n] {K : Body} {M : Leg n}

lemma launch_info (hn : 5 ≤ n) (hK : Regular n K)
    (h : M.word = [] ∨ Trajectory K M 0) :
    bearing M ∈ Set.Icc (0:ℝ) (wedge n) ∧
    outgoing M = M.length 0 • turn (bearing M) (side M.start) ∧
    ∀ u, SameProng (wedge n) u (bearing M) → Projected n K u (M.length 0) := by
  have H := regular (show 3 ≤ n by omega) hK
  by_cases ht : Trajectory K M 0
  · refine ⟨⟨InnerProductGeometry.angle_nonneg _ _,?_⟩,launch_vector hn hK ht,
      fun _ he => .inr ⟨M,ht,rfl,he⟩⟩
    rw [wedge,mul_div_assoc]
    linarith [bearing_upper hn hK ht]
  have hw := h.resolve_right ht
  have he : outgoing M = vertex n M.finish - vertex n M.start := by
    rw [outgoing,hw,unfolded,point_zero,point_zero]
  have hne : M.start ≠ M.finish := by
    intro e
    have hh := M.nonzero
    rw [hw,unfolded,e] at hh
    contradiction
  have hc : ¬ clear (0 : space n) (point M.start 0) (point M.finish 0) := by
    intro hh
    apply ht
    rw [test H,Accepts,hw,Pass]
    exact ⟨trivial,fun _ => hh⟩
  obtain ⟨i,hh⟩ := not_forall.mp hc
  obtain ⟨hi,hj⟩ := not_or.mp hh
  have hm (j : Fin n) (hh : ¬face 0 i (point j 0) < 1) : j=i ∨ j=i+1 := by
    by_contra! hj
    exact hh (H.oriented.off i j hj.1 hj.2)
  have hm' : M.finish = M.start+1 ∨ M.finish = M.start-1 := by
    rcases hm _ hi with h₀|h₀ <;> rcases hm _ hj with h₁|h₁
    · exact (hne (h₀.trans h₁.symm)).elim
    · exact .inl (by rw [h₀,h₁])
    · exact .inr (by rw [h₀,h₁,add_sub_cancel_right])
    · exact (hne (h₀.trans h₁.symm)).elim
  obtain ⟨t,ht,ho⟩ : ∃ t : ℝ, (t = 0 ∨ t = wedge n) ∧
      outgoing M = (1:ℝ) • turn t (side M.start) := by
    rcases hm' with hm|hm
    · exact ⟨0,.inl rfl,by simp [he,hm,turn,rot_apply,side]⟩
    · exact ⟨wedge n,.inr rfl,by rw [he,hm,one_smul,upper_side hn,side,sub_add_cancel,neg_sub]⟩
  have hl : M.length 0 = 1 := by
    change ‖outgoing M‖ = 1
    rw [ho,one_smul,turn_norm,side_unit (by omega)]
  have hr : t ∈ Set.Icc (0:ℝ) (wedge n) := by
    rcases ht with rfl|rfl
    · exact ⟨le_rfl,(wedge_pos hn).le⟩
    · exact ⟨(wedge_pos hn).le,le_rfl⟩
  have hb : bearing M = t := by
    rw [bearing,ho]
    exact launch_value hn _ one_pos ⟨hr.1,hr.2.trans (sub_le_self _ (by positivity))⟩
  rw [hl,hb]
  refine ⟨hr,ho,fun u hu => .inl ⟨rfl,?_⟩⟩
  rcases ht with rfl|rfl
  · exact .inl hu
  · exact .inr hu

end Polygon.Transfer.Shear.Axis.Strips.Sector

