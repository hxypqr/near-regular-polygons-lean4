import Polygon.CapacityCornerWedge

/-! # A quantitative exposing functional for a vertex of a framed polygon -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Set Filter Topology Metric Real Contact
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {P : Body} {W V : Fin n → Plane} {B : Fin n → ℝ} {R : ℝ}

lemma cone_convex (w c : Plane) {a : ℝ} (ha : 0 ≤ a) :
    Convex ℝ {x : Plane | a * ‖c-x‖ ≤ ⟪w,c-x⟫} := by
  intro x hx y hy s t hs ht he
  change a * ‖c-x‖ ≤ ⟪w,c-x⟫ at hx
  change a * ‖c-y‖ ≤ ⟪w,c-y⟫ at hy
  change a * ‖c-(s • x + t • y)‖ ≤ ⟪w,c-(s • x + t • y)⟫
  have hc : c - (s • x + t • y) = s • (c-x) + t • (c-y) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
  rw [hc,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg ht]
  linarith only [mul_le_mul_of_nonneg_left hx hs,mul_le_mul_of_nonneg_left hy ht]

theorem expose (M : Capacity.Corner.Model P W B V R) (i : Fin n) :
    ∃ (w : Plane) (a : ℝ), 0 < a ∧ ∀ x ∈ P.pts, a * ‖V i - x‖ ≤ ⟪w,V i - x⟫ := by
  let w := W (i-1) + W i
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ j, a * ‖V i - V j‖ ≤ ⟪w,V i - V j⟫ := by
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · subst j
      simp
    have hx := M.frame.vertex_mem j (i-1)
    have hy := M.frame.vertex_mem j i
    have hp : 0 < ⟪w,V i - V j⟫ := by
      rw [show w = W (i-1) + W i from rfl,inner_add_left,inner_sub_right,inner_sub_right]
      simp only [← dot_eval,M.frame.prev,M.frame.start]
      by_contra! hn
      have h₁ : dot (W (i-1)) (V i) = dot (W (i-1)) (V j) := by
        rw [M.frame.prev]
        linarith
      have h₂ : dot (W i) (V i) = dot (W i) (V j) := by
        rw [M.frame.start]
        linarith
      exact h (M.frame.injective M.three (M.frame.joint i _ _ h₁ h₂))
    have hc : ContinuousAt (fun a : ℝ => a * ‖V i - V j‖) 0 := by fun_prop
    exact (hc.continuousWithinAt.eventually (eventually_lt_nhds
      (by simpa using hp : (0:ℝ) * ‖V i - V j‖ < ⟪w,V i - V j⟫))).mono fun _ hh => hh.le
  obtain ⟨a,he',ha⟩ := (he.and self_mem_nhdsWithin).exists
  change 0 < a at ha
  refine ⟨w,a,ha,?_⟩
  rw [M.region_eq,M.frame.hull M.three]
  have hh : range V ⊆ {x | a * ‖V i - x‖ ≤ ⟪w,V i - x⟫} := by
    rintro _ ⟨j,rfl⟩
    exact he' j
  exact fun _ hx => convexHull_min hh (cone_convex w (V i) ha.le) hx

end Polygon.Sharp.Truncate
