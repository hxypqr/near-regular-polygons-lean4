import Polygon.StrictAverage

/-! A disk contracted towards a frontier point of a convex body lies
inside. Its point reflection at the frontier point lies outside, and
is a translate of the first disk. -/

noncomputable section
namespace Polygon.Strict
open Set Metric Filter
open scoped Topology

theorem twin_disks {K : Body} {x y : Plane} (hx : x ∈ frontier K.pts)
    {d : ℝ} (hd : 0 < d) (hy : closedBall y d ⊆ interior K.pts)
    {U : Set Plane} (hu : U ∈ 𝓝 x) :
    ∃ s > 0, ∃ c : Plane, closedBall c (s*d) ⊆ U ∩ interior K.pts ∧
      ∀ p ∈ closedBall c (s*d), p + s • ((2:ℝ) • (x-y)) ∉ interior K.pts := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min zero_lt_one
    (div_pos hε (add_pos_of_pos_of_nonneg hd (norm_nonneg (y-x)))))
  obtain ⟨hs₁,hε'⟩ := lt_min_iff.mp hs'
  have he := (lt_div_iff₀ (add_pos_of_pos_of_nonneg hd (norm_nonneg _))).mp hε'
  let c := x + s • (y-x)
  have hA : closedBall c (s*d) ⊆ U ∩ interior K.pts := by
    intro p hp
    have h₀ := mem_closedBall.mp hp
    constructor
    · apply hb
      rw [mem_ball]
      apply (dist_triangle p c x).trans_lt
      have hm : dist c x = s*‖y-x‖ := by
        rw [dist_eq_norm,show c - x = s • (y-x) by unfold c; abel,norm_smul,Real.norm_of_nonneg hs.le]
      rw [hm]
      linarith
    · have hi : y + s⁻¹ • (p-c) ∈ closedBall y d := by
        rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hs).le,inv_mul_le_iff₀ hs]
        exact (dist_eq_norm p c) ▸ h₀
      have hh := K.convex.combo_closure_interior_mem_interior hx.1 (hy hi)
        (sub_nonneg.mpr hs₁.le) hs (sub_add_cancel 1 s)
      rw [smul_add,smul_inv_smul₀ hs.ne'] at hh
      convert hh using 1
      unfold c
      module
  refine ⟨s,hs,c,hA,?_⟩
  intro p hp hpp
  have ht : c + (c-p) ∈ closedBall c (s*d) := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm,dist_comm]
    exact mem_closedBall.mp hp
  have hh := K.convex.interior (hA ht).2 hpp (by norm_num : 0 ≤ (1:ℝ)/2)
    (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  apply hx.2
  convert hh using 1
  unfold c
  module

end Polygon.Strict
