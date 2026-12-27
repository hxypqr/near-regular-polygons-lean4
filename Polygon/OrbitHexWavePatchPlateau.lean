import Polygon.OrbitHexWavePatchShell

/-! A compactly supported smooth replacement for a constant, with
arbitrarily wide plateau and controlled global derivative. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real Filter Topology MeasureTheory Metric Set Capacity.Dirichlet
open scoped ContDiff

theorem plateau (c : Plane) (R : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ ψ : Plane → ℝ, Trials.Smooth ψ ∧ (∀ x, ‖fderiv ℝ ψ x‖ ≤ 1) ∧
      (∀ x, dist x c ≤ R → ψ x = d) := by
  let b : ContDiffBump (0:Plane) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : Trials.Smooth b := ⟨b.contDiff,b.hasCompactSupport⟩
  obtain ⟨C,hC,hb'⟩ := bounded_compact (hb.cd.continuous_fderiv (by simp)) (hb.cp.fderiv ℝ)
  let N := max R (d*C) + 1
  have hN : d*C < N := lt_add_of_le_of_pos (le_max_right ..) zero_lt_one
  have hR : R < N := lt_add_of_le_of_pos (le_max_left ..) zero_lt_one
  have h₀ : 0 < N := (mul_nonneg hd.le hC).trans_lt hN
  let F := fun x : Plane => N⁻¹ • (x-c)
  have hF : ContDiff ℝ ∞ F := (contDiff_id.sub contDiff_const).const_smul _
  have hD (x : Plane) : dist (F x) 0 = dist x c / N := by
    rw [dist_zero_right,show F x = N⁻¹ • (x-c) from rfl,norm_smul,
      Real.norm_of_nonneg (by positivity),dist_eq_norm,div_eq_inv_mul]
  refine ⟨fun x => d * b (F x),⟨contDiff_const.mul (hb.cd.comp hF),?_⟩,?_,?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall c (2*N))
    intro x hx
    have he : b.rOut ≤ dist (F x) 0 := by
      rw [hD,le_div_iff₀ h₀]
      exact le_of_not_gt fun h => hx (mem_closedBall.mpr h.le)
    rw [b.zero_of_le_dist he,mul_zero]
  · intro x
    have h : HasFDerivAt F (N⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_sub_const (𝕜:=ℝ) (x:=x) c).const_smul (N⁻¹)
    have h₁ := ((hb.cd.differentiable (by simp) (F x)).hasFDerivAt.comp x h).const_smul d
    rw [show fderiv ℝ (fun x => d * b (F x)) x = _ from h₁.fderiv,
      norm_smul,Real.norm_of_nonneg hd.le]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hd.le).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by positivity),ContinuousLinearMap.norm_id,mul_one,
      ← mul_assoc,← div_eq_mul_inv,div_le_iff₀ h₀,one_mul]
    exact (mul_le_mul_of_nonneg_left (hb' _) hd.le).trans hN.le
  · intro x hx
    have he : F x ∈ closedBall (0:Plane) b.rIn := by
      rw [mem_closedBall,hD,div_le_iff₀ h₀,show b.rIn = 1 from rfl,one_mul]
      exact hx.trans hR.le
    exact congrArg (d * ·) (b.one_of_mem_closedBall he) |>.trans (mul_one _)

end Polygon.Hexagon.Packet.Energy.Patch
