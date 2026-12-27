import Polygon.HeatSampleFactor

/-! # Quantitative projection of the limiting secants

Apply the local lower bound to the linear observations themselves,
then normalize the secants and pass to the limit. This yields a single
constant for all directions, including positive rescalings. -/
noncomputable section
namespace Polygon.HeatSample
open OrbitFactor Filter Topology Metric
variable {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype κ]

theorem projection (S : Set E) (a : κ → E →L[ℝ] ℝ)
    (hd : ∀ v, ‖v‖ = 1 → LimitDirection S v → (∀ i, a i v = 0) → False) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, (v ≠ 0 → LimitDirection S (‖v‖⁻¹ • v)) →
      ‖v‖ ≤ C * ‖fun i => a i v‖ := by
  let F := ContinuousLinearMap.pi a
  obtain ⟨r,C,hr,hC,h⟩ := lower_on S (fun i => a i) a
    (fun i => (a i).hasStrictFDerivAt) hd
  have h' (v : E) (hv : LimitDirection S v) : ‖v‖ ≤ C * ‖F v‖ := by
    obtain ⟨x,y,hx,hy,_,hl,hm,ht⟩ := hv
    apply le_of_tendsto_of_tendsto ht.norm (((F.continuous.tendsto v).comp ht).norm.const_mul C)
    filter_upwards [hl.eventually (ball_mem_nhds _ hr),
      hm.eventually (ball_mem_nhds _ hr)] with j hj hk
    have hu := h (x j) (y j) (hx j) (hy j) (by simpa [mem_ball] using hj)
      (by simpa [mem_ball] using hk) ‖F (x j-y j)‖ (norm_nonneg _) (fun i => by
        rw [← map_sub,← Real.norm_eq_abs]
        exact norm_le_pi_norm (F (x j-y j)) i)
    rw [Function.comp_apply,map_smul,norm_smul,norm_smul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  refine ⟨C,hC,fun v hv => ?_⟩
  by_cases hz : v = 0
  · rw [hz,norm_zero]
    exact mul_nonneg hC.le (norm_nonneg _)
  have hp := h' _ (hv hz)
  rw [map_smul,norm_smul,norm_smul,mul_left_comm C] at hp
  exact le_of_mul_le_mul_left hp (norm_pos_iff.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hz)))

end Polygon.HeatSample
