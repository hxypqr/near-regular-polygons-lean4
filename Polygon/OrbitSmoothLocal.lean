import Mathlib

/-! Local smooth extension for a multiplier of the exponentiated spectrum. -/
noncomputable section
namespace Polygon
namespace Transfer.Newton
open Real Filter Topology Module Metric
open scoped ContDiff

theorem localize {Γ : Type} [Fintype Γ] [Nonempty Γ] {f : ℝ → ℝ}
    (hf : ∀ y > 0, ContDiffAt ℝ ∞ f y) (z : Γ → ℝ)
    (hz : ∀ i, z i ∈ Set.Ioo (0:ℝ) 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ i, ∀ᶠ x in 𝓝 (z i), g x = f (-log x) := by
  let a : ℝ := 1/2
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => dist (z i) a)
    Finset.univ_nonempty
  have hb : dist (z i) a < a := by
    rw [Real.dist_eq,abs_lt]
    dsimp [a]
    constructor <;> linarith [(hz i).1,(hz i).2]
  obtain ⟨r,hr,hr'⟩ := _root_.exists_between hb
  obtain ⟨s,hs,hs'⟩ := _root_.exists_between hr'
  let B : ContDiffBump a := ⟨r,s,dist_nonneg.trans_lt hr,hs⟩
  refine ⟨fun x => B x * f (-log x),contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · by_cases h : dist x a < a
    · rw [Real.dist_eq,abs_lt] at h
      dsimp [a] at h
      have hx : 0 < x := by linarith
      have h₀ : -log x > 0 := neg_pos.mpr (Real.log_neg hx (by linarith))
      exact B.contDiff.contDiffAt.mul
        ((hf _ h₀).comp x (Real.contDiffAt_log.mpr hx.ne').neg)
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds (hs'.trans_le (le_of_not_gt h)))] with y hy
      change s < dist y a at hy
      rw [B.zero_of_le_dist (le_of_lt hy),zero_mul]
  · intro j
    filter_upwards [isOpen_ball.mem_nhds (show z j ∈ ball a r from
      (hi j (Finset.mem_univ _)).trans_lt hr)] with x hx
    rw [B.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]

end Transfer.Newton
end Polygon
