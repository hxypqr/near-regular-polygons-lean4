import Polygon.TailHS

/-! Uniform bounds for analytic germs of the two pulled-back forms. -/
noncomputable section
namespace Polygon.Tail
open Metric Filter Topology

variable {W E : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma germ_bounds (f : W → E) (hf : AnalyticAt ℂ f 0) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ AnalyticOnNhd ℂ f (ball 0 r) ∧
      (∀ z ∈ ball 0 r, ‖f z - f 0‖ ≤ C * ‖z‖) ∧ (∀ z ∈ ball 0 r, ‖f z‖ ≤ C) := by
  obtain ⟨b,hb,h⟩ := hf.differentiableAt.hasFDerivAt.isBigO_sub.exists_pos
  let C := max b (‖f 0‖ + 1)
  have h₀ : ‖f 0‖ < C := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hh : ∀ᶠ z in 𝓝 0, AnalyticAt ℂ f z ∧ ‖f z - f 0‖ ≤ C * ‖z‖ ∧ ‖f z‖ ≤ C := by
    filter_upwards [hf.eventually_analyticAt,h.bound,
      hf.continuousAt.norm.tendsto.eventually (gt_mem_nhds h₀)] with z hz h₁ h₂
    simp only [sub_zero] at h₁
    exact ⟨hz,h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),le_of_lt h₂⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
  exact ⟨C,r,hb.trans_le (le_max_left _ _),hr,fun _ hz => (hs hz).1,
    fun _ hz => (hs hz).2.1,fun _ hz => (hs hz).2.2⟩

end Polygon.Tail
