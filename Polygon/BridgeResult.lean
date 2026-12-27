import Polygon.BridgeExperiment

/-! Reduction of the two-defect comparison to pinned bridges. -/
noncomputable section
namespace Polygon.Hinge.Tent
open Filter Topology MeasureTheory Set Metric Real ProbabilityTheory
open scoped RealInnerProductSpace
variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℝ}

namespace Excursion
variable (D : Excursion μ a E)

theorem exits (ha : (negpart a)^2 ≤ 1/3) {t : ℝ} (ht : 0 < t)
    (hr : μ.real {ω | (√(2*t) • D.b ω,√(2*t) • D.Z ω) ∈ Large E} ≤ exp (-0.35/t))
    {H : ℝ → ℝ}
    (hex : ∀ s : ℝ, 0 < s → s < 1 → Nonempty (Experiment D (√(2*t)) s (H s))) :
    ExitData Ω (tail μ D.X) H 1 t := by
  intro s hs hs'
  let h := √(2*t)
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨M⟩ := hex s hs hs'
  refine ⟨fun _ => μ,M.inside,M.L,M.R,fun _ => {ω | (h • D.b ω,h • D.Z ω) ∈ Large E},
    M.survival,D.exits_limit M.meas M.coupling (div_pos hs hh),M.right_limit hh hs',?_⟩
  have bound (c : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), c*ε ≤ 0.05 := by
    have hc : Tendsto (fun ε : ℝ => c*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hd : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul hd
    exact hc.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,bound h,bound (2*negpart a*h)] with ε he h₁ h₂
  rw [one_mul]
  refine ⟨inferInstance,M.meas_inside _ he,M.meas_R _,M.neighboring hh he,
    M.other hh he h₁,le_trans (measureReal_mono ?_) hr,hr⟩
  intro ω hw
  exact double_large ha hh h₂ (M.coupling ε he ω) (M.nonneg ε he ω) hw.1 hw.2

theorem bridge {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ}
    (hq : Weight q) (ha : (negpart a)^2 ≤ 1/3)
    (W : Ω → Time → V) (hw : ∀ ω t, ‖W ω t‖^2 = (D.b ω t)^2 + ‖D.Z ω t‖^2)
    (M : V → Ω → ℝ) (hmax : ∀ u ω t, ⟪u,W ω t⟫ ≤ M u ω)
    (hm : ∀ u : V, ‖u‖ = 1 → ∀ s : ℝ, 0 < s →
      μ.real {ω | s ≤ M u ω} = exp (-2*s^2))
    {b₀ b₁ ν η : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hν : 1 < ν) (hη : 0 < η)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Corner J b₀ b₁ ν η t ∧
      ContinuousOn (fun s => q s * J t s) (Icc 0 (1/2)) ∧
      ∀ s : ℝ, 0 < s → s < 1 → Nonempty (Experiment D (√(2*t)) s (q s * J t s))) :
    Bridge μ D.X q J := by
  have ht (ω) : ∃ u, -D.b ω u - a * ‖D.Z ω u‖ = D.X ω :=
    (attained (left a (D.b ω) (radius (D.Z ω)))).1
  choose τ hτ using ht
  refine bridge_of_exits (Θ := Ω) hq D.X_meas D.X_nonneg D.peakData
    (fun ω => W ω (τ ω)) (fun ω => D.b ω (τ ω)) (fun ω => ‖D.Z ω (τ ω)‖)
    ha ?_ (fun ω => hw ω _) M (fun u ω => hmax u ω _) hm hb₀ hb₁ hν hη
    (E := 1) zero_le_one ?_
  · intro ω
    rw [← hτ ω,sub_eq_add_neg,← neg_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · filter_upwards [self_mem_nhdsWithin,rare D.upper,h] with t ht hr hh
    exact ⟨hh.1,hh.2.1,D.exits ha ht hr hh.2.2⟩

end Excursion
end Polygon.Hinge.Tent
