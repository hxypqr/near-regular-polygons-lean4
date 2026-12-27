import Polygon.TailDecay

/-! Restrict a holomorphic extension on a complex ball to the real slice
and to arbitrary complex lines through the origin. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Metric Set

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {J : V →L[ℝ] W} {f : V → ℝ} {r b c H : ℝ}

def Extends (J : V →L[ℝ] W) (f : V → ℝ) (r b : ℝ) : Prop :=
  ∃ F : W → ℂ, AnalyticOnNhd ℂ F (ball 0 r) ∧ (∀ z ∈ ball 0 r, ‖F z‖ ≤ b) ∧
    ∀ᶠ x in 𝓝 0, F (J x) = Complex.ofReal (f x)

theorem Extends.real_analytic (h : Extends J f r b) (hr : 0 < r) : AnalyticAt ℝ f 0 := by
  obtain ⟨F,hF,_,he⟩ := h
  have hh : AnalyticAt ℝ F (J 0) := by
    rw [map_zero]
    exact (hF 0 (mem_ball_self hr)).restrictScalars
  refine ((Complex.reCLM.analyticAt _).comp (hh.comp (J.analyticAt 0))).congr ?_
  filter_upwards [he] with x hx
  change (F (J x)).re = f x
  rw [hx,Complex.ofReal_re]

def lineScale (c : ℝ) (y : W) : ℝ := c / (1+‖y‖)

omit [NormedSpace ℂ W] in
theorem lineScale_pos (hc : 0 < c) (y : W) : 0 < lineScale c y := by
  unfold lineScale
  positivity

theorem line_ball (hc : 0 < c) (hH : 0 ≤ H) (y : W) :
    MapsTo (ContinuousLinearMap.toSpanSingleton ℂ y)
      (closedBall 0 (window (lineScale c y) H)) (ball 0 (window c H)) := by
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  rw [mem_ball,dist_zero_right,ContinuousLinearMap.toSpanSingleton_apply,norm_smul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz (norm_nonneg y)) ?_
  unfold window lineScale
  field_simp
  linarith

theorem Extends.line (h : Extends J f (window c H) b)
    (hc : 0 < c) (hH : 0 ≤ H) (x : V) :
    ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (ball 0 (window (lineScale c (J x)) H)) ∧
      (∀ z ∈ sphere (0:ℂ) (window (lineScale c (J x)) H), ‖G z‖ ≤ b) ∧
      ∀ᶠ s : ℝ in 𝓝 0, Complex.ofReal (f (s • x)) = G (s:ℂ) := by
  obtain ⟨F,hF,hb,he⟩ := h
  let L := ContinuousLinearMap.toSpanSingleton ℂ (J x)
  have hl := line_ball hc hH (J x)
  refine ⟨F ∘ L, ?_, fun z hz => hb _ (hl (sphere_subset_closedBall hz)), ?_⟩
  · exact (hF.differentiableOn.comp L.differentiable.differentiableOn
      (hl.mono_left closure_ball_subset_closedBall)).diffContOnCl
  · have ht : Tendsto (fun s : ℝ => s • x) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (show Continuous (fun s : ℝ => s • x) by fun_prop).tendsto 0
    filter_upwards [ht.eventually he] with s hs
    change F (J (s • x)) = _ at hs
    change _ = F ((s:ℂ) • J x)
    rw [← hs,map_smul,Complex.coe_smul]

end Polygon.Tail
