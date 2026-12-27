import Polygon.OrbitSquareRayQuasiScaled

/-! Weak testing with a corrected mode. The two equations for f and w
remove the terms of order zero and one, and the surviving functional
is Q f + L w. No bound on the shifted eigenvalue is required. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {I : E →L[ℝ] F} {f w : E} {v : ℝ → E} {μ : ℝ → ℝ}
  {L Q : E →L[ℝ] E →L[ℝ] ℝ} {A M : ℝ → E → E → ℝ}
  {Λ C B : ℝ}

lemma corrector_expansion
    (hf : ∀ u, ⟪f,u⟫ = Λ * ⟪I f,I u⟫)
    (hw : ∀ u, ⟪w,u⟫ - Λ * ⟪I w,I u⟫ = -L f u)
    (Q : E →L[ℝ] E →L[ℝ] ℝ) (t : ℝ) (u : E) :
    ⟪f + t • w,u⟫ - Λ * ⟪I (f + t • w),I u⟫ + t * L (f + t • w) u +
      t^2 * Q (f + t • w) u =
        t^2 * (Q f + L w) u + t^3 * Q w u := by
  have hw' := sub_eq_iff_eq_add.mp (hw u)
  simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, hf, hw',
    add_apply, smul_apply, smul_eq_mul]
  ring

lemma small_linear_eval (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖v t‖ ≤ B)
    (T : E →L[ℝ] ℝ) :
    Tendsto (fun t => t * T (v t)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun t : ℝ => |t| * (‖T‖ * B)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ht.abs.mul_const (‖T‖ * B)
  apply squeeze_zero_norm' _ hh
  filter_upwards [hb] with t ht
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg T))) (abs_nonneg _)

/-- Test the perturbed equation with f + t w. The first conclusion
controls the coefficients of the frame, the second the weak residual. -/
theorem weak_corrector_limit
    (hC : 0 ≤ C)
    (ha : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u z,
      |A t u z - (⟪u,z⟫ - Λ * ⟪I u,I z⟫ + t * L u z + t^2 * Q u z)| ≤
        C * |t|^3 * ‖u‖ * ‖z‖)
    (hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u z,
      |M t u z - ⟪I u,I z⟫| ≤ C * |t| * ‖u‖ * ‖z‖)
    (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖v t‖ ≤ B)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u, A t u (v t) = μ t * M t u (v t))
    (hf : ∀ u, ⟪f,u⟫ = Λ * ⟪I f,I u⟫)
    (hw : ∀ u, ⟪w,u⟫ - Λ * ⟪I w,I u⟫ = -L f u) :
    Tendsto (fun t => M t (f + t • w) (v t) - ⟪I f,I (v t)⟫) (𝓝[≠] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun t => M t (f + t • w) (v t) * (μ t / t^2) - (Q f + L w) (v t))
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => ‖f + t • w‖) (𝓝[≠] 0) (𝓝 ‖f‖) := by
    simpa using ((tendsto_const_nhds (x := f)).add
      (ht.smul (tendsto_const_nhds (x := w)))).norm
  have hc : Tendsto (fun t : ℝ => C * |t| * ‖f + t • w‖ * B) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((ht.abs.const_mul C).mul hu).mul_const B
  constructor
  · have h₁ : Tendsto (fun t => M t (f + t • w) (v t) - ⟪I (f + t • w),I (v t)⟫)
        (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      apply squeeze_zero_norm' _ hc
      filter_upwards [hm, hb] with t hmt hbt
      rw [Real.norm_eq_abs]
      exact (hmt _ _).trans (mul_le_mul_of_nonneg_left hbt (by positivity))
    have h₂ := small_linear_eval hb ((innerSL ℝ (I w)).comp I)
    have hadd := h₁.add h₂
    rw [add_zero] at hadd
    apply hadd.congr'
    filter_upwards with t
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    ring
  · have h₁ : Tendsto (fun t => (A t (f + t • w) (v t) -
        (t^2 * (Q f + L w) (v t) + t^3 * Q w (v t))) / t^2)
        (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      apply squeeze_zero_norm' _ hc
      filter_upwards [ha, hb, self_mem_nhdsWithin] with t hat hbt (ht : t ≠ 0)
      rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity : 0 < |t|^2),
        ← corrector_expansion hf hw Q t (v t)]
      refine (hat _ _).trans ?_
      calc
        _ ≤ C * |t|^3 * ‖f + t • w‖ * B := mul_le_mul_of_nonneg_left hbt (by positivity)
        _ = _ := by ring
    have hadd := h₁.add (small_linear_eval hb (Q w))
    rw [add_zero] at hadd
    apply hadd.congr'
    filter_upwards [he, self_mem_nhdsWithin] with t het (ht : t ≠ 0)
    rw [het]
    field_simp
    ring

end Polygon.Square.MatrixSplit
