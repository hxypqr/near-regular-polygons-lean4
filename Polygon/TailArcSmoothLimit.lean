import Polygon.Basic

/-! Smooth limits on a closed interval. Uniform convergence is applied
on the interior first. Continuity of both limits then recovers both
one-sided endpoint derivatives. -/

noncomputable section
namespace Polygon.Tail
open Filter Set Topology ContinuousLinearMap
open scoped ContDiff

private lemma close_derivative {g d : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hd : ContinuousOn d (Icc 0 1))
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (d x) x)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt g (d x) (Icc 0 1) x := by
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have hdg : DifferentiableOn ℝ g (Ioo 0 1) :=
    fun y hy => (h y hy).differentiableAt.differentiableWithinAt
  have hcont : ∀ y ∈ closure (Ioo (0 : ℝ) 1), ContinuousWithinAt g (Ioo 0 1) y := by
    rw [hcl]
    exact fun y hy => (hg y hy).mono Ioo_subset_Icc_self
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hcl]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv hdg (convex_Ioo 0 1) isOpen_Ioo hcont
  have ht : Tendsto (fun y => deriv g y) (𝓝[Ioo 0 1] x) (𝓝 (d x)) := by
    apply ((hd x hx).mono Ioo_subset_Icc_self).tendsto.congr'
    exact eventually_mem_nhdsWithin.mono fun y hy => (h y hy).deriv.symm
  simp only [toSpanSingleton_deriv.symm]
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.tendsto (d x)).comp ht

/-- Each uniform limit of derivatives on the closed interval is the
corresponding derivative of the pointwise limit, also at the endpoints. -/
theorem smooth_limit_derivs (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ)
    (hF : ∀ n, ContDiffOn ℝ ∞ (F n) (Icc 0 1))
    (hU : ∀ k : ℕ, TendstoUniformlyOn
      (fun n => iteratedDerivWithin k (F n) (Icc 0 1)) (g k) atTop (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ContDiffOn ℝ ∞ f (Icc 0 1) ∧
      ∀ k, EqOn (iteratedDerivWithin k f (Icc 0 1)) (g k) (Icc 0 1) := by
  have hs := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have hD (k n : ℕ) : DifferentiableOn ℝ (iteratedDerivWithin k (F n) (Icc 0 1)) (Icc 0 1) :=
    (hF n).differentiableOn_iteratedDerivWithin (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)) hs
  have hc (k : ℕ) : ContinuousOn (g k) (Icc 0 1) :=
    (hU k).continuousOn (Eventually.of_forall fun n => (hD k n).continuousOn).frequently
  have hd (k : ℕ) : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (g k) (g (k+1) x) (Icc 0 1) x := by
    apply close_derivative (hc k) (hc (k+1))
    intro x hx
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
      ((hU (k+1)).mono Ioo_subset_Icc_self) ?_ (fun y hy =>
        (hU k).tendsto_at (Ioo_subset_Icc_self hy)) hx
    refine Eventually.of_forall fun n y hy => ?_
    rw [iteratedDerivWithin_succ]
    exact (hD k n y (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)
  have he (k : ℕ) : EqOn (iteratedDerivWithin k f (Icc 0 1)) (g k) (Icc 0 1) := by
    induction k with
    | zero =>
      intro x hx
      simp only [iteratedDerivWithin_zero]
      exact tendsto_nhds_unique (hf x hx) (by
        simpa only [iteratedDerivWithin_zero] using (hU 0).tendsto_at hx)
    | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ]
      exact ((hd k x hx).congr (fun _ hy => ih hy) (ih hx)).derivWithin (hs x hx)
  have hd' (k : ℕ) : DifferentiableOn ℝ (iteratedDerivWithin k f (Icc 0 1)) (Icc 0 1) :=
    fun x hx => ((hd k x hx).congr (fun _ hy => he k hy) (he k hx)).differentiableWithinAt
  refine ⟨(contDiffOn_iff_continuousOn_differentiableOn_deriv hs).mpr ?_, he⟩
  exact ⟨fun k _ => (hd' k).continuousOn, fun k _ => hd' k⟩

theorem smooth_limit (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hF : ∀ n, ContDiffOn ℝ ∞ (F n) (Icc 0 1))
    (hU : ∀ k : ℕ, ∃ g : ℝ → ℝ, TendstoUniformlyOn
      (fun n => iteratedDerivWithin k (F n) (Icc 0 1)) g atTop (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ContDiffOn ℝ ∞ f (Icc 0 1) := by
  choose g hg using hU
  exact (smooth_limit_derivs F f g hF hg hf).1

end Polygon.Tail
