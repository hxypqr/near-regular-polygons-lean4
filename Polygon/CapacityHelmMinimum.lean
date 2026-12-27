import Polygon.StrictGreen

/-! The elementary sign of the Laplacian at a smooth local minimum. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff

variable {u v : Plane → ℝ} {p : Plane}

lemma axis_smooth (hu : ContDiffAt ℝ 2 u p) (i : Fin 2) :
    ContDiffAt ℝ 1 (D i u) p :=
  (hu.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const

lemma line_derivative (hu : ContDiffAt ℝ 2 u p) (i : Fin 2) :
    deriv (deriv (fun t : ℝ => u (p + t • axis i))) 0 = D i (D i u) p := by
  let γ := fun t : ℝ => p + t • axis i
  have hγ (t : ℝ) : HasDerivAt γ (axis i) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (axis i)).const_add p
  have h₀ : γ 0 = p := by simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 p) := h₀ ▸ (hγ 0).continuousAt.tendsto
  have hv : deriv (u ∘ γ) =ᶠ[𝓝 0] D i u ∘ γ := by
    filter_upwards [ht.eventually (hu.eventually (by decide))] with t hh
    exact (((hh.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  have hd : DifferentiableAt ℝ (D i u) (γ 0) := h₀.symm ▸
    (axis_smooth hu i).differentiableAt (by simp)
  change deriv (deriv (u ∘ γ)) 0 = _
  rw [hv.deriv_eq,(hd.hasFDerivAt.comp_hasDerivAt 0 (hγ 0)).deriv,h₀]
  rfl

lemma lap_min (hu : ContDiffAt ℝ 2 u p) (hm : IsLocalMin u p) : 0 ≤ lap u p := by
  have hs (i : Fin 2) : 0 ≤ D i (D i u) p := by
    let γ := fun t : ℝ => p + t • axis i
    have hc : Continuous γ := by unfold γ;fun_prop
    have h₀ : γ 0 = p := by simp [γ]
    have hi : IsLocalMin u (γ 0) := by rwa [h₀]
    have h := hi.comp_continuous hc.continuousAt
    rw [← line_derivative hu]
    change 0 ≤ deriv (deriv (u ∘ γ)) 0
    by_contra! hn
    have h' := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero
      ((show ContinuousAt u (γ 0) by rw [h₀];exact hu.continuousAt).comp hc.continuousAt)
    have he : u ∘ γ =ᶠ[𝓝 (0:ℝ)] fun _ => u (γ 0) := by
      filter_upwards [h,h'] with t ht ht'
      exact le_antisymm ht' ht
    rw [he.deriv.deriv_eq] at hn
    simp at hn
  exact add_nonneg (hs 0) (hs 1)

lemma lap_sub_at (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    lap (u-v) p = lap u p - lap v p := by
  have hd (i : Fin 2) : D i (u-v) =ᶠ[𝓝 p] D i u - D i v := by
    filter_upwards [hu.eventually (by decide),hv.eventually (by decide)] with q hq hq'
    rw [D,fderiv_sub (hq.differentiableAt (by norm_num)) (hq'.differentiableAt (by norm_num))]
    rfl
  have he (i : Fin 2) : D i (D i (u-v)) p = D i (D i u) p - D i (D i v) p := by
    rw [D,(hd i).fderiv_eq,fderiv_sub ((axis_smooth hu i).differentiableAt (by simp))
      ((axis_smooth hv i).differentiableAt (by simp))]
    rfl
  simp only [lap,Pi.add_apply,he]
  ring

end Polygon.Strict.Helm
