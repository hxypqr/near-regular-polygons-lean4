import Mathlib

/-! # Real Taylor coefficients controlled by a one-variable complex tail -/
noncomputable section
namespace Polygon.Tail
open Real Set Metric Topology Filter

lemma derivatives {f : ℝ → ℝ} {F : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℝ f x) (hF : AnalyticAt ℂ F (x:ℂ))
    (he : ∀ᶠ s in 𝓝 x, (f s : ℂ) = F (s:ℂ)) (k : ℕ) :
    Complex.ofReal (iteratedDeriv k f x) = iteratedDeriv k F x := by
  induction k generalizing f F with
  | zero => simpa using he.self_of_nhds
  | succ k ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    apply ih hf.deriv hF.deriv
    filter_upwards [hf.eventually_analyticAt,Complex.continuous_ofReal.continuousAt.eventually
      hF.eventually_analyticAt,eventually_eventually_nhds.mpr he] with u hu hv hw
    exact (hu.differentiableAt.hasDerivAt.ofReal_comp).unique
      (hv.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq hw)

theorem bound {f : ℝ → ℝ} {F : ℂ → ℂ} {r b : ℝ} (hr : 0 < r)
    (hf : AnalyticAt ℝ f 0) (hF : DiffContOnCl ℂ F (ball 0 r))
    (hb : ∀ z ∈ sphere (0:ℂ) r, ‖F z‖ ≤ b)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), (f s : ℂ) = F (s:ℂ)) (k : ℕ) :
    |iteratedDeriv k f 0 / k.factorial| ≤ b / r^k := by
  have ha : AnalyticAt ℂ F ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact hF.differentiableOn.analyticAt (ball_mem_nhds _ hr)
  have eq := derivatives hf ha he k
  rw [Complex.ofReal_zero] at eq
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hF hb
  rw [← eq,Complex.norm_real,Real.norm_eq_abs] at h
  have hfac : |(k.factorial : ℝ)| = k.factorial := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div,hfac,div_le_iff₀
    (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)]
  exact h.trans_eq (by ring)

end Polygon.Tail
