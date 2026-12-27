import Polygon.TwoModeSineTest

/-! # Compactly supported smooth tests at the first Dirichlet Rayleigh constant

The cut is made in the range of the positive half wave. Its slope stays
uniformly bounded, and each interior point eventually sees the original
value and derivative. Thus both quadratic energies converge.
-/
noncomputable section
namespace Polygon.Trials
open Real Set MeasureTheory Filter
open scoped ContDiff Topology

namespace HalfWave
variable {l δ t x : ℝ}

private theorem squares {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hc : ∀ δ, 0 < δ → Continuous (F δ))
    (hs : ∀ δ, 0 < δ → tsupport (F δ) ⊆ Ioo 0 l)
    (hb : ∀ δ, 0 < δ → ∀ x ∈ Ioo 0 l, ‖F δ x‖ ≤ M)
    (he : ∀ x ∈ Ioo 0 l, ∀ᶠ δ in 𝓝[>] (0:ℝ), F δ x = f x) :
    Tendsto (fun δ => ∫ x, F δ x ^ 2) (𝓝[>] (0:ℝ)) (𝓝 (∫ x in Ioo 0 l, f x ^ 2)) := by
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have ht : Tendsto (fun δ => ∫ x in Ioo 0 l, F δ x ^ 2) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in Ioo 0 l, f x ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M^2) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [hd] with δ hδ using ((hc δ hδ).pow 2).aestronglyMeasurable
    · filter_upwards [hd] with δ hδ
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb δ hδ x hx) 2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [he x hx] with δ hδ using (congrArg (· ^ 2) hδ).symm
  apply ht.congr'
  filter_upwards [hd] with δ hδ
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs δ hδ h))]
  norm_num

theorem trial_mass (hl : 0 < l) :
    Tendsto (fun δ => ∫ x, trial l δ x ^ 2) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in Ioo 0 l, mode l x ^ 2)) :=
  squares (M:=1) (fun _ hδ => (trial_smooth hl hδ).continuous)
    (fun _ => trial_support hl) (fun _ hδ _ hx => trial_bound hδ hx)
    (fun _ hx => (trial_agrees hl hx).mono fun _ h => h.1)

theorem trial_energy (hl : 0 < l) :
    Tendsto (fun δ => ∫ x, deriv (trial l δ) x ^ 2) (𝓝[>] (0:ℝ))
      (𝓝 (π^2/l^2 * ∫ x in Ioo 0 l, mode l x ^ 2)) := by
  rw [← energy hl]
  obtain ⟨M,_,hm⟩ := trial_deriv_bound hl
  exact squares (fun _ hδ => (trial_smooth hl hδ).continuous_deriv (by simp))
    (fun _ hδ => tsupport_deriv_subset.trans (trial_support hl hδ)) hm
    (fun _ hx => (trial_agrees hl hx).mono fun _ h => h.2)

end HalfWave

open HalfWave

theorem sine_test {l b : ℝ} (hl : 0 < l) (hb : Real.pi^2/l^2 < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo 0 l ∧
      0 < (∫ r, (φ r)^2) ∧ (∫ r, (deriv φ r)^2) ≤ b * ∫ r, (φ r)^2 := by
  have hm := trial_mass hl
  have hp := mass_pos hl
  have h := (trial_energy hl).eventually_lt (hm.const_mul b) (mul_lt_mul_of_pos_right hb hp)
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hpos,he⟩ := (hd.and ((hm.eventually (lt_mem_nhds hp)).and h)).exists
  exact ⟨trial l δ,trial_smooth hl hδ,trial_compact hl hδ,trial_support hl hδ,hpos,he.le⟩

end Polygon.Trials
