import Polygon.TwoModeSineRamp
import Polygon.TwoModeSineEnergy

/-! # Smooth compact support and first jets of the truncated half wave -/
noncomputable section
namespace Polygon.Trials
open Real Set MeasureTheory Filter
open scoped ContDiff Topology

namespace HalfWave
variable {l δ t x : ℝ}

def trial (l δ : ℝ) : ℝ → ℝ := (Ioo 0 l).indicator (clip δ ∘ mode l)

lemma trial_local (δ : ℝ) (hx : x ∈ Ioo 0 l) :
    trial l δ =ᶠ[𝓝 x] clip δ ∘ mode l := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using indicator_of_mem hy _

lemma trial_support (hl : 0 < l) (hδ : 0 < δ) : tsupport (trial l δ) ⊆ Ioo 0 l := by
  have hs : tsupport (trial l δ) ⊆ Icc 0 l ∩ {x | δ ≤ mode l x} := by
    apply closure_minimal _ (isClosed_Icc.inter
      (isClosed_le continuous_const (mode_smooth l).continuous))
    intro x hx
    have h : x ∈ Ioo 0 l := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    refine ⟨Ioo_subset_Icc_self h,?_⟩
    change δ ≤ mode l x
    refine le_of_not_gt fun ht => hx ?_
    rw [trial,indicator_of_mem h,Function.comp_apply,clip_zero hδ ht.le]
  intro x hx
  obtain ⟨⟨ha,hb⟩,hc⟩ := hs hx
  change δ ≤ mode l x at hc
  refine ⟨ha.lt_of_ne ?_,hb.lt_of_ne ?_⟩
  · intro he
    subst x
    exact hδ.not_ge (by simpa [mode] using hc)
  · intro he
    subst x
    rw [mode_end hl] at hc
    exact hδ.not_ge hc

lemma trial_compact (hl : 0 < l) (hδ : 0 < δ) : HasCompactSupport (trial l δ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans ((trial_support hl hδ).trans Ioo_subset_Icc_self))

lemma trial_smooth (hl : 0 < l) (hδ : 0 < δ) : ContDiff ℝ ∞ (trial l δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioo 0 l
  · exact ((clip_smooth δ).comp (mode_smooth l)).contDiffAt.congr_of_eventuallyEq
      (trial_local δ hx)
  exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp fun h => hx (trial_support hl hδ h))

lemma trial_bound (hδ : 0 < δ) (hx : x ∈ Ioo 0 l) : ‖trial l δ x‖ ≤ 1 := by
  rw [(trial_local δ hx).eq_of_nhds,Function.comp_apply]
  exact (clip_le hδ _).trans (abs_sin_le_one _)

lemma trial_deriv_bound (hl : 0 < l) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ → ∀ x ∈ Ioo 0 l, ‖deriv (trial l δ) x‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := ramp_bound
  refine ⟨M * (π/l),by positivity,fun δ hδ x hx => ?_⟩
  rw [(trial_local δ hx).deriv_eq,((clip_deriv hδ _).comp x (mode_deriv l x)).deriv,norm_mul]
  apply mul_le_mul (hm _ (div_nonneg (mode_pos hl hx).le hδ.le)) _ (norm_nonneg _) hM.le
  rw [slope,norm_mul,Real.norm_of_nonneg (show 0 ≤ π/l by positivity)]
  exact mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)

lemma trial_agrees (hl : 0 < l) (hx : x ∈ Ioo 0 l) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), trial l δ x = mode l x ∧ deriv (trial l δ) x = slope l x := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos (mode_pos hl hx))] with δ hδ
  have he : trial l δ =ᶠ[𝓝 x] mode l := by
    apply (trial_local δ hx).trans
    filter_upwards [(mode_smooth l).continuous.continuousAt.eventually
      (lt_mem_nhds (show 2*δ < mode l x by linarith [hδ.2]))] with y hy
    exact clip_high hδ.1 hy.le
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (mode_deriv l x).deriv⟩

end HalfWave
end Polygon.Trials
