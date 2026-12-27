import Mathlib

/-! Smooth squared tests determine the whole finite energy measure. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private lemma cont_integral (μ : Measure Ω) [IsFiniteMeasure μ] :
    Continuous (fun f : C(Ω,ℝ) => ∫ p, f p ∂μ) := by
  have hi (u : C(Ω,ℝ)) : Integrable u μ :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  suffices LipschitzWith ⟨μ.real univ,measureReal_nonneg⟩
      (fun f : C(Ω,ℝ) => ∫ p, f p ∂μ) from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (hi f) (hi g)]
  have hb : ∀ᵐ a ∂μ, ‖f a - g a‖ ≤ ‖f - g‖ :=
    Eventually.of_forall fun a => (f - g).norm_coe_le_norm a
  change ‖∫ x, f x - g x ∂μ‖ ≤ μ.real univ * ‖f-g‖
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const hb

private lemma polarize (μ : Measure Ω) [IsFiniteMeasure μ] (f : C(Ω,ℝ)) :
    (∫ p, ((f+1) p)^2 ∂μ) - (∫ p, ((f-1) p)^2 ∂μ) = 4 * ∫ p, f p ∂μ := by
  have hi (u : C(Ω,ℝ)) : Integrable (fun a => (u a)^2) μ :=
    (u.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (hi _) (hi _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply]
  ring

theorem ext_squares {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Subalgebra ℝ C(Ω,ℝ)) (hA : A.SeparatesPoints)
    (he : ∀ f : A, (∫ p, (f.val p)^2 ∂μ) = ∫ p, (f.val p)^2 ∂ν) :
    μ = ν := by
  have h : ∀ f : C(Ω,ℝ), (∫ p, f p ∂μ) = ∫ p, f p ∂ν := by
    intro f
    have hf : f ∈ closure (A : Set C(Ω,ℝ)) := by
      change f ∈ A.topologicalClosure
      rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA]
      trivial
    refine closure_minimal ?_ (isClosed_eq (cont_integral μ) (cont_integral ν)) hf
    intro g hg
    have hp := he ⟨g+1,A.add_mem hg A.one_mem⟩
    have hm := he ⟨g-1,A.sub_mem hg A.one_mem⟩
    have heq := congrArg₂ (· - ·) hp hm
    change (∫ p, ((g+1) p)^2 ∂μ) - (∫ p, ((g-1) p)^2 ∂μ) =
      (∫ p, ((g+1) p)^2 ∂ν) - (∫ p, ((g-1) p)^2 ∂ν) at heq
    rw [polarize,polarize] at heq
    exact mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) heq
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => h f.toContinuousMap

end Polygon.Capacity
