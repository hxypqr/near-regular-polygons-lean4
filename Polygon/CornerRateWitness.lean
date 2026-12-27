import Polygon.CornerRateDominated
import Polygon.CornerRateCameron
import Polygon.CornerRateClosed

/-! Failure of all linear Chernoff witnesses forces a representation
by a velocity with small L² norm. -/

noncomputable section
namespace Polygon.CornerRate.Cameron
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory ShapeRate
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {μ : Measure BridgePath} [IsGaussian μ]

theorem velocity (hk : Kernel μ) {d : ℝ} (hd : 0 < d)
    {γ : BridgePath} (h : ¬∃ A, γ ∈ Tight.witness μ d A) :
    ∃ v : H, ‖v‖ ≤ 2 * √d ∧ ∀ z ∈ graph, ⟪z.1,v⟫ = z.2 γ := by
  let F : A →ₗ[ℝ] ℝ := ⟨⟨fun a => a γ,by intros; rfl⟩,by intros; rfl⟩
  change ∃ v : H, ‖v‖ ≤ 2 * √d ∧ ∀ z ∈ graph, ⟪z.1,v⟫ = F z.2
  refine represent (X := H) (Y := A) graph F (by positivity : 0 ≤ 2 * √d) ?_
  intro z hz
  apply optimize hd (norm_nonneg _)
  intro q
  have hh : (q • z).2 γ ≤ d + Var[(q • z).2; μ] :=
    le_of_not_gt fun hh => h ⟨(q • z).2,hh⟩
  have hc := pairing hk (graph.smul_mem q hz) (graph.smul_mem q hz)
  rw [covariance_self (q • z).2.measurable.aemeasurable,
    real_inner_self_eq_norm_sq,Prod.smul_fst,norm_smul,Real.norm_eq_abs] at hc
  rw [hc] at hh
  exact hh

end Polygon.CornerRate.Cameron
