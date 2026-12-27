import Polygon.CornerRateCameron

/-! Converting the Riesz representative into a path of bounded action. -/

noncomputable section
namespace Polygon.CornerRate.Cameron
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory ShapeRate
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

lemma action_le (v : H) : action v ≤ ‖v‖^2/4 := by
  have he : Integrable (fun x => ‖v x‖^2) volume :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp v) (by simp)
  have hh := L2.inner_def (𝕜 := ℝ) v v
  simp only [real_inner_self_eq_norm_sq] at hh
  unfold action
  rw [intervalIntegral.integral_of_le zero_le_one,hh]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact setIntegral_le_integral he (ae_of_all _ fun _ => sq_nonneg _)

lemma represented {γ : BridgePath} {v : H} (h : ∀ z ∈ graph, ⟪z.1,v⟫ = z.2 γ)
    (t : Motion.Time) : γ t = ∫ x in (0:ℝ)..t.val, v x := by
  rw [intervalIntegral.integral_of_le t.property.1]
  apply ext_inner_left ℝ
  intro w
  have hz : (step t w,observe t w) ∈ graph := Submodule.subset_span ⟨t,w,rfl⟩
  have he := h _ hz
  change ⟪step t w,v⟫ = ⟪w,γ t⟫ at he
  rw [step,L2.inner_indicatorConstLp_eq_inner_setIntegral] at he
  exact he.symm

lemma interval (v : H) :
    IntervalIntegrable (fun t => v t) volume 0 1 ∧
    IntervalIntegrable (fun t => ‖v t‖^2) volume 0 1 := by
  have he : Integrable (fun x => ‖v x‖^2) volume :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp v) (by simp)
  refine ⟨?_,he.intervalIntegrable⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact integrableOn_Lp_of_measure_ne_top v (by norm_num) (by simp [Real.volume_Ioc])

end Polygon.CornerRate.Cameron
